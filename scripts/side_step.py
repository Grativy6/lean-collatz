"""Read the two clocks on the even half of checkpoint address 852989.

All positions are ordinary Collatz steps. The allowance is the excess
number of odd updates a smaller checkpoint may spend by a meeting.
"""
from argparse import ArgumentParser
from collections import Counter
import json

from check_handoffs import at, ordinary

PERIOD = 8957952


def index(r, allowance, lift=0):
    """Solve the binary landing condition and the odd-cost condition."""
    if r < 3 or allowance < 6 or lift < 0:
        raise ValueError("use at least 3 rises, an allowance of at least 6, and a nonnegative lift")
    binary = 2**(3*r+4)
    trits = 3**(allowance-6)
    a = (2**r*(1+2**(2*r+2))-3**r*1366329)*pow(3**(15+r), -1, binary) % binary
    b = -(3+32*a)*pow(32*binary, -1, trits) % trits
    return a+binary*(b+trits*lift)


def walk(x, steps):
    count = 0
    for _ in range(steps):
        count += x%2
        x = ordinary(x)
    return x, count


def alignment(r):
    """Return the first synchronized halving for the 9257 line, or None.

    One final odd move remains unpaired. A negative difference cannot
    recover, so stop before allowing a subtraction to wrap.
    """
    amount = r-3
    power = 3**amount
    z = 21*power - 2**r
    for i in range(3*r+2):
        if amount == 0 and z == 1:
            return i-r if i>r else None
        if z <= 0:
            return None
        if z%2:
            if amount == 0:
                return None
            z -= power
            power //= 3
            amount -= 1
        z //= 2
    return None


def report(r, allowance, lift=0):
    t = index(r, allowance, lift)
    n = 852989+PERIOD*t
    q = (n-13181)//128
    x = at(n, 20)
    top, cost = walk(n, 20+2*r)
    end, remainder = divmod(top, 2**(2*r+2))
    assert q % 3**(allowance+1) == 0
    assert 2**r*(top+1) == 3**r*(x+1) and cost == 8+r
    assert not remainder and end%12 == 5 and end < n
    assert at(n,22+4*r) == end
    direct = (top-32)//96
    assert direct%12 == 5 and ordinary(direct) == top//32
    assert (direct < n) == (r <= 10)
    result = dict(rises=r, allowance=allowance, lift=lift, even_index=2*t, start=n,
                  landing_step=22+4*r, landing=end,
                  direct=direct, direct_smaller=direct<n)
    if r == 3:
        probe = (top-2)//6
        assert 0 < probe < n and probe%12 == 1 and ordinary(probe) == at(n,27)
        result["unmarked_at_27"] = probe
    base = 20+2*r
    excluded = max(4, 2*((r-8-2*(allowance-6))//6))
    result["excluded_through"] = base+excluded

    # Compare the uniform one-move construction with a persistent
    # meeting of this specific visitor. A third route wins at 12.
    s = 6*((r-1)//10)+5
    upper_p = ((top >> s)-1)//3
    assert 0 < upper_p < n and upper_p%12 == 5
    assert ordinary(upper_p) == at(n,base+s)
    result["one_move_by"] = base+s
    gap = alignment(r)
    result["aligned_9257_at"] = None
    if gap is not None:
        partner = 9257+65536*(q//729)
        v, c = walk(n,base+gap)
        z, b = walk(partner,base+gap+15)
        assert 0 < partner < n and partner%12 == 5
        assert z == v and b == c+6
        result["aligned_9257_at"] = base+gap
    if r == 12:
        s = 7
    elif gap is not None:
        s = min(s,gap)
    steps = base+s
    y, used = walk(n,steps)
    if gap == s:
        p, time = partner, steps+15
    elif r == 12:
        p, time = (16*y-37)//27, 7
    else:
        p, time = upper_p, 1
    arrival, paid = walk(p, time)
    assert 0 < p < n and p%12 == 5 and y == arrival
    assert paid-used <= allowance
    if r == 11:
        assert (paid,used) == (25,19)
        assert walk(p,28) == (75086+729*q,12)
        assert walk(p,61) == (direct,24)
    # The twelve-halving theorem concerns allowance six. The earlier
    # six extra rows for rises 12 through 17 are included in it.
    if allowance == 6 and s > 12:
        result["excluded_through"] = max(result["excluded_through"],base+12)
    # The 78-halving transfer has no exceptions on the selected
    # rows. At eleven these indices all have residue 129 modulo 243.
    if r >= 156 and allowance <= 12:
        assert allowance < 11 or t%243 == 129
        assert allowance < 12 or t%729 == 615
        result["excluded_through"] = max(result["excluded_through"],base+78)
    first = (r<=11 or r==158 or (allowance==6 and s<=12)
             or result["excluded_through"]+1==steps)
    if r==158:
        assert (steps, time, used, paid) == (415, 430, 166, 172)
        # The generator already enforces the ternary tag for this budget.
        assert (32*t+3) % 3**(allowance-6) == 0
        result["unique_checkpoint_at_allowance_six"] = p
        result["unique_checkpoint_at_requested_allowance"] = p
    if s<=12 or r==158:
        result["least_allowance_at_witness"] = 6 if gap==s else 0
    assert result["excluded_through"] < steps
    if first:
        result["excluded_through"] = steps-1
    result.update(first_meeting=steps if first else None, witnessed_at=steps,
                  checkpoint=p, checkpoint_steps=time,
                  common_value=y, start_odd=used, checkpoint_odd=paid)
    return result


def reverse_check(n, target, budget):
    """Test an actual number independently, without the affine projection.

    A path with at most a odd moves from p below n stays strictly below
    2*n*(3/2)^a. Each successive odd operation requires an intervening
    halving. A multiple of three cannot be reached from a checkpoint.
    """
    visited = 0
    stack = [(target,budget)]
    bounds = [2*n*3**i for i in range(budget+1)]
    while stack:
        x, left = stack.pop()
        visited += 1
        if not x%3 or (x<<left) >= bounds[left]:
            continue
        assert not (x < n and x%12 == 5), (x, target, budget-left)
        stack.append((2*x,left))
        if left and x%6 == 4:
            stack.append((x//3,left-1))
    return visited


def checks():
    # The entire projected set, without a fuel bound or any Lean input.
    exceptions = Counter()
    for p in range(5,13182,12):
        z, i, seen = p, 0, set()
        while z not in seen:
            seen.add(z)
            if i>=2:
                for c in (9,27):
                    for e in range(7):
                        if 6561*(z+1) <= 3**e*c*675807 <= 6561*(z+2**e):
                            exceptions[c,e,z] += 1
                            if z == 25028:
                                assert (p,i) == (13181,7)
            z = (3*z+1)//2 if z%2 else z//2
            i += 1
        assert z in (1,2) and {1,2} <= seen
        assert max(seen) < 675743
    print("Narrow intervals", sorted(exceptions.items()))
    assert set(exceptions) == {(27,2,25028),(27,3,75086),(9,1,2780),(9,3,25028),(9,4,75086)}
    visited = 0
    for r in range(3,12):
        row = report(r,6)
        n = row["start"]
        visited += reverse_check(n,at(n,24+2*r),8+r+6)
        if r == 11:
            visited += reverse_check(n,at(n,47),19+5)
    for r in range(12,18):
        for lift in (0,1,137):
            row = report(r,6,lift)
            n, j = row["start"], row["first_meeting"]
            assert j == (51,57,59,57,63,61)[r-12]
            visited += reverse_check(n,at(n,j-1),8+r+6)
            relaxed = report(r,7,lift)
            assert relaxed["first_meeting"] is None and relaxed["witnessed_at"] == j
    print("Inverse nodes on the small examples", visited)
    nodes = 0
    for r in range(18,44):
        a = report(r,6)
        x = a["start"]
        d = 24+2*r
        if r in (18,19,20,26,27):
            assert a["first_meeting"] == d+7
            nodes += reverse_check(x,at(x,d+6),r+14)
        else:
            assert a["first_meeting"] is None
            nodes += reverse_check(x,at(x,d+8),r+14)
    for r in (11,15,17,26,27):
        a = report(r,6)
        nodes += reverse_check(a["start"],a["common_value"],r+13)
    print("Inverse nodes for the interval and the lower allowance", nodes)
    hits = []
    for r in range(3,159):
        # Walk both actual clocks independently of the difference scan.
        t = index(r,6)
        n, p = 852989+PERIOD*t, 599081+6291456*t
        x, u = walk(n,20+2*r)
        y, v = walk(p,35+2*r)
        match = None
        for s in range(1,2*r+2):
            u, v = u+x%2, v+y%2
            x, y = ordinary(x), ordinary(y)
            if x==y and v==u+6:
                match = s
                break
        assert match==alignment(r)
        if match is not None:
            hits.append((r,match))
    assert hits == [(11,5),(15,7),(17,7),(26,11),(27,11),(158,79)]
    print("Persistent matches through 158 rises", hits)
    case = report(158,6)
    assert (case["first_meeting"],case["excluded_through"],
            case["witnessed_at"],case["checkpoint_steps"]) == (415,414,415,430)
    assert (case["least_allowance_at_witness"], case["unique_checkpoint_at_allowance_six"]) == (6,case["checkpoint"])
    for allowance in (7, 11, 137, 415):
        higher = report(158, allowance)
        assert (higher["first_meeting"], higher["excluded_through"]) == (415, 414)
        assert higher["unique_checkpoint_at_requested_allowance"] == higher["checkpoint"]
    for r in (156, 157, 158, 159, 172, 173, 256):
        for allowance in (6, 7, 10, 11, 12):
            assert report(r, allowance)["excluded_through"] >= 20+2*r+78
    tests = 0
    for r in [*range(3,28),37,44,137,158,256,512]:
        for a in (6,7,10,25,137):
            for lift in (0,1,2**64+17):
                report(r,a,lift)
                tests += 1
    print("Ordinary landing replays", tests)
    # These affine branches have disjoint ternary residues. The right
    # branch can match any prescribed binary prefix of the left.
    for i in (0, 1, 137, 2**112+1):
        a = 1825102951421+53496602689536*i
        b = 25748137899005+53496602689536*i
        p = 900268869161+26388279066624*i
        assert a%6561 == 4433 and b%6561 == 59 and a%2**25 == b%2**25
        assert p < a and p%12 == 5 and walk(p,33) == (at(a,3),13)
        assert walk(a,3)[1] == 1
        reverse_check(a,at(a,2),13)
        reverse_check(a,at(a,30),22)
        reverse_check(b,at(b,30),23)
        for n in (a,b):
            x = at(n,31)
            z = (x-1)//3
            assert z < n and z%12 == 5 and ordinary(z) == x
    print("Four paired lifts passed. Left 31 to 3, right 31 to 31.")
    print("Eleven rises reach the first meeting at step 47 with 19 versus 25 odd moves.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--rises", type=int, default=11)
    parser.add_argument("--allow", type=int, default=6, help="extra odd updates allowed")
    parser.add_argument("--lift", type=int, default=0)
    args = parser.parse_args()
    if not __debug__:
        parser.error("the reader needs Python assertions enabled")
    if args.check:
        checks()
        return
    try:
        print(json.dumps(report(args.rises, args.allow, args.lift), indent=2))
    except ValueError as err:
        parser.error(str(err))


if __name__ == "__main__":
    main()
