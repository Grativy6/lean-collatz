"""Three first meetings after the same forward parity record.

Walk the visitors directly. The exclusions use Full158.Exact.
Use --check to run an independent reverse search at the early cut.
"""
from argparse import ArgumentParser
from math import gcd, isqrt
import json

from first_158 import INDEX, VISIT
from side_step import PERIOD, walk


def entrances(n, step=19, budget=11):
    """All marked visitors at one actual value, within the specified budget.

    With h odd moves left the attainable value is below 2*n*(3/2)^h.
    Halvings are free. Any multiple of three is unreachable from a mark.
    """
    y, a = walk(n, step)
    stack = [(y, 0, 0)]
    limit = [2*n*3**j for j in range(a+budget+1)]
    visits, hits = 0, []
    while stack:
        x, j, h = stack.pop()
        visits += 1
        left = a+budget-h
        if x%3 == 0 or (x << left) >= limit[left]:
            continue
        if x < n and x%12 == 5:
            assert walk(x, j) == (y, h)
            hits.append((x, j, h))
        stack.append((2*x, j+1, h))
        if left and x%6 == 4:
            stack.append((x//3, j+1, h+1))
    return visits, hits


# Each entry stores original time, visitor time and first visitor.
# The extra 17 progressions are proved in Full158.{Join,Direct,Twelve}.
EXTRA = {
    114: (19, 50, 1008302969), 123: (19, 50, 1087839401),
    204: (19, 49, 901833641), 260: (3, 34, 2298560633),
    269: (3, 34, 2378097065), 285: (19, 50, 2519495165),
    342: (3, 34, 3023225897), 350: (3, 33, 1546962473),
    360: (19, 50, 3182298761), 431: (3, 34, 3809752829),
    474: (19, 50, 4189760225), 506: (3, 34, 4472556425),
    524: (19, 50, 4631629289), 561: (19, 50, 4958612393),
    620: (3, 34, 5480017889), 670: (3, 34, 5921886953),
    706: (0, 31, 6240032681),
}


def first(t, d):
    """Return a witness, or None if excluded through the certified deadline."""
    q, r = divmod(t, 729)
    if d == 12 and r in EXTRA:
        i, j, base = EXTRA[r]
        return i, j, base+3*2**(j-i)*q
    if d >= 11 and r%243 in (53, 150):
        a, j, base = (3, 31, 351917033) if r%243 == 53 else (19, 47, 994836521)
        return a, j, base+1610612736*(t//243)
    if d >= 6 and t%2**238 == INDEX:
        return 415, 430, VISIT+6291456*t
    return None


def case(length, r, lift=0):
    """Choose the residue independently of the low binary digits."""
    stride = 2**max(238, length)
    t = INDEX+stride*((r-INDEX)*pow(stride, -1, 243)%243+243*lift)
    n, v = 852989+PERIOD*t, VISIT+6291456*t
    q, residue = divmod(t, 243)
    assert residue == r and t%2**238 == INDEX
    assert n%2**length == (852989+PERIOD*INDEX)%2**length
    y, a = walk(n, 415)
    assert v < n and v%12 == 5 and a == 166 and walk(v, 430) == (y, 172)
    out = dict(index=t, residue=r, start=n, first_at_six=415, visitor_at_six=v)
    i, j, p = first(t, 11)
    i12, j12, p12 = first(t, 12)
    value12, bill12 = walk(n, i12)
    common12, fee12 = walk(p12, j12)
    assert p12 < n and p12%12 == 5 and value12 == common12 and fee12 <= bill12+12
    out.update(first_at_twelve=i12, visitor_at_twelve=p12, visitor_steps_at_twelve=j12)
    x, b = walk(n, i)
    assert p < n and p%12 == 5 and walk(p, j) == (x, b+(6 if i==415 else 11))
    return dict(out, first_at_eleven=i, visitor=p, visitor_step=j)


def options(m, z, d, h):
    """Return actual starts witnessing each possible answer, or none.

    A cell is a progression modulo G on the original start. Solve
    the linear congruence for its first nonnegative lift. This differs
    from the Lean reader's two separate compatibility tests.
    """
    if m <= 0 or not 0 <= z < m or not 0 <= d <= 12 or not 0 <= h <= 415:
        raise ValueError("require m>0, 0<=z<m, 0<=allowance<=12, 0<=deadline<=415")
    stride = 2**238
    period = PERIOD*stride*729
    common = gcd(period, m)
    inverse = pow(period//common, -1, m//common)
    result = {}
    for arm in (INDEX-stride//2, INDEX):
        for r in range(729):
            t0 = arm+stride*((r-arm)*pow(stride, -1, 729)%729)
            n0 = 852989+PERIOD*t0
            delta, rem = divmod(z-n0, common)
            if rem:
                continue
            lift = delta*inverse%(m//common)
            t = t0+stride*729*lift
            n = n0+period*lift
            assert n%m == z and n == 852989+PERIOD*t and t%stride == arm and t%729 == r
            witness = first(t, d)
            yes = witness is not None and witness[0] <= h
            key = "yes" if yes else "no"
            if key in result:
                continue
            info = dict(start=n, index=t, index_mod_729=r, binary_class=int(arm == INDEX))
            if yes:
                i, j, p = witness
                value, paid = walk(n, i)
                y, fee = walk(p, j)
                assert 0 < p < n and p%12 == 5 and value == y and fee <= paid+d
                info.update(first=i, visitor=p, visitor_step=j)
            else:
                info.update(excluded_through=h)
            result[key] = info
            if len(result)==2:
                return result
    return result


def windows():
    """Replay all admissible mirror offsets using integer square roots."""
    count = 0
    for rises in range(156, 175):
        for excess in range(12):
            exponent = 156+2*excess-rises
            if exponent < 0:
                continue
            for seed in range(5, isqrt(1 << exponent)+1, 2):
                if seed%3 == 0:
                    continue
                v, odds = seed, 0
                for _ in range(rises+excess):
                    odds += v%2
                    v = (3*v-1)//2 if v%2 else v//2
                if v <= 1:
                    continue
                suffix = max(0, rises-odds)
                x = (pow(3, -suffix, 2**78)-v)%2**78
                seen = 0
                for _ in range(78):
                    seen += x%2
                    x = (3*x+1)//2 if x%2 else x//2
                assert seen != suffix
                count += 1
    print(count, "nontrivial mirror exclusions across rises 156 through 174.")


def receipts():
    for m,z,d,h,keys in (
        (12, 0, 11, 415, set()), (12, 5, 11, 415, {"yes","no"}),
        (531441, 516191, 11, 3, {"yes"}), (531441, 59, 11, 18, {"no"}),
        (531441, 59, 11, 19, {"yes"}), (531441, 463703, 11, 414, {"no"}),
        (531441, 463703, 11, 415, {"yes","no"}), (6561, 2246, 11, 20, {"no"}),
        (531441, 487760, 12, 0, {"yes","no"}), (1594323, 487760, 12, 0, {"yes"}),
        (1, 0, 0, 0, {"no"}), (1, 0, 10, 415, {"yes","no"})):
        assert options(m,z,d,h).keys() == keys
    # At full precision all cells have a definite answer.
    m = 2**250*3**12
    for r in range(243):
        t = case(137, r)["index"]
        for x in (t, t+2**237*243):
            n = 852989+PERIOD*x
            out = options(m,n%m,11,415)
            yes = x==t or r in (53,150)
            assert out.keys() == ({"yes"} if yes else {"no"})
    print("12 partial readings and 486 full readings checked.")


def additional():
    count = 0
    for q in (0, 1, 137):
        for r in range(729):
            t = 729*q+r
            n = 852989+PERIOD*t
            _, hits = entrances(n, 19, 12)
            if r not in EXTRA and r%243 not in (53, 150):
                assert not hits
                continue
            i, j, p = first(t, 12)
            value, used = walk(n, i)
            assert p < n and p%12 == 5
            assert walk(p, j) == (value, used+(12 if r in EXTRA else 11))
            assert (p, j+19-i, 20 if r in EXTRA else 19) in hits
            if i:
                assert not entrances(n, i-1, 12)[1]
            count += 1
    assert count == 69 and len(EXTRA)==17
    print("2,187 starts at twelve. 23 early residues per sweep, including 17 new ones.")


def checks():
    additional()
    windows()
    receipts()
    # Concrete walks, with no fuel cutoff and no symbolic tree.
    total = 0
    for q in (0, 1, 2**137+17):
        for r in range(243):
            n = 852989+PERIOD*(243*q+r)
            for step in (19, 20):
                visits, hits = entrances(n, step)
                total += visits
                if r in (53, 150):
                    p = 1610612736*q+(351917033 if r==53 else 994836521)
                    assert hits == [(p, step+28, 19)]
                    assert not entrances(n, 2 if r==53 else 18)[1]
                else:
                    assert not hits
    print("729 starts at both cuts,", total, "inverse nodes. Only residues 53 and 150.")
    # Check the small projection through its first repeated value.
    matches, peak = [], 0
    for p in range(5, 13182, 12):
        x, j, seen = p, 0, set()
        while x not in seen:
            seen.add(x)
            peak = max(peak, x)
            assert x not in (225259, 225260)
            if x == 75086:
                matches.append((p, j))
            x = (3*x+1)//2 if x%2 else x//2
            j += 1
        assert x in (1, 2)
    assert matches == [(9257, 16)] and peak == 638468
    print("1,099 projections. Peak", peak, "and unique 75086 visit", matches[0])
    for length in (0, 137, 249, 250, 415, 1024, 4096):
        for lift in (0, 1, 137):
            rows = [case(length, r, lift) for r in (53, 150, 129, 137)]
            assert [x["first_at_eleven"] for x in rows] == [3, 19, 415, 415]
            values = [x["start"] for x in rows]
            for _ in range(length):
                assert len({x%2 for x in values}) == 1
                values = [(3*x+1)//2 if x%2 else x//2 for x in values]
    print("21 four-row comparisons, including 4,096 shared inputs.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--read", nargs=4, type=int, metavar=("M", "Z", "ALLOWANCE", "DEADLINE"),
                        help="an original start is Z modulo M on the declared 237-bit family")
    parser.add_argument("--length", type=int, default=137)
    args = parser.parse_args()
    if not __debug__:
        parser.error("the replay needs assertions enabled")
    if args.read is not None:
        try:
            evidence = options(*args.read)
        except ValueError as err:
            parser.error(str(err))
        status = "outside" if not evidence else "open" if len(evidence)==2 else next(iter(evidence))
        print(json.dumps({"answer":status, "witnesses":evidence}, indent=2))
        return
    if not 0 <= args.length <= 4096:
        parser.error("use a shared length between 0 and 4096")
    if args.check:
        checks()
        return
    print(json.dumps([case(args.length, r) for r in (53, 150, 129, 137)], indent=2))


if __name__ == "__main__":
    main()
