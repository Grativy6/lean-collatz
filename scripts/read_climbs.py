"""Find the smaller starts 2**s * u - 1 at the next odd step.

Python 3.10+, standard library only. For the quantifiers, see docs/CLIMBS.md.
The independent offset calculation in --check starts at -1 and peels
the powers of two rather than calling the production residue reader.
"""
import argparse
import json


def choices(h):
    """Return possible numbers of odd moves after the visitor's climb."""
    w = 1 << h
    value = w + 15
    inverse = pow(3, -1, 2*w)
    result = []
    for b in range(h+1):
        seed = value % (2*w)
        x, odd = seed // 2, 0
        for _ in range(h):
            if x & 1:
                odd += 1
                x = 3*x + 1
            x //= 2
        if b == odd and 2*w*x+15 == 3**b*seed+w:
            result.append(b)
        value = value * inverse % (2*w)
    return result


def read(k, u):
    """A partial reader. An empty list has meaning only inside its scope."""
    if k < 2 or u <= 0:
        raise ValueError("k must be at least two and u positive")
    v = 3**(2*k+2) * u
    w = (v-5) & -(v-5)
    h = w.bit_length()-1
    if h < 7:
        return {"scope":"outside the missed bridge", "H":h}
    q = (v-5)//w
    n = 8**k*u-5
    tall = 4*w*w < v
    early = (3*(w-5)) % u != 0
    candidates = []
    for b in choices(h):
        s = 2*k+3-b
        if 0 <= s < 3*k:
            candidates.append({"length":s, "start":2**s*u-1, "ticks":s+2*k+3+h})
    return {"k":k, "u":u, "original":n, "H":h, "through":5*k+h+3, "meeting_value":3*q+1,
            "odd_moves":2*k+3, "tall":tall, "passes_prefix_divisibility_check":early,
            "scope":"complete for this family and deadline" if tall and early else "witnesses only",
            "visitors":candidates}


def intercept(h, b):
    """Attach a time to each odd move, then match the constant term."""
    power = 3**b
    remainder = (1 << h)-15+power
    previous = 0
    while power > 1:
        if remainder <= 0:
            return False
        shift = (remainder & -remainder).bit_length()-1
        if not previous < shift <= h:
            return False
        power //= 3
        remainder -= power << shift
        previous = shift
    return remainder == 0


def step(x):
    return 3*x+1 if x%2 else x//2


def walk(x, t):
    moves = 0
    for _ in range(t):
        moves += x%2
        x = step(x)
    return x, moves


def direct(k, u, q):
    """Follow every smaller visitor until it spends its last allowed odd move."""
    target = 3*q+1
    rows = []
    for s in range(3*k):
        p = (1 << s)*u-1
        t = charge = 0
        while charge <= 2*k+3:
            assert p != q or charge > 2*k+2
            if p == target:
                rows.append((s,t,charge))
            charge += p%2
            p = step(p)
            t += 1
    return rows


def check():
    assert choices(12) == [5,6]
    assert choices(208) == [97,98,103,104,109,110,111,112]
    for h in range(7,209):
        got = choices(h)
        assert got == [b for b in range(h+1) if intercept(h,b)]
        assert all(i%2 and j==i+1 for i,j in zip(got[::2],got[1::2]))
        assert len(got)%2 == 0
    tested = complete = lengths = 0
    for k, depths in [(2,range(7,19)), (5,range(7,19)), (10,range(7,25)),
                      (23,[7,8,11,12,16,34]), (52,[34,43,94]), (137,[12,94,208])]:
        for h in depths:
            m = 2**(h+1)
            a = (2**h+5)*pow(3,-(2*k+2),m)%m
            for u in [a,a+m*(4**h+1)]:
                out = read(k,u)
                assert out["H"] == h
                y,price = walk(out["original"],out["through"])
                assert (y,price) == (out["meeting_value"],out["odd_moves"])
                want = []
                for row in out["visitors"]:
                    assert 0 < row["start"] < out["original"]
                    assert walk(row["start"],row["ticks"]) == (y,price)
                    want.append((row["length"],row["ticks"],price))
                tested += 1
                if out["tall"] and out["passes_prefix_divisibility_check"]:
                    complete += 1
                    lengths += 3*k
                    assert direct(k,u,(y-1)//3) == sorted(want)
    for k in range(4,74):
        period = 2**(3*k+12)
        tag = pow(3,-(2*k+2),8192)*4101%8192
        pick = ((1 << (3*k-1))*tag-2270108)*pow(3,-16,period)%period
        assert k != 4 or pick == 1339236
        assert k != 7 or pick == 3130427236
        for t in [pick,pick+period]:
            original = 236201+4478976*t
            x = walk(original,19)[0]
            u, rem = divmod(x+5,8**k)
            assert not rem and x==4540211+86093442*t
            out = read(k,u)
            assert out["H"]==12
            ok = False
            for row in out["visitors"]:
                checkpoint = 4*row["start"]+1
                if checkpoint%12==5 and checkpoint<original:
                    ok = True
                    assert walk(original,19+out["through"])[0]==walk(checkpoint,2+row["ticks"])[0]
            assert ok
    print("Climbs. 202 rows checked, ordinary examples",tested,
          "complete comparisons",complete,"lengths",lengths,"checkpoint handoffs",140)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="?", default=23)
    parser.add_argument("u", type=int, nargs="?", default=4933)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
    else:
        try:
            print(json.dumps(read(args.k,args.u),indent=2))
        except ValueError as error:
            parser.error(str(error))
