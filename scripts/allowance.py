"""Three first meetings after the same forward parity record.

Walk the visitors directly. The exclusions use Allowance.Precision.
Use --check to run an independent reverse search at the early cut.
"""
from argparse import ArgumentParser
import json

from first_158 import INDEX, VISIT
from side_step import PERIOD, walk


def entrances(n, step=19):
    """All marked visitors at one actual value, within eleven extra odds.

    With h odd moves left the attainable value is below 2*n*(3/2)^h.
    Halvings are free. Any multiple of three is unreachable from a mark.
    """
    y, a = walk(n, step)
    stack = [(y, 0, 0)]
    limit = [2*n*3**j for j in range(a+12)]
    visits, hits = 0, []
    while stack:
        x, j, h = stack.pop()
        visits += 1
        left = a+11-h
        if x%3 == 0 or (x << left) >= limit[left]:
            continue
        if x < n and x%12 == 5:
            assert walk(x, j) == (y, h)
            hits.append((x, j, h))
        stack.append((2*x, j+1, h))
        if left and x%6 == 4:
            stack.append((x//3, j+1, h+1))
    return visits, hits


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
    if r == 53:
        i, j, p = 3, 31, 351917033+1610612736*q
    elif r == 150:
        i, j, p = 19, 47, 994836521+1610612736*q
    elif r == 129:
        assert (32*t+3)%243 == 0
        i, j, p = 415, 430, v
    else:
        return dict(out, first_at_eleven=None, known_interval=[21, 415])
    x, b = walk(n, i)
    assert p < n and p%12 == 5 and walk(p, j) == (x, b+(6 if i==415 else 11))
    return dict(out, first_at_eleven=i, visitor=p, visitor_step=j)


def checks():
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
            assert [x["first_at_eleven"] for x in rows] == [3, 19, 415, None]
            values = [x["start"] for x in rows]
            for _ in range(length):
                assert len({x%2 for x in values}) == 1
                values = [(3*x+1)//2 if x%2 else x//2 for x in values]
    print("21 four-row comparisons, including 4,096 shared inputs.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--length", type=int, default=137)
    args = parser.parse_args()
    if not __debug__:
        parser.error("the replay needs assertions enabled")
    if not 0 <= args.length <= 4096:
        parser.error("use a shared length between 0 and 4096")
    if args.check:
        checks()
        return
    print(json.dumps([case(args.length, r) for r in (53, 150, 129, 137)], indent=2))


if __name__ == "__main__":
    main()
