"""Count the children removed on address 852989 by the shorter clocks.

Each prefix is lifted from an affine pair, then restricted to the old
survivors. This calculation uses separate sparse tables for the seven
disjoint index progressions. Lean propagates a single packed table.
"""
from argparse import ArgumentParser
from collections import Counter
from decimal import Decimal, localcontext
from phase_floor import EXTRA, evaluate
from side_step import alignment, index, walk

BASE = 27275255987189237475816995865030097886046876035124059991541128785237374851057204329359070232197634989303


def routes():
    yield 1, 1, 0
    for r in range(3,159):
        s = alignment(r)
        if s is None:
            continue
        d = r+s+2
        yield d, (2*index(r,6)) % 2**d, r


def check_lift(d, a, r, lift):
    j = a+2**d*lift
    n = 852989+4478976*j
    if r:
        t = j//2
        p = 599081+6291456*t
        q = 20+2*r+alignment(r)
        h = q+15
    else:
        p, q, h = 3744809+6291456*(j//2), 21, 36
    assert 0<p<n and p%12==5
    x, c = walk(n,q)
    y, u = walk(p,h)
    assert x==y and u-c==6
    if r:
        assert walk(n,q-1)[0] != walk(p,h-1)[0]
        # Same earlier parity prefix, opposite final bit.
        other = j ^ (2**(d-1))
        v = 852989+4478976*other
        w = 599081+6291456*(other//2)
        assert walk(v,q)[0] != walk(w,h)[0]


def count(d, a, length):
    state, score, stop = evaluate(852989+4478976*a, d)
    assert stop is None
    grid = Counter({(state,score):1})
    for i in range(d+1,length+1):
        later = Counter()
        for (r,s), copies in grid.items():
            for z,c in ((14*r%27,s),((3*r+1)*14%27,s+1)):
                if 485*c+1045>=306*(11+i)+EXTRA[z]:
                    later[z,c] += copies
        grid = later
    return sum(grid.values())


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("replay needs assertions enabled")
    prev = []
    total = 0
    for d,a,r in routes():
        assert 0<=a<2**d
        assert all(a%2**min(d,e)!=b%2**min(d,e) for e,b in prev)
        prev.append((d,a))
        for lift in (0,1,137,2**500+25):
            check_lift(d,a,r,lift)
        if args.check:
            observed = sum(evaluate(852989+4478976*(a+2**d*i),d+6)[2] is None for i in range(64))
            assert observed==count(d,a,d+6)
        amount = count(d,a,352)
        print("rise", r or "odd", "bits", d, "index", a, "removed", amount)
        total += amount
    assert len(prev)==7
    if args.check:
        assert total == 582060367470346771346420565428472713451688775882636347286230083469852826487550364246720809350092392
    print("All seven",total)
    print("Remaining",BASE-total)
    with localcontext() as ctx:
        ctx.prec = 14
        print("Percent removed",100*Decimal(total)/BASE)


if __name__ == "__main__":
    main()
