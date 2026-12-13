"""Count the height-12 clock intersections by propagating weights backwards.

Only the reachable residue and score pairs need to be stored. At each
marked prefix, look up the number of descendants surviving at the target
depth. Disjointness lets us add these individual contributions.
"""
import argparse
from collections import Counter
from phase_floor import evaluate, EXACT, EXTRA, HOME, PERIOD


SAVED = 61937146636358761355861558500776775727261299937383019664536476396786354763


def index(k):
    """Solve the odd-coefficient linear congruence from Home.test."""
    d = 3*k+12
    y = 4101*2**(3*k-1)-3**(2*k+2)*2270108
    t = (y*pow(3**(2*k+18), -1, 2**d)) % 2**d
    assert (3**(2*k+2)*(2270108+3**16*t)-4101*2**(3*k-1))%2**d == 0
    return t


def check(bits):
    # Cross-check each seed and its first omission directly.
    sites = {}
    for k in range(4, (bits-12)//3+1):
        d = 3*k+12
        t = index(k)
        r, score, low = evaluate(HOME+PERIOD*t, d)
        assert (r, score) == (20, 12+2*k)
        assert low == (33 if k == 4 else 3*k+22 if k<25 else None)
        for earlier, other in sites.items():
            assert t%2**earlier != other
        if low is None:
            sites[d] = t

    # Walk backwards to compute, for every reachable state, how many of
    # its continuations survive. Keep only the necessary score interval.
    if not sites:
        return {}
    high = [set()]
    for d in range(1,bits+1):
        step = set()
        high.append(step)
        for r, a in high[d-1]:
            for z, c in ((r*14%27,a),((3*r+1)*14%27,a+1)):
                if 485*c+1045>=306*(11+d)+EXTRA[z]:
                    step.add((z,c))
        if d in sites:
            step.add((20, 12+2*((d-12)//3)))
    totals = Counter({state:1 for state in high[bits]})
    population = {}
    for d in range(bits,0,-1):
        if d in sites:
            k = (d-12)//3
            value = totals[20,12+2*k]
            assert value > 0
            population[k] = value
        totals = Counter({(r,a):totals[14*r%27,a]+totals[(3*r+1)*14%27,a+1]
                          for r,a in high[d-1]})
        high.pop()
    return population


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--bits", type=int, default=352)
    args = parser.parse_args()
    if not 0 <= args.bits <= 704:
        parser.error("use 0 through 704 extra bits")
    if args.check:
        if not __debug__:
            parser.error("checks need Python assertions enabled")
        assert not check(86) and check(87) == {25: 1}
        assert index(7) == 3130427236
        counts = check(352)
        assert set(counts) == set(range(25,114))
        assert sum(counts.values()) == SAVED
        print("At 352 extra bits, 89 branches from 25 through 113 contribute.")
        print("After the extra clock correction", EXACT-SAVED)
    if not args.check or args.bits != 352:
        counts = check(args.bits)
    if not args.check:
        print("repeats  depth  index  passing descendants")
        for k, value in sorted(counts.items()):
            print(k, 3*k+12, index(k), value)
    print("Additional cells removed", sum(counts.values()))


if __name__ == "__main__":
    main()
