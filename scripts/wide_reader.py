"""Read the six Collatz return families and replay the two clock collisions.

Try python3 -B scripts/wide_reader.py 112047 --turns 4 --clock 45.
Only the finite examples use the reader. The general theorems are in
CollatzMarks/Wide*.lean. No network or additional packages required.
"""
import argparse
from collections import Counter
import json

from exit_reader import active, ordinary, origin, require
from swap_reader import front, offset


# n = stride*a + base, r = s + shift, swap time = delay + 2*r.
# q = modulus*a + entry. Entries follow the order in Wide.shape.
FAMILIES = (
    (24, 7, 1, 6, 16, 4),
    (108, 67, 0, 10, 32, 19),
    (108, 103, 0, 11, 64, 60),
    (108, 55, 0, 12, 128, 64),
    (324, 91, 0, 13, 128, 35),
    (216, 175, 1, 11, 128, 103),
)


def pair(q):
    return 18*q + 13, 3*q + 2


def parents(w):
    decoded = origin(w)
    if decoded is None:
        return
    n, r = decoded
    for label, (stride, base, shift, delay, modulus, entry) in zip("ABCDEF", FAMILIES):
        if n % stride == base and r >= shift:
            q, dt = modulus*(n//stride) + entry, delay + 2*r
            # Independent direction. Never accept an inverse edge on its name.
            require(tuple(ordinary(x, dt) for x in pair(q)) == pair(w)[::-1], (q, dt, w))
            yield q, dt, label


def histories(w, turns, clock=None):
    if w < 0 or turns < 0 or (clock is not None and clock < 0):
        raise ValueError("Arrival, turns and clock must be nonnegative.")
    layer = [(w, 0, "")]
    for depth in range(turns):
        layer = [(q, dt+t, label+suffix) for child, t, suffix in layer
                 for q, dt, label in parents(child)
                 if clock is None or dt+t+8*(turns-depth-1) <= clock]
        if not layer:
            break
    expected = pair(w) if turns % 2 == 0 else pair(w)[::-1]
    result = []
    for q, t, word in sorted(layer):
        if clock is not None and clock != t:
            continue
        actual = tuple(ordinary(x, t) for x in pair(q))
        require(actual == expected, (q, word, actual))
        result.append(dict(sender=q, word=word, elapsed=t, output=actual))
    return result


def entered(q):
    return (q % 16 == 4 or q % 32 == 19 or q % 64 == 60 or q % 128 in (64, 35, 103))


def kept(q):
    return active(q) and (not entered(q) or q % 6561 == 4920)


def controls():
    for q in range(128):
        require(entered(q) == (offset(q, 7) is not None), ("entry", q))
    a, b = histories(112047, 4, 45)
    require((a["sender"], b["sender"]) == (50307747, 301846464), (a, b))
    for entry in a, b:
        q = entry["sender"]
        require(front(q, 6)["retained"] and not kept(q), ("screen", q))
    u, v = origin(a["sender"])[0], origin(b["sender"])[0]
    require(ordinary(u, 54) == ordinary(v, 52) == a["output"][0], (u, v))
    require(ordinary(u, 145) == ordinary(v, 143) == 1, (u, v))
    require(u % 3 == v % 3 and u % 9 != v % 9, (u, v))
    x, y = histories(402, 3, 26), histories(402, 2, 26)
    require(len(x) == len(y) == 1 and x[0]["output"] == y[0]["output"][::-1], (x, y))
    counts = Counter((active(q), kept(q)) for q in range(839808))
    require(counts == {(False, False): 542943, (True, False): 12055, (True, True): 284810}, counts)
    return dict(four_turns=[a, b], clock_only=x+y, period=839808, retained=counts[True, True],
                removed=counts[True, False], scope="Static q screen for a least failing unit")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("arrival", nargs="?", type=int)
    ap.add_argument("--turns", type=int)
    ap.add_argument("--clock", type=int)
    args = ap.parse_args()
    if args.arrival is None and args.turns is None and args.clock is None:
        report = controls()
    elif args.arrival is None or args.turns is None:
        ap.error("Give both arrival and --turns, or no arguments for checks.")
    else:
        report = histories(args.arrival, args.turns, args.clock)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
