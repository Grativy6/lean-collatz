#!/usr/bin/env python3
"""Independent forward replay of the 18-bit and seven-trit reductions."""
import argparse
from collections import defaultdict
from after_turn import labels
from interval_map import ternary


def walk(p, horizon):
    """Yield elapsed shortcuts, odd moves and current value."""
    a = 0
    for s in range(horizon + 1):
        yield s, a, p
        if p % 2:
            a += 1
            p = 3*p + 1
        p //= 2


def binary_rows(b):
    """Run starts forward rather than walking backwards from the known target."""
    before = set(labels(b))
    targets = defaultdict(list)
    for r in before:
        _, a, z = list(walk(r, b))[-1]
        targets[z].append((r, a))
    removed = set()
    for p in range(1, 1 << b):
        for s, a, y in walk(p, b):
            for r, cap in targets.get(y, ()):
                if p < r and a <= cap and (1 << s)*(y+1) < (3**a)*(r+1):
                    removed.add(r)
    return before - removed


def trit_rows(d, h):
    """Lift all incoming parity words. Each endpoint determines a congruence."""
    m = 3**d
    first = ternary(d, h-1)
    direct, neighbor = set(), set()
    for s in range(1, h+1):
        for p in range(1 << s):
            _, a, y = list(walk(p, s))[-1]
            gain = 3**a
            # Direct endpoint 2k+1 before its first step.
            if a <= d and 2*(1 << s) < gain:
                k = ((y-1)*pow(2, -1, gain)) % gain
                direct.update(range(k, m, gain))
            if y % 3 != 2 or a > d+1 or not a:
                continue
            space = gain // 3
            # After a shortcut the two endpoints are (3k+1)/2 and 3k+2.
            if 3*(1 << s) < 2*gain:
                first.difference_update(range(((2*y-1)//3) % space, m, space))
            if 3*(1 << s) < gain:
                neighbor.update(range(((y-2)//3) % space, m, space))
    if not direct <= neighbor:
        raise ValueError("a direct approach vanished after advancing the endpoint")
    return first, first-direct, first-neighbor


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="also verify the stated counts and the four late exclusions")
    args = parser.parse_args()
    bits = binary_rows(18)
    first, direct, full = trit_rows(7, 12)
    stages = (len(bits), len(first), len(direct), len(full))
    if args.check and (stages != (4600, 1159, 1114, 1110) or direct-full != {136, 717, 1896, 2118}):
        raise ValueError(stages)
    print("Binary labels remaining", len(bits))
    print("Ternary labels before partner, at partner, after one step", *stages[1:])
    print("Last four exclusions", sorted(direct-full))
    print("First-pair address bound", len(bits)*len(full), "of", (1 << 19)*3**7)


if __name__ == "__main__":
    main()
