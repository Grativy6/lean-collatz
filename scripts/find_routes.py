#!/usr/bin/env python3
"""Discover and replay forward/inverse witnesses for the two published residue tests."""
import argparse
from collections import deque
from pathlib import Path
import re

PERIOD = 2048 * 2187
ROOT = Path(__file__).resolve().parents[1]


def candidate(n):
    binary = n % 128 != 17 and (n % 8 == 1 or n % 128 == 125 or n % 2048 == 2037)
    ternary = n % 3 == 2 and n % 27 != 20 and n % 81 != 71 and n % 243 != 107 and n % 2187 != 2186
    return binary and ternary


def forward(stride, start):
    if start % 2:
        return 3 * stride // 2, (3 * start + 1) // 2
    return stride // 2, start // 2


def find_route(start):
    """Up to 11 fixed-parity forward moves, then up to 16 inverse moves."""
    stride, base, word = PERIOD, start, ""
    queue = deque()
    while True:
        queue.append((stride, base, word))
        if stride % 2:
            break
        stride, base = forward(stride, base)
        word += "F"

    seen = {(s, b) for s, b, _ in queue}
    for depth in range(17):
        for _ in range(len(queue)):
            stride, base, word = queue.popleft()
            if stride <= PERIOD and base < start and stride % 12 == 0 and base % 12 == 5:
                return word
            if depth == 16:
                continue
            parents = []
            if stride % 3 == 0 and base % 3 == 2:
                parents.append((2 * stride // 3, (2 * base - 1) // 3, "O"))
            if stride < 12 * PERIOD:
                parents.append((2 * stride, 2 * base, "E"))
            for s, b, letter in parents:
                if (s, b) not in seen:
                    seen.add((s, b))
                    queue.append((s, b, word + letter))
    return None


def primitive_modulus(start, word):
    forwards = word.count("F")
    odd = 0
    for _ in range(forwards):
        odd += start % 2
        _, start = forward(0, start)
    inverses = len(word) - forwards
    twos = max(2, forwards, forwards + 2 - inverses)
    threes = max(1, 1 + word.count("O") - odd)
    return 2 ** twos * 3 ** threes


def discover():
    candidates = set()
    families = {}
    for n in range(5, PERIOD, 12):
        if not candidate(n):
            continue
        candidates.add(n)
        word = find_route(n)
        if word is None:
            continue
        m = primitive_modulus(n, word)
        assert PERIOD % m == 0
        key = (m, n % m)
        if key not in families or (len(word), word) < (len(families[key]), families[key]):
            families[key] = word

    kept = []
    for (m, r), word in sorted(families.items()):
        if any(m % old_m == 0 and r % old_m == old_r for old_m, old_r, _ in kept):
            continue
        kept.append((m, r, word))
    remaining = candidates.copy()
    for m, r, _ in kept:
        remaining.difference_update(range(r, PERIOD, m))
    return kept, len(candidates), len(remaining)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="match the derived list against the Lean witnesses")
    args = parser.parse_args()
    families, before, after = discover()
    if args.check:
        source = (ROOT / "CollatzMarks/RouteData.lean").read_text(encoding="utf-8")
        entries = re.findall(r'⟨(\d+), (\d+), (\d+), "([FEO]+)"⟩', source)
        recorded = [(int(a) * int(b), int(r), w) for a, b, r, w in entries]
        if recorded != families or (before, after) != (157027, 44697):
            raise SystemExit("Search and Lean family table disagree.")
    print(f"{len(families)} routes, {before} original addresses, {after} remaining, period {PERIOD}.")


if __name__ == "__main__":
    main()
