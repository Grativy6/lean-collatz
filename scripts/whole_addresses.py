"""Produce an ordinary two-clock meeting for any lift of four addresses.

--check replays a separate certificate of 55 affine routes for all lifts.
Each word first takes F shortcuts, then takes inverse steps E (double)
and O (the odd predecessor of a shortcut). No orbit search is needed.
"""
import argparse
import json
from collections import defaultdict
from math import lcm
from pathlib import Path

from check_handoffs import PERIOD, at, checked_covers, old_addresses, replay_walk

REMOVED = {680153, 1502465, 1632593, 4249337}


def route(n):
    """Return the forward length, inverse word and optional transfer height."""
    if n % PERIOD not in REMOVED:
        raise ValueError("no route here for this address")
    if n % 4096 == 337:
        return 12, "OEO", None
    if n % 8192 == 5881:
        return 13, "EEO", None
    if n % 8192 == 1785:
        return 13, "OOEEEEO", None
    if n % 4096 == 2385:
        return 12, "EEOOOOOOEEOOE", 2*n+5
    w = 3*(n+4)
    if n % 512 == 217:
        return 9, "EEEEOEOOE", w
    if n % 1024 == 257:
        return 10, "EEEEOEOOOE", w
    assert n % 4096 == 3833
    return 12, "EEEEOEOOEOOE", w


def witness(n):
    length, word, w = route(n)
    x, left = n, 0
    for _ in range(length):
        left += 1+x%2
        x = (3*x+1)//2 if x%2 else x//2
    right = len(word)+word.count("O")
    p = replay_walk(0, x, word)[1]
    if w is not None:
        assert p+1 == w and w%4 == 3 and w%3 == 0
        # Either z or twice z is 1 modulo 3. The second choice reaches
        # 3w-1, one ordinary tick closer to the meeting than w-1.
        r, u = 0, w//3
        while u%3 == 0:
            r, u = r+1, u//3
        longer = (2**r*u)%3 != 1
        h = r+int(longer)
        p = 8*(2**h*u)-3
        right += 4+2*h-int(longer)
    assert 0 < p < n and p%12 == 5
    assert at(n, left) == x == at(p, right)
    return dict(start=n, smaller=p, start_ticks=left, smaller_ticks=right, meeting=x)


def check():
    parents, _ = checked_covers(old_addresses())
    assert REMOVED <= parents and len(parents-REMOVED) == 44070
    routes = defaultdict(list)
    for line in Path(__file__).with_name("whole_routes.txt").read_text().splitlines():
        a, m, r, word = line.split()
        a, m, r = int(a), int(m), int(r)
        assert a in REMOVED and 0 <= r < m and len(word) == len(word.lstrip("F")) + word.count("F")
        stride, n = PERIOD*m, a+PERIOD*r
        step, p = replay_walk(stride, n, word)
        assert step%12 == 0 and p%12 == 5 and 0 < p < n and 0 < step <= stride
        routes[a].append((m, r))
    assert set(routes) == REMOVED and sum(map(len, routes.values())) == 55
    for a, parts in sorted(routes.items()):
        period = lcm(*(m for m, _ in parts))
        hits = [0]*period
        for m, r in parts:
            for i in range(r, period, m):
                hits[i] += 1
        assert all(v == 1 for v in hits)
        for i in [*range(period), 137**17, 2**352-1]:
            witness(a+PERIOD*i)
        print(f"{a}  {len(parts)} routes  {period} quotient residues each covered once")
    # Exercise the unbounded factor stripping beyond the discovery tree.
    for e in (15, 37, 137):
        i = (-(680153+4)//2187 * pow(2048, -1, 3**e)) % 3**e
        n = 680153+PERIOD*i
        assert (n+4)%3**(7+e) == 0
        witness(n)
    print("Four complete addresses removed. Remaining addresses 44070.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("start", type=int, nargs="?")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        if not __debug__:
            parser.error("checks need Python assertions enabled")
        check()
    if args.start is not None:
        if args.start < 1 or args.start%PERIOD not in REMOVED:
            parser.error(f"expected a positive start in {sorted(REMOVED)} modulo {PERIOD}")
        print(json.dumps(witness(args.start)))
    elif not args.check:
        for a in sorted(REMOVED):
            print(json.dumps(witness(a+137*PERIOD)))


if __name__ == "__main__":
    main()
