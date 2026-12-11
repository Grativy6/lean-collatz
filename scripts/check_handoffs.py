#!/usr/bin/env python3
"""Independently replay the handoff readings and split covers. No Lean imports."""
import argparse
from collections import deque
import json
from pathlib import Path
import re

from find_routes import PERIOD, candidate, forward

ROOT = Path(__file__).resolve().parents[1]
PHASE = {r: next(e for e in range(54) if (2**e * r) % 81 == 4)
         for r in range(81) if r % 3}


def ordinary(n):
    return n//2 if n % 2 == 0 else 3*n+1


def at(n, steps):
    for _ in range(steps):
        n = ordinary(n)
    return n


def smaller_read(q, y):
    e = PHASE[y % 81]
    numerator = 2**e*y-4
    r, remainder = divmod(numerator,81)
    assert remainder == 0
    return (r,e) if r < q else None


def old_addresses():
    candidates = {n for n in range(5,PERIOD,12) if candidate(n)}
    source = (ROOT/"CollatzMarks/RouteData.lean").read_text(encoding="utf-8")
    routes = re.findall(r'⟨(\d+), (\d+), (\d+), "([FEO]+)"⟩', source)
    assert len(routes) == 77
    for d,t,r,_ in routes:
        candidates.difference_update(range(int(r),PERIOD,int(d)*int(t)))
    assert len(candidates) == 44697
    return candidates


def replay_walk(stride, start, word):
    for move in word:
        if move == "F":
            assert stride % 2 == 0
            stride, start = forward(stride,start)
        elif move == "E":
            stride, start = 2*stride, 2*start
        elif move == "O":
            assert stride % 3 == 0 and start % 3 == 2
            stride, start = 2*stride//3, (2*start-1)//3
        else:
            raise ValueError(move)
    return stride,start


def checked_covers(old):
    source = (ROOT/"CollatzMarks/SplitCover.lean").read_text(encoding="utf-8")
    entries = re.findall(r'⟨(\d+),(\d+),(\d+),(\["[FEO]+"(?:,"[FEO]+")*\])⟩', source)
    # Each row's list is also valid JSON. The length determines its refinement.
    assert len(entries) == 32
    remaining = set(old)
    children = 0
    for d,t,r,encoded in entries:
        m = int(d)*int(t)
        r = int(r)
        words = json.loads(encoded)
        assert PERIOD % m == 0 and 0 <= r < m and len(words) > 0
        for j,word in enumerate(words):
            stride, start = m*len(words), r+m*j
            end_stride, end_start = replay_walk(stride,start,word)
            assert end_stride <= stride and end_start < start
            assert end_stride % 12 == 0 and end_start % 12 == 5
        remaining.difference_update(range(r,PERIOD,m))
        children += len(words)
    assert len(remaining) == 44074 and 236201 in remaining
    return remaining,children


def period_readings():
    proper, zero = 0, 0
    latest = (0,None,None)
    for q in range(1,(PERIOD-17)//384+1):
        y = 5+108*q
        for clock in range(4097):
            hit = smaller_read(q,y)
            if hit:
                r,e = hit
                assert at(17+384*r,10+e) == y
                if r:
                    proper += 1
                    if clock > latest[0]:
                        latest = (clock,q,r)
                else:
                    zero += 1
                break
            y = ordinary(y)
        else:
            raise AssertionError(f"No read before the test cap at index {q}")
    assert (proper,zero,latest) == (10929,734,(350,8699,5680))
    return proper,zero,latest


def three_exponent(n):
    e = 0
    while n % 3 == 0:
        e += 1
        n //= 3
    return e


def finds_route(start, stride):
    """A fixed-parity forward segment followed by actual inverse shortcut moves."""
    A,b,j = stride,start,0
    extra_threes = three_exponent(stride)-1
    while True:
        # If there are h inverse moves, the final slope constraint gives
        # 2^h <= 2^j * 3^extra_threes. The final stride still contains a 3.
        max_depth = j + (3**extra_threes).bit_length()-1
        queue = deque([(A,b,0,three_exponent(A)-1)])
        seen = set()
        while queue:
            C,c,depth,budget = queue.popleft()
            if (C,c) in seen:
                continue
            seen.add((C,c))
            if C <= stride and c < start and C % 12 == 0 and c % 12 == 5:
                return True
            if depth >= max_depth or C*2**budget > stride*3**budget:
                continue
            if budget and c % 3 == 2:
                queue.append((2*C//3,(2*c-1)//3,depth+1,budget-1))
            queue.append((2*C,2*c,depth+1,budget))
        if A % 2:
            return False
        A,b = forward(A,b)
        j += 1


def rediscover(old):
    remaining = set(old)
    for split in (1,2,3,4,6,12):
        removed = {a for a in remaining
                   if all(finds_route(a+PERIOD*i, PERIOD*split) for i in range(split))}
        remaining -= removed
    return remaining


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rediscover", action="store_true",
                        help="repeat the slower search before comparing the surviving address set")
    args = parser.parse_args()
    old = old_addresses()
    remaining,children = checked_covers(old)
    if args.rediscover:
        assert rediscover(old) == remaining
    proper,zero,latest = period_readings()
    print(json.dumps({"period":PERIOD,"previous":len(old),"removed":len(old)-len(remaining),
                      "remaining":len(remaining),"child_routes":children,"positive_first_reads":proper,
                      "zero_first_reads":zero,"latest_positive_first_read":[*latest],
                      "rediscovered":args.rediscover},indent=2))


if __name__ == "__main__":
    main()
