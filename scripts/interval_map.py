#!/usr/bin/env python3
"""Inspect a pair, compare window transfers, or replay the finite controls."""
import argparse
import json
from fractions import Fraction


def path(n, steps):
    """Value and odd count at every ordinary time including zero."""
    odd = 0
    yield n, odd
    for _ in range(steps):
        odd += n % 2
        n = 3*n+1 if n % 2 else n//2
        yield n, odd


def contact(k):
    if k < 1:
        raise ValueError("the half-start must be positive")
    r = ((k+1) & -(k+1)).bit_length()-1
    u = (k+1) >> r
    side = (3**r*u-1) % 4
    result = {"half_start": k, "starts": [2*k, 2*k+1], "rise": r, "exit_mod_4": side}
    if r < 2 or side != 2:
        return dict(result, meeting="outside this turn")
    h = 2*r+3
    left, right = (list(path(n, h)) for n in result["starts"])
    if left[h] != right[h] or {v for v, _ in left[:h]} & {v for v, _ in right[:h]}:
        raise AssertionError("independent clocks disagree with the turn formula")
    return dict(result, first_square=h, common_value=left[h][0], odd_updates=left[h][1])


def clock_search(h, fixed=None):
    """All equal-rate matches at one deadline, normalized to the square's boundary."""
    paths = {n: list(path(n, h)) for n in range(1, 44)}
    scores = {}
    for i, j in [(h, v) for v in range(h+1)] + [(v, h) for v in range(h)]:
        for y in range(1, 43):
            end, v = paths[y][j]
            for x in range(27, 44):
                value, u = paths[x][i]
                if value != end:
                    continue
                rate = Fraction(2**i * 6**v, 2**j * 6**u)
                if rate > 1 and (fixed is None or rate == fixed):
                    scores.setdefault((i, j, rate), {})[y] = x
    return [{"clocks": [i, j], "scale_ratio": str(rate), "landing": s,
             "senders": [seen[y] for y in range(s, s+17)]}
            for (i, j, rate), seen in sorted(scores.items()) for s in range(1, 27)
            if all(y in seen for y in range(s, s+17))]


def prices():
    earlier = clock_search(17)
    fast = clock_search(18)
    fixed = Fraction(4, 3)
    old = clock_search(23, fixed)
    slid = clock_search(24, fixed)
    # The classification theorem makes the slowest loop entry decisive here.
    entries = {k: next(i for i, (v, _) in enumerate(path(k, 112)) if v in (1, 2, 4))
               for k in range(27, 44)}
    if earlier or old or not slid or [r["landing"] for r in fast] != list(range(10, 15)):
        raise AssertionError("wrong transfer boundary")
    if any((r["clocks"], r["scale_ratio"]) != ([16, 18], "3/2") for r in fast):
        raise AssertionError("wrong optimum")
    return {"same_offsets": max(entries.values())+3, "slide_four_to_three": slid,
            "free_scale": fast}


def binary(b):
    """Flat enumeration of all residues, independent of Lean's branching list."""
    for r in range(1 << b):
        run = ((r+1) & -(r+1)).bit_length()-1
        if 2 <= run <= b-2 and (pow(3, run, 4)*((r+1) >> run)) % 4 != 3:
            continue
        z, gain = r, 1
        for i in range(1, b+1):
            if z % 2:
                gain *= 3
                z = (3*z+1)//2
            else:
                z //= 2
            q = 4478976 >> i
            # Remove the high part that the i-step profile has carried along.
            intercept = z-gain*(r >> i)
            if gain < 2**i and gain*q+intercept < (q << i)+(r % (1 << i)):
                break
        else:
            yield r


def ternary(d, fuel):
    """Enumerate binary input words forward and mark the ternary outputs they exclude."""
    n = 3**d
    excluded = set()
    for steps in range(1, fuel+1):
        for r in range(1 << steps):
            z, gain = r, 1
            for _ in range(steps):
                if z % 2:
                    gain *= 3
                    z = (3*z+1)//2
                else:
                    z //= 2
            if 2**steps < gain <= n:
                excluded.update(range(z % gain, n, gain))
    return set(range(n))-excluded


def grid(b, d, fuel):
    bits = list(binary(b))
    trits = ternary(d, fuel)
    return {"binary_depth": b, "trit_depth": d, "reverse_fuel": fuel,
            "binary": len(bits), "ternary": len(trits),
            "candidate_pairs": len(bits)*len(trits), "period": 2**(b+1)*3**d}


def check():
    small, large = grid(13, 6, 9), grid(18, 7, 11)
    if (small["binary"], small["ternary"], large["binary"], large["ternary"]) != (297, 394, 6110, 1174):
        raise AssertionError("grid disagreement")
    cost = prices()
    if cost["same_offsets"] != 112:
        raise AssertionError("anchor changed")
    hits = 0
    for k in range(3, 65536, 4):
        result = contact(k)
        hits += "first_square" in result
    for q in (0, 2048, 4096, 8192, 4096*12345):
        cover = {v for x in range(27, 44) for v, _ in path(3*q+x, 18)}
        missing = [y for y in range(10, 31) if not any(v in cover for v, _ in path(2*q+y, 18))]
        if (q == 2048 and 14 not in missing) or (q != 2048 and missing):
            raise AssertionError("stride control failed")
    return {"small": small, "large": large, "separate_clock_checks": hits, "stride_controls": 5}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    action = ap.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true")
    action.add_argument("--prices", action="store_true")
    action.add_argument("--pair", type=int, metavar="K", help="compare 2K and 2K+1")
    args = ap.parse_args()
    try:
        data = check() if args.check else prices() if args.prices else contact(args.pair)
        print(json.dumps(data, indent=2))
    except ValueError as exc:
        ap.error(str(exc))
