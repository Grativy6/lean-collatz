#!/usr/bin/env python3
"""Read the two clocks and enumerate the refined first-pair addresses offline."""
import argparse
import json
from collections import Counter

from interval_map import binary, contact, path, ternary

EXAMPLES = (1290985411254651, 5661237296642427, 15215807595088251)


def remove(r, width):
    """Look for a double exit at a reachable odd state <= twice the start.
    Here the upper bits stay symbolic. Count trailing ones directly.
    """
    z, gain = r, 1
    for t in range(width-2):
        if z % 2:
            d = ((z+1) & -(z+1)).bit_length()-1
            if (t+d+2 <= width and gain <= 2**(t+1) and z <= 2*r
                    and (pow(3, d, 4)*((z+1) >> d)) % 4 == 1):
                return t, d
            z = (3*z+1)//2
            gain *= 3
        else:
            z //= 2
    return None


def labels(width):
    return [r for r in binary(width) if remove(r, width) is None]


def grid(b, d, fuel):
    counts = Counter(remove(r, b) for r in binary(b))
    total = sum(counts.values())
    saved = counts[None]
    trits = len(ternary(d, fuel))
    return {"bits": b, "trits": d, "reverse_shortcuts": fuel,
            "previous_binary": total, "removed": total-saved, "kept": saved,
            "ternary": trits, "pair_bound": saved*trits, "period": 2**(b+1)*3**d}


def inspect(v, d=12, cap=42):
    """The question is for the prescribed start and the indicated clock square or rectangle."""
    if min(v, cap) < 0 or d < 3:
        raise ValueError("use v and cap nonnegative and depth at least 3")
    n, w, p = 32*v+7, 81*v+20, 27*v+6
    if d >= (w+1).bit_length() or (w+1) % 2**d:
        raise ValueError("the second segment does not have the required odd prefix")
    i, j = 10+2*d, 2*d+2
    peak = 3**d*((w+1) >> d)-1
    paid = peak % 4 == 0 and j <= cap
    # The trit rule suffices for the universal negative and uniqueness.
    # Positive identities can be checked directly.
    enough = v == 0 or (cap+1)//2 <= v.bit_length() and v % 3**((cap+1)//2) == 0
    data = {"k": n, "v": v, "pair_first_square": 9, "first_clock_cap": i,
            "second_clock_cap": cap, "peak_mod_4": peak % 4, "trit_test": enough,
            "smaller_contact": "yes" if paid else "no" if enough else "open",
            "unit_contact": "no" if enough else "open"}
    if paid:
        x = list(path(n, i))
        y = list(path(p, j))
        if x[i][0] != y[j][0] or p >= n:
            raise AssertionError("mismatched ordinary endpoints")
        data.update(partner=p, clocks=[i, j], value=x[i][0],
                    unique_sender="yes" if enough else "open")
    return data


def demo():
    rows = []
    for v in EXAMPLES:
        a = inspect(v)
        n = a["k"]
        seq = list(path(n, 700))
        a["low_bits"] = [n % 2**b for b in (17, 18, 19)]
        a["first_drop"] = next(i for i, (x, _) in enumerate(seq) if x < n)
        a["first_one"] = next(i for i, (x, _) in enumerate(seq) if x == 1)
        rows.append(a)
    return rows


def check():
    small, large = grid(13, 6, 9), grid(18, 7, 11)
    if small["pair_bound"] != 100076 or large["pair_bound"] != 5958050:
        raise AssertionError("later-exit label count")
    first, middle, last = demo()
    if [a["first_one"] for a in (first, middle, last)] != [350, 678, 620]:
        raise AssertionError("ordinary visits")
    if first["first_drop"] != 42 or first["clocks"] != [34, 26]:
        raise AssertionError("different first drop or meeting")
    if any(a["smaller_contact"] != "no" for a in (middle, last)):
        raise AssertionError("missing negative control")
    if inspect(EXAMPLES[0], 12, 25)["smaller_contact"] != "no":
        raise AssertionError("cost lower bound")
    if inspect(EXAMPLES[0], 12, 26)["smaller_contact"] != "yes":
        raise AssertionError("cost upper bound")
    unknown = inspect(EXAMPLES[2]+2**21, 12, 42)
    if unknown["trit_test"] or unknown["smaller_contact"] != "open":
        raise AssertionError("promoted an unchecked negative")
    # A pointwise positive needs no trits. No cheaper-sender claim follows.
    available = inspect(EXAMPLES[0]+2**21, 12, 42)
    if available["smaller_contact"] != "yes" or available["unique_sender"] != "open":
        raise AssertionError("pointwise and uniform claims conflated")
    for v in range(0, 512):
        if contact(32*v+7)["first_square"] != 9 or contact(16*v+27)["first_square"] != 7:
            raise AssertionError("first pair timing")
    return {"small": small, "large": large, "early_pairs": 1024, "clock_controls": 4}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--demo", action="store_true")
    mode.add_argument("--v", type=int, help="study k=32v+7")
    ap.add_argument("--depth", type=int, help="length d of the second rise, default 12")
    ap.add_argument("--cap", type=int, help="other clock limit J, default 42")
    args = ap.parse_args()
    if args.v is None and (args.cap is not None or args.depth is not None):
        ap.error("--cap and --depth require --v")
    try:
        if args.check:
            result = check()
        elif args.demo:
            result = demo()
        else:
            result = inspect(args.v, 12 if args.depth is None else args.depth,
                             42 if args.cap is None else args.cap)
        print(json.dumps(result, indent=2))
    except ValueError as exc:
        ap.error(str(exc))
