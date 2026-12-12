#!/usr/bin/env python3
"""Test a supplied Collatz original at a family minimum, with no change of input."""
import argparse
import json
from functools import lru_cache

from rise_price import mirror, path, reaches_four, require, sixth_root

OFFSET = 172282403051149
STRIDE = 3**31


def source(j):
    return (OFFSET + STRIDE*j) * 2**17 - 1


@lru_cache(maxsize=128)
def seeds(R, cap):
    """Recover every shortest seed, including ties at the same mirror clock."""
    _, h = mirror(R, cap)
    upper = sixth_root((2*R + 1) * (4 << h)**6 // 3**(6*R))
    require(upper <= cap, f"Open. The full list needs a seed cap of {upper}.")
    return h, tuple(a for a in range(3, upper+1, 2) if reaches_four(a, R, h))


def witness(w, r, p, j, cost, marked=False):
    """Run the positive map and check the exact scope printed to the caller."""
    require(0 < p < w, "The partner is outside the allowed range.")
    require(not marked or p % 12 == 5, "Missing checkpoint mark.")
    left = path(w, 2*r-1)
    right = path(p, j)
    require(left[-1] == right[-1], "Wrong endpoint.")
    require(sum(x % 2 for x in right[:-1]) == cost, "Wrong odd count.")
    fresh = set(left[:-1]).isdisjoint(right)
    return {"partner": p, "odd_moves": cost, "ordinary_steps": j,
            "prime_to_three": p % 3 != 0, "checkpoint": p % 12 == 5,
            "meeting_value": left[-1], "fresh": fresh}


def minimum(w, r, d, marked, cap):
    R = r+d
    require(1 <= r and d >= 0, "Use a positive rise and nonnegative ternary depth.")
    require((2*R+1)*2**(6*r) <= 3**(6*r) or 2**(112+r) <= 3**r,
            "Outside the proved transfer range.")
    scale = 2**r * 3**d
    u, rem = divmod(w+1, scale)
    require(w > 0 and not rem, "The supplied original does not have the requested factors.")
    h, roots = seeds(R, cap)
    D = 4 << h
    fee = 2 if marked else 1
    s = 1
    while fee * 2**s * D >= 3**s * scale:
        s += 1
    c = s-int(marked)
    info = {"family_minimum": R+s, "quotient_trits": s+int(marked),
            "seed_count": len(roots), "attained_here": False}
    for a in roots:
        v, rem = divmod(D*u - a + 1, 3**c)
        if rem or (marked and (2**c * v) % 9 != 5):
            continue
        p = 2**c*v - 1
        if marked:
            p = (4*p - 1)//3
        require("route" not in info, "The recovered partner was not unique.")
        row = witness(w, r, p, 2*s+int(marked)+R+h+1, R+s, marked)
        info.update(seed=a, route=row, attained_here=row["fresh"])
    return info


def prefixes(x, odds, time):
    """Every unit start reaching x within the remaining ordinary clock."""
    if x % 3 == 0 or time < 2*odds - 1:
        return
    if odds == 0:
        for i in range(time + 1):
            yield x << i, i
        return
    # At an even target there may be an unpaired final odd update.
    if x % 6 == 4:
        for p, i in prefixes(x // 3, odds-1, time-1):
            yield p, i+1
    for p, i in prefixes(2*x, odds, time-1):
        yield p, i+1


def extension(w, q, marked):
    """Return a verified witness, choosing the least odd cost in the search."""
    # Each tuple specifies an odd start and its time to the even parent.
    tails = [(q, 112), (2*q+1, 113), (4*q+1, 114), (4*q+3, 114)]
    if not marked:
        tails += [(8*q+5, 115), (8*q+7, 115)]
    for e in range(1, 5) if marked else (5,):
        fuel = 112+2*e+max(e-2, 0)
        for x, t in tails:
            for y, i in prefixes(x, e, fuel-t):
                if marked and y % 9 != 4:
                    continue
                p = (4*y-1)//3 if marked else y
                row = witness(w, 17, p, i+t+1+3*int(marked), 48+e+int(marked), marked)
                require(row["fresh"] and row["prime_to_three"], "Failed extension replay.")
                return row
    return None


def line_results(w, q):
    j, rem = divmod((w+1)//2**17 - OFFSET, STRIDE)
    require(j >= 0 and not rem and w == source(j), "Bad line index.")
    require(q == 20580775643620311039 + 2**66*j, "Bad 48-move partner.")
    info = {"index": j, "unit_by_52": q % 3 != 0, "checkpoint_by_50": j % 27 == 20}
    if j % 243 in (42, 123):
        p = 2464895826194034554095 + 2**72*(j//81)
        second = witness(w, 17, p, 123, 52)
        require(second["fresh"] and second["prime_to_three"], "Bad 52-move replacement.")
        info.update(unit_by_52=True, replacement=second)
    if not info["unit_by_52"]:
        second = extension(w, q, False)
        if second:
            info["replacement"] = second
    info["unit_by_53"] = q % 3 != 0 or "replacement" in info
    checkpoint = extension(w, q, True)
    info["checkpoint_by_53"] = checkpoint is not None
    if checkpoint and not info["checkpoint_by_50"]:
        info["checkpoint_replacement"] = checkpoint
    if j % 3 == 0:
        require(info["checkpoint_by_53"] == (j % 729 == 42), "Unexpected checkpoint lift.")
    return info


def read(w, r=17, d=0, cap=100000):
    plain = minimum(w, r, d, False, cap)
    mark = minimum(w, r, d, True, cap)
    gap = mark["family_minimum"]-plain["family_minimum"]
    require(gap in (1, 2), "Bad price difference.")
    out = {"original": w, "original_step": 2*r-1, "extra_threes": d,
           "scope": "This first meeting and these budgets only. Omitted costs are untested.",
           "unrestricted": plain, "marked": mark}
    if plain["attained_here"]:
        q = plain["route"]["partner"]
        ok = q % 9 == 4 if gap == 1 else q % 27 == 20
        require(mark["attained_here"] == ok, "Checkpoint test disagrees with the seed lookup.")
        if ok:
            p = mark["route"]["partner"]
            require(path(p, 2*gap+1)[-1] == q, "The two paths do not nest.")
        if r == 17 and d == 0:
            out["line"] = line_results(w, q)
    else:
        require(not mark["attained_here"], "A marked hit requires the ordinary hit.")
    return out


def check():
    require(seeds(17, 500) == (33, (273,)), "Wrong first seed list.")
    require(seeds(18, 1500) == (36, (727, 729, 759)), "Wrong second seed list.")
    units = marked = units53 = marked53 = 0
    for j in range(729):
        result = read(source(j))
        row = result["line"]
        require(row["index"] == j, "Changed the index.")
        require(row["checkpoint_by_50"] == result["marked"]["attained_here"], "Marked code.")
        units += row["unit_by_52"]
        marked += row["checkpoint_by_50"]
        units53 += row["unit_by_53"]
        marked53 += row["checkpoint_by_53"]
        require(not row["checkpoint_by_53"] or row["unit_by_53"], "Broken inclusion.")
    require((units, marked, units53, marked53) == (492, 27, 500, 69), "Wrong residue counts.")
    for u, success in [(10550547698367426, False), (9293218387369364, False),
                       (7110460422065003, True), (77259274497033702, True),
                       (25970400087035933, True)]:
        result = read(2**17*3*u-1, 17, 1)
        require(result["unrestricted"]["attained_here"], "Missing 52-move hit.")
        require(result["marked"]["attained_here"] == success, "Wrong 53-move lookup.")
    for w in (source(42)+2**17, 2**17-1):
        info = read(w)
        require(not info["unrestricted"]["attained_here"], "Spurious hit.")
        require(info["original"] == w, "Original was changed.")
    for args in ((100, 17, 0, 1000), (source(42), 17, 0, 273)):
        try:
            read(*args)
        except ValueError:
            continue
        raise ValueError("Bad input or incomplete enumeration gave a decision.")
    return {"indices": 729, "unit_by_52": units, "marked_by_50": marked,
            "unit_by_53": units53, "checkpoint_by_53": marked53, "retained_controls": 5}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--index", type=int, help="index on the 48-move line")
    mode.add_argument("--start", type=int, help="an actual positive original")
    mode.add_argument("--check", action="store_true")
    parser.add_argument("--rise", type=int, default=17)
    parser.add_argument("--threes", type=int, default=0)
    parser.add_argument("--cap", type=int, default=100000, help="limit on mirror seed search")
    args = parser.parse_args()
    if args.check:
        print(json.dumps(check()))
        return
    if args.start is None and (args.rise != 17 or args.threes):
        parser.error("Supply --start when changing the rise or the ternary requirement.")
    if args.index is not None and args.index < 0:
        parser.error("The line index must be nonnegative.")
    try:
        if args.start is not None:
            value = read(args.start, args.rise, args.threes, args.cap)
        elif args.index is not None:
            value = read(source(args.index), cap=args.cap)
        else:
            value = [read(source(j), cap=args.cap) for j in (42, 285)]
        print(json.dumps(value, indent=2))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
