#!/usr/bin/env python3
"""Compare ordinary contacts on a fixed member of the 48-move line."""
import argparse
import json

from fixed_rise import prefixes, read, require, source
from rise_price import path


def auxiliary(j):
    """Recover an alternative using the three proved suffix entry points."""
    a = 41161551287240622073 + 2**67*j
    for e in range(2, 6):
        for shift, x in enumerate((a, 2*a+1, 4*a+1)):
            room = 2*e + max(0, e-3) - shift
            for p, t in prefixes(x, e, room):
                require(0 < p < source(j) and p%3 != 0, "Invalid auxiliary partner.")
                require(path(p, t+115+shift)[-1] == path(2*source(j)+1, 35)[-1],
                        "The lifted paths disagree.")
                return p, t+115+shift
    return None


def old(row):
    p = row["unrestricted"]["route"]
    if not p["prime_to_three"]:
        p = row["line"].get("replacement")
    if p:
        return p["partner"], p["ordinary_steps"]
    return None


def rise(j):
    w = source(j)
    r = ((w+1) & -(w+1)).bit_length()-1
    u = (w+1) >> r
    return w, r, u, pow(3, r, 4)*u % 4


def audit(w, p, i, t):
    left, right = path(w, i), path(p, t)
    require(0 < p < w and p%3 != 0, "The partner must beat the supplied original.")
    require(left[-1] == right[-1], "Different endpoints.")
    require(set(left[:-1]).isdisjoint(right), "An earlier contact was skipped.")
    a = sum(x%2 for x in left[:-1])
    b = sum(x%2 for x in right[:-1])
    require(b <= a+36, "Relative budget exceeded.")
    return {"partner": p, "original_steps": i, "partner_steps": t, "value": left[-1],
            "original_odd_moves": a, "partner_odd_moves": b, "surplus": b-a}


def compare(j):
    require(j >= 0, "Use a nonnegative line index.")
    w, r, u, turn = rise(j)
    prior = old(read(w))
    alt = auxiliary(j)
    end = 2*r
    hit = None
    if prior:
        hit = audit(w, prior[0], 33, prior[1])
        reason = "Step 33 already suffices"
    elif turn == 1:
        hit = audit(w, (3*w-1)//4, end+1, end-2)
        reason = "Two even inputs after the rise"
    elif alt:
        hit = audit(w, alt[0], end+2, alt[1]+2+2*(r-17))
        reason = "Lifted comparison, partner still smaller than the original"
    else:
        reason = "No smaller unit in the tested window. Later times and larger budgets remain open."
    return {"index": j, "index_mod_729": j % 729, "original": w,
            "initial_rise": r, "odd_part_of_original_plus_one": u, "exit_mod_4": turn-1,
            "relative_allowances": [36, 37], "last_step_checked": end+3,
            "first_unit_contact": hit, "reading": reason}


def same_address(j, e, turn):
    """Construct an example with specified residue, exact rise 17+e and exit 0 or 2."""
    require(0 <= j < 729 and e >= 0 and turn in (0, 2), "Invalid address.")
    r = 17+e
    # 3 is its own inverse modulo four.
    u = (turn+1)*pow(3, r, 4) % 4
    modulus = 2**(e+2)
    c = (source(j)+1) >> 17
    k = ((2**e*u-c)*pow(3**37, -1, modulus)) % modulus
    i = j + 729*k
    require(i%729 == j and rise(i)[1] == r and rise(i)[3] == turn+1, "Wrong lift.")
    return i


def check():
    totals = [0, 0, 0]
    for j in range(2916):
        out = compare(j)
        hit = out["first_unit_contact"]
        for i, stop in enumerate((33, 35, 36)):
            totals[i] += int(bool(hit and hit["original_steps"] <= stop))
    require(totals == [2000, 2229, 2241], "Fixed-clock counts changed.")
    rows = 0
    for e in (0, 1, 4, 33):
        passed = 0
        for j in range(729):
            for mod in (0, 2):
                idx = same_address(j, e, mod)
                passed += int(compare(idx)["first_unit_contact"] is not None)
                rows += 1
        require(passed == 1241, "Variable-window grid changed.")
    for e in (131, 352, 1000):
        for j in (0, 9, 42, 396):
            for mod in (0, 2):
                out = compare(same_address(j, e, mod))
                require(out["initial_rise"] == 17+e, "Long-run boundary changed.")
                rows += 1
    return {"fixed_grid": 2916, "through_33_35_36": totals, "exact_run_examples": rows,
            "longest_rise": 1017}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--index", type=int, help="Use this j unchanged.")
    group.add_argument("--start", type=int, help="Use this member of the line unchanged.")
    group.add_argument("--examples", type=int, metavar="RESIDUE",
                       help="Construct both turns for this residue modulo 729.")
    group.add_argument("--check", action="store_true")
    ap.add_argument("--rise", type=int, help="Exact rise for generated examples only.")
    args = ap.parse_args()
    try:
        if args.rise is not None and args.examples is None:
            ap.error("--rise requires --examples.")
        if args.check:
            data = check()
        elif args.start is not None:
            j, rem = divmod(args.start-source(0), source(1)-source(0))
            require(j >= 0 and rem == 0, "The supplied number is outside this line.")
            data = compare(j)
        elif args.examples is not None:
            r = args.rise if args.rise is not None else 17
            data = {"scope": "Two constructed originals", "examples": [
                compare(same_address(args.examples, r-17, mod)) for mod in (0, 2)]}
        elif args.index is not None:
            data = compare(args.index)
        else:
            data = [compare(j) for j in (0, 6, 396)]
        print(json.dumps(data, indent=2))
    except ValueError as err:
        ap.error(str(err))


if __name__ == "__main__":
    main()
