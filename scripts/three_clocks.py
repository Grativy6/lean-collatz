"""Reproduce the companion thresholds, odd-run calculation and binary counts.

The default is a small human-readable example. --check adds independent
finite controls. --board emits input for the optional CLEAN PEACHES reader.
"""
import argparse
from collections import Counter
import json

START = 236201
LIMIT = 42
FIRST = {"positive": 0, "checkpoint": 42, "unit": 3}


def ordinary(x):
    return 3*x+1 if x % 2 else x//2


def shortcut(x):
    return (3*x+1)//2 if x % 2 else x//2


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def route(n):
    """Advance both paths to the end of the first run of odd inputs."""
    if n <= 0 or n % 4 != 3:
        raise ValueError("Choose a positive number that is 3 modulo 4.")
    p = (3*n-1)//4
    x, y, run = n, p, 0
    while x % 2:
        x = shortcut(x)
        if run >= 2:
            y = shortcut(y)
        run += 1
    require(p < n and p % 3 == 2 and x == 3*y+2 and run >= 2, (n, p, x, y))
    if x % 4 == 0:
        # The final odd update on the companion reaches an even state first.
        require(y % 4 == 2 and shortcut(x) == ordinary(shortcut(y)), (n, p))
        return run, p, shortcut(x), shortcut(x)//2
    q = y//12
    require((shortcut(x), shortcut(shortcut(y))) == (18*q+13, 3*q+2), (n, p, q))
    return run, p, None, q


def census():
    """Full trajectories to 1, independent of the Lean induction on lower units."""
    x, when = START, {}
    for i in range(LIMIT+1):
        require(x > 4 and x not in when, "The target prefix changed")
        when[x] = i
        x = ordinary(x)
    best, longest = {}, 0
    for p in range(1, START):
        x, j = p, 0
        while x != 1:
            if x in when:
                options = ["positive"]
                if p % 3:
                    options.append("unit")
                if p % 12 == 5:
                    options.append("checkpoint")
                for rule in options:
                    witness = (when[x], j, p, x)
                    best[rule] = min(best.get(rule, witness), witness)
                # All future matches inside this prefix have a later index.
                break
            x = ordinary(x)
            j += 1
            require(j <= 1024, ("census fuel exhausted", p))
        longest = max(longest, j)
    require({k: w[0] for k, w in best.items()} == FIRST, best)
    print("All", START-1, "smaller starts through a match or 1. Longest scan", longest)
    for name in ("positive", "unit", "checkpoint"):
        i, j, p, x = best[name]
        print(f"  {name:10} T^{i}({START}) = T^{j}({p}) = {x}")


def direct(depth):
    # Enumerate actual residues at small depths, with no trajectory formulas.
    total = 0
    for a in range(1 << depth):
        x, odd, first_even = a, 0, None
        for i in range(depth):
            if x % 2:
                odd += 1
            elif first_even is None:
                first_even = i
            elif first_even == i-1:
                break
            if 10439860591*odd <= 6586818670*(i+1):
                break
            x = shortcut(x)
        else:
            total += 1
    return total


def counts():
    # Forward states: all odd so far, first even just seen, or safely past it.
    # Lean instead removes one exceptional child per level in a backward sum.
    paths = Counter({(0, "odd"): 1})
    totals = {}
    for d in range(1, 69):
        new = Counter()
        for (score, phase), copies in paths.items():
            for bit in (0, 1):
                if 10439860591*(score+bit) <= 6586818670*d:
                    continue
                if phase == "first" and not bit:
                    continue
                state = ("odd" if bit else "first") if phase == "odd" else "safe"
                new[score+bit, state] += copies
        paths = new
        totals[d] = sum(paths.values())
        if d <= 15:
            require(totals[d] == direct(d), ("direct residue check", d))
    bill = 2*(totals[66]+totals[63]+totals[62])+totals[64]
    require(totals[68] == 303288025875529563 and bill == 222903255476944609, bill)
    print("Direct binary residues agree at depths 1 through 15.")
    print("Surviving prefixes", {d: totals[d] for d in (62, 63, 64, 66, 68)})
    print("Conditional cycle test, unconditional size bound", bill)


def board():
    questions = ["by-0", "by-3", "by-42", "first"]
    states = []
    for rule, time in FIRST.items():
        answers = {f"by-{d}": ("yes" if time <= d else "no") for d in (0, 3, 42)}
        states.append({"id": rule, "reading": str(START), "answers": dict(answers, first=str(time))})
    return {"questions": questions, "states": states}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--board", action="store_true")
    group.add_argument("--check", action="store_true")
    group.add_argument("--start", type=int)
    opts = parser.parse_args()
    if opts.board:
        print(json.dumps(board(), indent=2))
        return
    if opts.check:
        census()
        counts()
        kinds = Counter(route(n)[2] is not None for n in range(3, 1 << 17, 4))
        print("32,768 odd runs. Two even inputs", kinds[True], "and one", kinds[False])
        return
    for n in ([opts.start] if opts.start is not None else [79, 31, 177151]):
        run, p, meet, last = route(n)
        print(f"Start {n}, smaller partner {p}, {run} odd shortcut inputs.")
        if meet is not None:
            print(f"  Two evens. They meet at {meet} and both halve to {last}.")
        else:
            print(f"  One even. With q = {last} the pair becomes {18*last+13} and {3*last+2}.")
            print("  This rule alone leaves their later meeting open.")


if __name__ == "__main__":
    main()
