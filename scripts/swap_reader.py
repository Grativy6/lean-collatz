"""Read the two original Collatz return families in either direction.

Example: python3 -B scripts/swap_reader.py 7260864 --turns 1
Use --clock instead to ask which sender could have used that many
ordinary steps. The static screen is optional and its output is separate.
"""
import argparse
import json

from exit_reader import active, constructed, inspect, ordinary, origin, require, split


def forward(q):
    """Check a *single* original return. None covers a hit or a different family."""
    if q % 16 == 4:
        duration, v = 8, 27*(q//16)+8
    elif q % 32 == 19:
        duration, v = 10, 81*(q//32)+50
    else:
        return None
    s, u = split(v+1, 2)
    v = 3**s*u-1
    if v % 4 == 2:
        return None
    require(v % 12 == 8, ("bad swap", q))
    return v//12, duration+2*s


def parents(w):
    """Complete inverse of the two Roll.Return constructors at w."""
    result = origin(w)
    if result is None:
        return []
    n, r = result
    incoming = []
    if n % 24 == 7 and r > 0:
        incoming.append((16*(n//24)+4, 6+2*r))
    if n % 108 == 67:
        incoming.append((32*(n//108)+19, 10+2*r))
    return incoming


def senders(w, turns=None, clock=None):
    if (turns is None) == (clock is None):
        raise ValueError("Specify one of swap count and ordinary elapsed time.")
    limit = turns if turns is not None else clock//8
    rows = [(w, 0)]
    count = 0
    while rows:
        require(len(rows) <= 2, ("too many histories", rows))
        if turns == count:
            return count, rows
        if clock is not None:
            hits = [r for r in rows if r[1] == clock]
            if hits:
                require(len(hits) == 1, "ambiguous elapsed time")
                return count, hits
            if all(t > clock for q, t in rows):
                break
        if count == limit:
            break
        rows = sorted((q, d+t) for z, t in rows for q, d in parents(z))
        count += 1
    return turns, []


def report(w, turns=None, clock=None):
    k, found = senders(w, turns=turns, clock=clock)
    candidates = []
    for q, d in found:
        z, elapsed, history = q, 0, []
        for _ in range(k):
            turn = forward(z)
            require(turn is not None, ("broken forward link", z))
            target, delta = turn
            history.append({"sender": z, "steps": delta, "destination": target})
            z, elapsed = target, elapsed+delta
        require((z, elapsed) == (w, d), ("failed replay", q))
        candidates.append({"sender": q, "steps": d, "passes_static_screen": active(q),
                           "history": history})
    return {"domain": "CollatzMarks.Roll.Return", "destination": w, "swaps": k,
            "requested_clock": clock, "candidates": candidates,
            "after_static_screen": [r["sender"] for r in candidates if r["passes_static_screen"]]}


def board():
    rows = []
    for item in report(7260864, turns=1)["candidates"]:
        q = item["sender"]
        rows.append({"id": str(q), "reading": "destination 7260864, one swap",
                     "answers": {"source": str(q), "clock": str(item["steps"]),
                                 "parity": "odd" if q % 2 else "even",
                                 "passes": "yes" if active(q) else "no"}})
    return {"questions": ["source", "clock", "parity", "passes"], "states": rows}


def offset(q, budget=10):
    """Earliest affine offset in a sufficient binary test. See Offsets.lean."""
    x, y = 27*q+20, 3*q+2
    a, b = 1, 0
    for t in range(budget+1):
        if b == a+2 and x % 3 == 2 and y == 3*x+2:
            return t
        a += x % 2
        b += y % 2
        x = (3*x+1 if x % 2 else x)//2
        y = (3*y+1 if y % 2 else y)//2
    return None


def inverse_word(n, count, fuel):
    """Give a witness for the ternary test, or None for this odd budget."""
    if count == 0:
        return (n, []) if n % 3 else None
    for a in range(1, fuel-count+2):
        value = n << a
        if value % 3 == 1:
            result = inverse_word(value//3, count-1, fuel-a)
            if result is not None:
                return result[0], result[1]+[a]
    return None


def front(q, depth):
    """Mirror CollatzMarks.Front.retained at the specified depth."""
    row = inspect(q, depth)
    if not row["passed"]:
        return dict(row, retained=False, reason="earlier Exit.Pass rejected")
    n = row["source"]
    for odd in range(1, 9):
        witness = inverse_word(n, odd, (3**odd).bit_length()-1)
        if witness:
            x, cuts = witness
            require(x < n and x % 3 and ordinary(x, odd+sum(cuts)) == n, ("direct", q))
            return dict(row, retained=False, reason="smaller direct unit", witness=x, cuts=cuts)
    r = row["initial_odds"]-2
    turn = row["trade"]
    if turn is not None:
        if q % 16 == 4 and r <= 9:
            x, steps = 6*(q//16)+1, 2*turn["extra_odds"]+5
        elif q % 32 == 19 and r <= 7:
            x, steps = 27*(q//32)+16, 2*turn["extra_odds"]+3
        elif q % 128 == 83 and r <= 9:
            x, steps = 36*(q//128)+23, 4
        else:
            x = None
        if x is not None:
            require(x < n and x % 3 and ordinary(x, steps) == turn["value"], ("rewind", q))
            return dict(row, retained=False, reason="smaller entry companion",
                        witness=x, witness_steps=steps)
        if turn["cost"] == 13:
            parent = turn["parent"]
            x = parent
            for j in range(1, 65):
                x = (3*x+1 if x % 2 else x)//2
                if x < parent:
                    require(x < n and x % 3, ("first dip", q, j))
                    return dict(row, retained=False, reason="parent dropped by shortcut 64",
                                shortcut=j, witness=x)
    if split(55*q+36, 2)[0] % 6 == 5:
        return dict(row, retained=False, reason="scheduled pair meeting")
    return dict(row, retained=True, reason="open under this finite test")


def near_case(t):
    # Ordinary times 33 and 2 give the same state, then compare shortcuts.
    z = 9435722952525819861037511 + (1 << 65)*3**18*t
    n = 167556988783344579698339839 + (1 << 85)*3**8*t
    p = 18*z+1
    require(ordinary(n, 33) == ordinary(p, 2), ("missed parent", t))
    require(n <= p and 72*p <= 73*n, ("ratio", t))
    a = p
    for i in range(65):
        require(a >= p, ("unexpected dip", t, i))
        a = (3*a+1 if a % 2 else a)//2
    require(n < a < p and a % 2 == 0 and a//2 < n, ("crossing", t))
    return {"start": n, "parent": p, "after_65": a, "after_66": a//2}


def controls():
    sizes = [0, 0, 0]
    for w in range(8192):
        candidates = parents(w)
        sizes[len(candidates)] += 1
        for q, d in candidates:
            require(forward(q) == (w, d), ("inverse", q, w))
        require(sum(active(q) for q, _ in candidates) <= 1, ("screen", w))
    for q in range(32768):
        step = forward(q)
        if step is not None:
            w, d = step
            require((q, d) in parents(w), ("lost sender", q))
            require(ordinary(18*q+13, d) == 3*w+2 and ordinary(3*q+2, d) == 18*w+13, q)
    print("Destination counts for zero, one, two immediate senders", sizes)
    for k in range(17):
        m = 1 << (6*k+6)
        j = (((m//2)-55*24-36)*pow(55*243, -1, m)) % m
        w = 243*j+24
        for _ in range(k):
            require(w % 64 == 4, ("schedule", k))
            w = 9*(w//64)
        count, rows = senders(w, turns=k+1)
        require(count == k+1 and sorted(rows) == [(512*j+51, 14+8*k),
                                                (1152*j+116, 10+8*k)], ("sender pair", k))
        for q, t in rows:
            require(senders(w, clock=t) == (k+1, [(q, t)]), ("clock", w, t))
    print("Recovered both possible senders at lengths 1 through 17. Time selected one.")
    for entry in (3, 4):
        for r in range(21):
            for s in range(31):
                q = constructed(entry, r, s)
                row = inspect(q, 0)
                t = row["trade"]
                a = q//(16 if entry == 3 else 32)
                x = 6*a+1 if entry == 3 else 27*a+16
                j = 2*s+(5 if entry == 3 else 3)
                require(ordinary(x, j) == t["value"], ("rewind", q))
                require((x < row["source"]) == (r <= (9 if entry == 3 else 7)), ("size", q))
    print("1,302 generated swap checks. Both entries with 0–20 initial extras and 0–30 later odds.")
    for d in range(1, 66):
        for u in range(d+1):
            if 3**u < 2**d and 73*3073**u >= 72*(2**d*1024**u):
                require((d, u) == (65, 41), ("gap", d, u))
    for t in [0, 1, 2, 17, 65537, 2**256]:
        near_case(t)
    for q, d, choice in [(27797316, 10, False), (21743700, 6, False),
                         (15298611, 10, True), (112442964, 6, False)]:
        require(front(q, d)["retained"] == choice, ("front", q, d))
    require(front(21743700, 6)["witness"] == 8153887, "displaced price-14 witness")
    require(front(27797316, 10)["shortcut"] == 5, "cost-13 dip")
    for t in (0, 1, 2, 17, 65537, 2**256):
        q = 64*(9435722952525819861037511 + (1 << 65)*3**18*t)+4
        require(front(q, 84)["retained"] and not front(q, 85)["retained"], ("guard", t))
    print("Cost 13, actual first crossing at shortcut 66", near_case(0))
    counts = [sum(offset(q, i) is None for q in range(1 << i)) for i in range(11)]
    require(counts[-1] == 845, counts)
    print("No detected affine offset at depths 0 through 10", counts)
    for q in range(512*256):
        require(offset(q) == offset(q % 1024), ("period", q))
        if q % 512 == 192:
            require(ordinary(18*q+13, 12) == ordinary(3*q+2, 12) == 486*(q//512)+184, q)
    for q, t in [(15298611, 26), (34421876, 22), (7260864, 12)]:
        require(ordinary(18*q+13, t-1) != ordinary(3*q+2, t-1), ("premature", q))
        require(ordinary(18*q+13, t) == ordinary(3*q+2, t) == 6892150, ("meeting", q))
    require(ordinary(6367231, 271) == 1, "original path")
    print("Independent ordinary check, shared point 6892150 and original reaches 1 by step 271.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", nargs="?", type=int, default=7260864)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--turns", type=int)
    mode.add_argument("--clock", type=int)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--board", action="store_true")
    mode.add_argument("--check-q", type=int, metavar="Q", help="inspect the forward test on Q")
    parser.add_argument("--depth", type=int, default=10, help="shortcut depth for --check-q")
    arg = parser.parse_args()
    if min(arg.destination, arg.turns or 0, arg.clock or 0, arg.check_q or 0, arg.depth) < 0:
        parser.error("Use nonnegative integers.")
    if arg.check_q is not None:
        print(json.dumps(front(arg.check_q, arg.depth), indent=2))
    elif arg.check:
        controls()
    elif arg.board:
        print(json.dumps(board(), indent=2))
    else:
        turns = 1 if arg.turns is None and arg.clock is None else arg.turns
        print(json.dumps(report(arg.destination, turns=turns, clock=arg.clock), indent=2))


if __name__ == "__main__":
    main()
