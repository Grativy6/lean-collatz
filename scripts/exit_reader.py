"""Read the individual Collatz pair left after one even input.

Default: the three recoveries on one old receipt. --q examines a
particular parameter. --board prints a CLEAN PEACHES input. --check
runs independent finite controls. No packages or network are needed.
"""
import argparse
import json
from collections import Counter

SAMPLES = (7641924, 47952708, 27797316)
FLOOR = 4478976


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def ordinary(n, t):
    for _ in range(t):
        n = 3*n+1 if n & 1 else n//2
    return n


def split(x, p):
    power = 0
    while x % p == 0:
        power += 1
        x //= p
    return power, x


def origin(q):
    """Recover n and r under the two necessary residue phases only."""
    if q < 0:
        raise ValueError("The exit parameter must be nonnegative.")
    e, v = split(4*q+3, 3)
    f = v << e
    if f % 3 == 2:
        return 4*f-1, e
    return (6*f-1, e-1) if e else None


def active(q):
    keep = (q % 9 == 6 or (q % 9 == 0 and (q % 27 != 9 or q % 81 == 63))
            or (q % 6 == 5 and q % 27 not in (17, 26)) or q % 18 == 3)
    if q % 81 == 60:
        return keep and q % 64 != 36 and q % 128 != 19
    return keep and q % 16 != 4 and q % 32 != 19


def guard(n, depth):
    # Unrestricted policy 8. The conditional policy 9 is separate.
    state, k, three = "free", 0, 1
    for t in range(depth):
        bit = n & 1
        if 6956*(t+1) >= 11025*(k+bit):
            return "out"
        if bit:
            blocks = k//32768+1
            lhs = 6*101**blocks*three
            base = 100**blocks << t
            if state == "carry" or lhs <= 8*base:
                state = "carry"
            elif lhs <= 16*base or (state == "check" and lhs <= 24*base):
                state = "check"
            else:
                state = "free"
            three *= 3
            k += 1
            n = (3*n+1)//2
        else:
            if state == "odd":
                return "out"
            state = "free" if state == "free" else "odd"
            n //= 2
    return state


def trade(q, n, r):
    if q % 16 == 4:
        h, z, minimum = 3, 27*(q//16)+8, 7
    elif q % 32 == 19:
        h, z, minimum = 4, 81*(q//32)+50, 5
    else:
        return None
    s, u = split(z+1, 2)
    last = 3**s*u-1
    k = r+s+h
    d = 2*(h+s)+2
    left = ordinary(18*q+13, d)
    right = ordinary(3*q+2, d)
    rec = dict(entry=h, extra_odds=s, cost=k, pair_step=d)
    if last % 4 == 2:
        require(left == right, ("direct hit", q))
        return dict(rec, result="hit", hold=False, value=left)
    w = last//12
    require(last == 12*w+8 and (left, right) == (3*w+2, 18*w+13), ("swap", q))
    parent = 2*w+1
    at = 2*r+5+d
    require(ordinary(n, at) == left == ordinary(parent, 2) and parent % 3, ("parent", q))
    if n > FLOOR:
        require((left < n) == (k <= 11) and (parent < n) == (k <= 12), ("cost", q))
    comparison = "point" if left < n else "parent" if parent < n else "neither"
    return dict(rec, result="swap", w=w, at=at, value=left, parent=parent,
                comparison=comparison, hold=r >= minimum and k > 12)


def inspect(q, depth):
    read = origin(q)
    if read is None:
        return dict(q=q, source=None, passed=False)
    n, r = read
    p = (3*n-1)//4
    require(n % 12 == 7 or n % 36 == 23, ("phase", q))
    require(ordinary(n, 2*r+5) == 18*q+13 and ordinary(p, 2*r+2) == 3*q+2, ("origin", q))
    detail = trade(q, n, r)
    state = guard(n, depth)
    passed = (active(q) and n > FLOOR and (detail is None or detail["hold"])
              and n % 27 in (1, 4, 5, 7, 10, 14, 16, 19, 23, 25) and state != "out")
    return dict(q=q, source=n, initial_odds=r+2, partner=p, left=18*q+13,
                right=3*q+2, trade=detail, active=active(q), depth=depth, guard=state,
                passed=passed)


def board():
    def yes(b):
        return "yes" if b else "no"

    states = []
    for q in SAMPLES:
        sample = inspect(q, 0)
        turn, n = sample["trade"], sample["source"]
        states.append({"id": str(q), "reading": str(q % 41472), "answers": {
            "smaller": yes(turn["value"] < n), "parent": yes(turn["parent"] < n),
            "comparison": turn["comparison"], "cost": str(turn["cost"])}})
    return {"questions": list(states[0]["answers"]), "states": states}


def bit_board():
    """The two convergent inputs proved in CollatzMarks.Lost.tenth."""
    states = []
    for q, t in ((21743700, 221), (112442964, 394)):
        row = inspect(q, 6)
        n, turn = row["source"], row["trade"]
        r, s = row["initial_odds"], turn["extra_odds"]
        require(ordinary(n, t) == 1, ("convergence", n))
        description = f"q%41472={q%41472}, n%41472={n%41472}, initial={r}, offset={s}, depth=6"
        states.append({"id": str(q), "reading": description, "answers": {
            "reaches-one": "yes", "passes": "yes" if row["passed"] else "no",
            "turn": turn["result"], "next-bit": str((q >> (s+5)) & 1)}})
    require(states[0]["reading"] == states[1]["reading"], "lost shared reading")
    require([(x["answers"]["next-bit"], x["answers"]["turn"], x["answers"]["passes"])
             for x in states] == [("0", "swap", "yes"), ("1", "hit", "no")], "unexpected decision")
    return {"questions": list(states[0]["answers"]), "states": states}


def show_pair():
    data = bit_board()
    print(data["states"][0]["reading"])
    for state in data["states"]:
        q = int(state["id"])
        row = inspect(q, 6)
        t = 221 if q == 21743700 else 394
        print(f"  q = {q:,} starts at {row['source']:,}, reaches 1 after {t} steps.")
        print(f"  Ten low bits {q%1024:010b}, pair step 16 gives {state['answers']['turn']}.")
    print("The tenth bit tells these two decisions apart. Both starts reach 1.")


def constructed(entry, r, s):
    """Set the two odd runs independently by the Chinese remainder theorem."""
    stride, base, slope, offset = ((16, 4, 27, 9) if entry == 3 else (32, 19, 81, 51))
    # Ensure the exit trades sides rather than meeting immediately.
    m = 1 << (s+2)
    v = (1 << s) * (1 if s % 2 == 0 else 3)
    a = (v-offset)*pow(slope, -1, m) % m
    q0, step = stride*a+base, stride*m
    # Force exactly r threes in 4q+3 and 2^r*u = 2 modulo 3.
    rem, modulus = 3**r*(2 if r % 2 == 0 else 1), 3**(r+1)
    j = (rem-4*q0-3)*pow(4*step, -1, modulus) % modulus
    return q0+step*(j+modulus*FLOOR)


def check():
    require(sum(active(q) for q in range(10368)) == 3665, "coarse count")
    counts = Counter()
    for q in range(41472):
        require(active(q) == active(q % 10368), ("period", q))
        # Independently try every possible number r of extra odd inputs.
        possible, r, a = [], 0, 4*q+3
        while True:
            n = (a << (r+2))-1
            if n % 12 == 7 or n % 36 == 23:
                possible.append((n, r))
            if a % 3:
                break
            r, a = r+1, a//3
        read = origin(q)
        require(possible == ([] if read is None else [read]), ("decode", q))
        require((read is None) == (q % 3 == 1), ("excluded", q))
        counts["active"] += active(q)
        counts["decoded"] += len(possible)
        inspect(q, 0)
    print("First 41,472 parameters", dict(counts))
    require(counts == {"active": 14660, "decoded": 27648}, counts)

    # Independent ordinary-clock arithmetic above the built-in floor.
    # Poll both swap entries, including long runs of each kind.
    swaps, outcomes, costs = 0, Counter(), set()
    for entry in (3, 4):
        for r in range(33):
            for s in range(33):
                q = constructed(entry, r, s)
                row = inspect(q, 32)
                require(row["source"] > FLOOR and row["initial_odds"] == r+2, ("run", q))
                tr = row["trade"]
                require(tr["entry"] == entry and tr["extra_odds"] == s and tr["result"] == "swap", q)
                swaps += 1
                costs.add(tr["cost"])
                outcomes[tr["comparison"]] += 1
    for q in (*SAMPLES, *(64*z+4 for z in range(600000, 604000)),
              *(128*z+83 for z in range(300000, 304000))):
        row = inspect(q, 32)
        if row["source"] is None or row["source"] <= FLOOR:
            continue
        result = row["trade"]
        if result and result["result"] == "swap":
            swaps += 1
            costs.add(result["cost"])
            outcomes[result["comparison"]] += 1
    require(set(outcomes) == {"point", "parent", "neither"} and {11, 12, 13} <= costs, outcomes)
    print("Swaps above the floor", swaps, dict(sorted(outcomes.items())))
    print("All three decisions at the same old reading", [s["answers"] for s in board()["states"]])
    for d in (0, 1, 20, 144, 200, 511):
        r = 144*(d//144+1)+1
        for k in (0, 1, 42, 12345):
            q = 3**r*(385+1728*k)//4
            require(q % 1296 == 384 and inspect(q, d)["passed"], ("ray", d, k))
    print("Passed 24 finite ray tests. No universal convergence conclusion.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--q", type=int)
    group.add_argument("--board", action="store_true", help="three price comparisons")
    group.add_argument("--pair", action="store_true", help="the two convergent examples")
    group.add_argument("--bit-board", action="store_true", help="the two examples in reader format")
    group.add_argument("--check", action="store_true")
    parser.add_argument("--depth", type=int, default=20)
    opts = parser.parse_args()
    if opts.depth < 0 or (opts.q is not None and opts.q < 0):
        parser.error("q and depth must be nonnegative integers")
    if opts.board:
        print(json.dumps(board(), indent=2))
    elif opts.bit_board:
        print(json.dumps(bit_board(), indent=2))
    elif opts.pair:
        show_pair()
    elif opts.check:
        check()
        show_pair()
    elif opts.q is not None:
        print(json.dumps(inspect(opts.q, opts.depth), indent=2))
    else:
        for q in SAMPLES:
            row = inspect(q, opts.depth)
            n, t = row["source"], row["trade"]
            print(f"q = {q:,}, reading {q % 41472:,}, start {n:,}, cost {t['cost']}")
            print(f"  After {t['at']} steps {t['value']:,}. Two-step parent {t['parent']:,}.")
            print(f"  Smaller choice among these two — {t['comparison']}.")
        print("A result of neither leaves other meetings open.")


if __name__ == "__main__":
    main()
