"""Short ordinary returns. Standalone Python 3.8+. No files, network or packages.

python short_return.py
python short_return.py --start 197164135 --window 51
python short_return.py --pair 17 --json
python short_return.py --check
"""
import argparse
import json


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def step(x):
    return 3*x+1 if x % 2 else x//2


def walk(x, steps):
    yield x
    for _ in range(steps):
        x = step(x)
        yield x


def checkpoint(n, y):
    """All smaller 5 mod 12 sources of odd y >= n with at most three odd steps."""
    if y < n or y % 2 == 0:
        raise ValueError("This comparison needs an odd reading at or above the start.")
    if y % 27 == 20 and 8*y < 9*n+7:
        p, marks = (8*y-7)//9, [2, 1]
    elif y % 81 == 71 and 16*y < 27*n+29:
        p, marks = (16*y-29)//27, [2, 1, 1]
    else:
        return None
    path = list(walk(p, len(marks)+sum(marks)))
    require(0 < p < n and p % 12 == 5 and path[-1] == y, "Invalid marked sender")
    odd = [i for i, x in enumerate(path) if x % 2]
    require([b-a-1 for a, b in zip(odd, odd[1:])] == marks, "Wrong marks")
    return dict(start=p, steps=len(path)-1, marks=marks, path=path)


def immediate(y):
    """Odd parent of 2y, if any. Its other parent 4y is too large when n <= y."""
    if y % 3 != 2:
        return None
    p = (2*y-1)//3
    require(step(p) == 2*y, "Invalid immediate sender")
    return p


def scan(n, window):
    if n <= 0 or window < 0:
        raise ValueError("Use a positive start and a nonnegative window.")
    for i, y in enumerate(walk(n, window)):
        if y % 2 == 0:
            continue
        if y < n:
            return dict(start=n, step=i, odd_value=y, status="odd dip")
        p = immediate(y)
        unit = p is not None and p < n and p % 3 != 0
        found = checkpoint(n, y)
        if unit or found:
            return dict(start=n, step=i, odd_value=y, status="short return",
                        immediate_smaller_unit=p if unit else None, checkpoint=found)
    return dict(start=n, through=window, status="no signal in window",
                scope="Only the odd observations and the stated short tests were searched.")


def pair(z):
    if z < 0:
        raise ValueError("Choose a nonnegative index.")
    y = 62762119218*z+263969
    a, b = 41841412812*z+175979, 51539607552*z+216767
    ticket = checkpoint(a, y)
    require(ticket and ticket == checkpoint(b, y), "Return records differ")
    p = immediate(y)
    require(p == a < b, "Wrong strict comparison")
    records = []
    for n, t in [(a, 2), (b, 54)]:
        path = list(walk(n, t))
        require(n % 12 == 11 and min(path) == n and path[-2:] == [2*y, y], "Origin replay")
        records.append(dict(original=n, steps_to_even=t-1, strictly_smaller=p < n))
    return dict(visible=ticket, question="Is there a strictly smaller one-step sender to 2y?",
                shared_even=2*y, candidate=p, without_original="open", origins=records)


def controls():
    # Independent enumeration. Stop just before the fourth odd update.
    queries = 0
    for n in range(1, 181):
        hits = {}
        parents = {step(p) for p in range(1, n)}
        for p in range(5, n, 12):
            x, odds, t = p, 0, 0
            while True:
                if x % 2:
                    if x >= n:
                        require(x not in hits, "Nonunique return")
                        hits[x] = (p, t)
                    if odds == 3:
                        break
                    odds += 1
                x, t = step(x), t+1
        for y in range(n | 1, 2*n+1, 2):
            p = immediate(y)
            require((p is not None and p < n) == (2*y in parents), (n, y))
            r = checkpoint(n, y)
            require(((r["start"], r["steps"]) if r else None) == hits.pop(y, None), (n, y, r))
            queries += 1
        require(not hits, hits)
    for z in (0, 1, 17, 2**127):
        pair(z)
    for n, t, sender, one in [(7498855, 54, None, 6087799),
                              (33886473319, 41, 25761596585, 28981796159),
                              (197164135, 51, 189705257, None)]:
        require(scan(n, t-1)["status"] == "no signal in window", n)
        got = scan(n, t)
        chk = got["checkpoint"]
        require(got["step"] == t and (chk and chk["start"]) == sender, n)
        require(got["immediate_smaller_unit"] == one, n)
    return dict(exhaustive_small_queries=queries, pairs=4, before_and_at=3)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--pair", type=int, metavar="INDEX")
    group.add_argument("--start", type=int)
    group.add_argument("--check", action="store_true")
    parser.add_argument("--window", type=int, help="ordinary steps including the last observation")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    if args.window is not None and args.start is None:
        parser.error("--window needs --start")
    try:
        if args.check:
            data = controls()
        elif args.start is not None:
            data = scan(args.start, args.window if args.window is not None else 60)
        else:
            data = pair(args.pair if args.pair is not None else 0)
    except ValueError as error:
        parser.error(str(error))
    if not args.check:
        data.update(source="short_return.py", evidence="integer replay",
                    permission="not evaluated")
    if args.json or "origins" not in data:
        print(json.dumps(data, indent=2))
        return
    print("One marked path")
    print(" -> ".join(f"{n:,}" for n in data["visible"]["path"]))
    print("Can a smaller number reach", f'{data["shared_even"]:,}', "in ONE step?")
    print("With just this path the answer stays open.")
    for row in data["origins"]:
        code = "YES" if row["strictly_smaller"] else "NO"
        op = "<" if row["strictly_smaller"] else "="
        print(f'{code:>3}   {data["candidate"]:,} {op} {row["original"]:,}'
              f'   (original reaches the shared value at step {row["steps_to_even"]})')


if __name__ == "__main__":
    main()
