"""Replay the step-51 meeting locally. Python 3.8 or later, no dependencies."""
import argparse
import json

# original, checkpoint, stride exponents for the original and checkpoint,
# ordinary time on the checkpoint, and the sharp marked odd count.
CASES = {
    "kept": (271809883885237192208694825323623, 228861197753045889889444897139369,
             51, 106, 180, 75),
    "full": (3090835092802387538922835047, 2344851654414114732976548521,
             41, 90, 154, 65),
}


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def path(n, t):
    out = [n]
    for _ in range(t):
        n = 3*n+1 if n % 2 else n//2
        out.append(n)
    return out


def replay(family, index):
    """Compute both witnesses independently of the visibility choice."""
    n0, p0, r, h, steps, expected = CASES[family]
    n = n0 + (2**27 * 3**r)*index
    p = p0 + (2**h * 3)*index
    left = path(n, 51)
    right = path(p, steps)
    other = right[5]
    check(0 < p < other < n and p % 12 == 5 and other % 12 == 11, "start comparison")
    check(n % (2**27) == 58854503, "binary class")
    if family == "kept":
        check(n % 6561 == 6193, "terminal residue")
    check(left[-1] == right[-1] and min(left) == n, "original clock")
    check(set(left[:-1]).isdisjoint(right) and right[-1] not in right[:-1],
          "earlier meeting in the prefixes")
    cost = sum(x % 2 for x in right[:-1])
    cheaper = sum(x % 2 for x in right[5:-1])
    check((cheaper, cost) == (expected-2, expected), "odd counts")
    return dict(family=family, index=str(index), original=str(n), original_steps=51,
                meeting=str(left[-1]),
                any_start=dict(start=str(other), steps=steps-5, odd=cheaper),
                checkpoint=dict(start=str(p), steps=steps, odd=cost))


def answer(record, budget, rule):
    prices = [record["any_start"]["odd"], record["checkpoint"]["odd"]]
    answers = [v <= budget for v in prices]
    if rule == "unknown" and answers[0] != answers[1]:
        return "open"
    return "yes" if answers[int(rule == "marked")] else "no"


def recover(start, window):
    """Executable version of Mirror.found, with a direct arithmetic replay."""
    n0, _, r, _, _, _ = CASES["kept"]
    stride = 2**27 * 3**r
    x = start
    for t in range(window+1):
        z, residue = divmod(x, stride)
        if residue == n0:
            proof = replay("kept", z)
            p = int(proof["checkpoint"]["start"])
            if p < start:
                check(path(start, t+51)[-1] == int(proof["meeting"]), "replayed link")
                return dict(original=str(start), status="smaller checkpoint", index=str(z),
                            through_step=t, checkpoint=str(p), meeting=proof["meeting"],
                            steps=[t+51, 180])
        x = 3*x+1 if x % 2 else x//2
    return dict(original=str(start), through_step=window, status="no match in this window",
                scope="One progression only. Other meetings remain possible.")


def possible_suffix(target, odd, steps):
    """Independent reverse search, grouping halvings instead of ordinary ticks."""
    if not odd:
        return True
    if not target % 3 or steps < 2*odd-1:
        return False
    # The endpoint is even. A reverse halving doubles. The only alternative
    # is an odd parent (value-1)/3 when the even value is 1 mod 3.
    for shifts in range(steps-(2*odd-1)+1):
        value = target << shifts
        if value % 6 == 4 and possible_suffix(value//3, odd-1, steps-shifts-1):
            return True
    return False


def rise_bound(r):
    """Exact normalized necessary inequality. The floor here is not an existence test."""
    def fits(k):
        a = k-2*r
        lhs = 32*2**a if a >= 0 else 32*3**(-a)
        rhs = 5*3**a if a >= 0 else 5*2**(-a)
        return k > r and lhs**6 <= (2*r+1)*rhs**6

    answer = 2*r+5
    while fits(answer-1):
        answer -= 1
    check(fits(answer), "upper limit on threshold")
    return dict(rise=str(r), first_meeting_step=str(18+2*r-1),
                odd_moves_at_least=str(answer),
                scope="Necessary for a fresh meeting during this run. Assumes the rise lasts that long.",
                basis="Mirror.run_bound on original starts 4096v+3175", existence="unsettled by this test")


def run_checks():
    # A suffix may start on an odd value. Each intervening halving costs a step.
    for a, r, f in [(1486144995800, 25, 71), (6959420205741716, 32, 91)]:
        check(not possible_suffix(a, r, f), "missed inverse case")
        check(possible_suffix(a, r, f+1), "boundary shifted")
    queries = 0
    for family in CASES:
        for z in (0, 1, 17, 2**100+3):
            item = replay(family, z)
            m = item["checkpoint"]["odd"]
            for b in range(m+4):
                queries += 3
                status = answer(item, b, "unknown")
                check(status == ("yes" if b >= m else "open" if b >= m-2 else "no"), "gap")
                check(answer(item, b, "any") == ("yes" if b >= m-2 else "no"), "any")
                check(answer(item, b, "marked") == ("yes" if b >= m else "no"), "marked")
            if family == "kept":
                n = int(item["original"])
                check(recover(n, 0)["steps"] == [51, 180], "at origin")
                check("steps" not in recover(2*n, 0), "premature result")
                check(recover(2*n, 1)["steps"] == [52, 180], "later transfer")
                check("steps" not in recover(n-1, 0), "changed residue")
    for r in range(1, 161):
        k = int(rise_bound(r)["odd_moves_at_least"])
        for trial in (k-1, k):
            lhs = (2**(trial-r)*3**r*32)**6
            rhs = (2*r+1)*(3**(trial-r)*2**r*5)**6
            check((trial > r and lhs <= rhs) == (trial == k), "bound mismatch")
    return dict(rises=160, pairs=8, suffix_boundaries=2, decision_queries=queries, screen_controls=16)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--scan", type=int, metavar="START")
    mode.add_argument("--index", type=int)
    mode.add_argument("--rise", type=int, metavar="R")
    mode.add_argument("--check", action="store_true")
    parser.add_argument("--window", type=int)
    parser.add_argument("--budget", type=int)
    parser.add_argument("--family", choices=CASES)
    parser.add_argument("--rule", choices=("unknown", "any", "marked"))
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    if args.rise is not None and args.rise <= 0:
        parser.error("Use a positive rise index.")
    if args.scan is not None and args.scan <= 0:
        parser.error("Use a positive start.")
    if any(n is not None and n < 0 for n in (args.index, args.window, args.budget)):
        parser.error("Window, index and budget must be nonnegative.")
    if args.scan is None and args.window is not None:
        parser.error("--window needs --scan")
    if (args.scan is not None or args.rise is not None or args.check) and any(
            x is not None for x in (args.budget, args.rule, args.family)):
        parser.error("Budget, rule and family apply to the step-51 example only.")
    if args.check:
        data = run_checks()
    elif args.rise is not None:
        data = rise_bound(args.rise)
    elif args.scan is not None:
        data = recover(args.scan, args.window or 0)
    else:
        data = replay(args.family or "kept", args.index or 0)
        budget = args.budget if args.budget is not None else data["checkpoint"]["odd"]-1
        rule = args.rule or "unknown"
        result = answer(data, budget, rule)
        data.update(budget=budget, rule=rule, result=result,
                    scope="First meeting in the two prefixes at original step 51.",
                    evidence="Paths replayed here. Minimum costs from Mirror.sharp.",
                    authority="not evaluated")
        if not args.json:
            print(f'Original {data["original"]}, step 51')
            print(f'Shared value {data["meeting"]}')
            for label in ("any_start", "checkpoint"):
                row = data[label]
                name = "Any smaller start" if label == "any_start" else "Smaller, 5 mod 12"
                print(f'{name}   {row["odd"]} odd moves   {row["steps"]} ordinary steps')
            print(f'Budget {budget}   Rule {rule}   Result {result.upper()}')
            if result == "open":
                print("Does the partner need to be 5 modulo 12?")
            return
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
