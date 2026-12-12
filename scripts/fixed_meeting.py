"""Step 51 on the screened progression. Standalone integer arithmetic, Python 3.8+."""
import argparse
import json

FIRST = 275607850087
STEP = 293534171136
TARGET = 6959420205741716
DEFAULT = 271809883885237192208694825323623
T41 = 3**41
ROOTS = (4330047380523476393, 4330047380523476383, 4330047380523476379)
NAMES = ("Any smaller start", "Prime to three", "5 modulo 12")
WIDTH = (41, 42, 44)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def fixed(b):
    # Solve the forced prefix equations using the inverse of two modulo powers of three.
    u = -(b+1)*pow(2**62, -1, T41) % T41
    v = (5*3**42-b-1)*pow(2**62, -1, 3**44) % (3**44)
    p = 2**41*((b+1+2**62*u)//T41)-1
    m = (2**44*((b+1+2**62*v)//3**42)-5)//3
    require(v % T41 == u and m % 12 == 5, "bad class")
    return u, p, v, m


ROWS = tuple(fixed(b) for b in ROOTS)
require(all(u % 3 == v % 3 == i for i, (u,p,v,m) in enumerate(ROWS)), "wrong index trit")


def path(n, t):
    a = [n]
    for _ in range(t):
        n = 3*n+1 if n%2 else n//2
        a.append(n)
    return a


def check_path(n, p, ticks, odd, original):
    right = path(p, ticks)
    require(0 < p < n and original[-1] == right[-1], "no meeting")
    require(set(original[:-1]).isdisjoint(right), "earlier meeting")
    require(sum(x & 1 for x in right[:-1]) == odd, "wrong charge")
    return dict(start=str(p), ordinary_steps=ticks, odd_moves=odd)


def lookup(n):
    q, r = divmod(n-FIRST, STEP)
    if r or q<0:
        return dict(status="outside domain", start=str(n), scope="This progression only.")
    u,p,v,m = ROWS[q%3]
    trial = q%T41 == u
    plain = p+2**103*(q//T41)
    marked = m+3*2**106*(q//(3**44))
    unit = trial and plain%3!=0
    win = q%(3**44) == v
    rec = dict(status="classified", start=str(n), index=str(q),
               question="fresh meeting at original step 51",
               any_within_73=trial, unit_within_73=unit, marked_within_75=win,
               claims="Alternates.plain_iff, marked_iff, save_iff",
               permission="not evaluated")
    if trial or win:
        left = path(n,51)
        rec["shared"] = str(left[-1])
        rec["ordinary_partner"] = check_path(n, plain, 175, 73, left)
        if win:
            rec["marked_partner"] = check_path(n, marked, 180, 75, left)
            require(unit and marked%12 == 5 and 8*plain == 9*marked+7 and
                    path(marked, 5)[-1]==plain, "bad link")
    return rec


def residues():
    ordinary = [u for u,p,v,m in ROWS]
    unit = [u+T41*k for u,p,v,m in ROWS for k in range(3) if (p+2*k)%3]
    marked = [v for u,p,v,m in ROWS]
    return ordinary, unit, marked


def partial(q, trits):
    """The low digits supplied to this function are the whole observation."""
    out = {}
    for name, width, ids in zip(NAMES, WIDTH, residues()):
        available = 3**min(width,trits)
        possible = 3**width//available
        hits = sum(x%available==q%available for x in ids)
        out[name] = "no" if not hits else "yes" if hits == possible else "open"
    return out


def suffix(x, turns, steps):
    """Independently group the last halvings in the finite inverse calculation."""
    if not turns:
        yield x<<steps
        return
    if not x%3 or steps<2*turns-1:
        return
    for e in range(steps-(2*turns-1)+1):
        y=x<<e
        if y%6==4:
            yield from suffix(y//3, turns-1, steps-e-1)


def controls():
    require(not list(suffix(TARGET,32,91)), "cheaper suffix")
    require(tuple(sorted(suffix(TARGET,32,92),reverse=True))==ROOTS, "suffix roots")
    for i,(u,p,v,m) in enumerate(ROWS):
        wins=[]
        for d in range(27):
            q = u+T41*d
            for j in (0,1,17,2**80):
                x = q+3**44*j
                rec = lookup(FIRST+STEP*x)
                flags = [rec[k] for k in ("any_within_73","unit_within_73","marked_within_75")]
                require(flags[0] and flags[2] == (d == v//T41), "wrong marked answer")
                require(flags[1] == ((p+2*d)%3!=0), "wrong unit answer")
                require(list(partial(x,44).values())==["yes" if b else "no" for b in flags],
                        "partial decoder")
                if not j:
                    wins.append(flags)
        require([sum(xs) for xs in zip(*wins)] == [27,18,1], "cardinalities")
        for j in range(7):
            for label,D in zip(NAMES, WIDTH):
                cond = v if D == 44 else u
                # For the unit question, start on the non-unit subclass.
                if D == 42:
                    cond += T41*next(k for k in range(3) if (p+2*k)%3 == 0)
                other = cond+2**j*3**(D-1)
                require(cond % 2**j == other % 2**j, "binary suffix")
                require(partial(cond,D-1) == partial(other,D-1), "low suffix")
                require(partial(cond,D-1)[label] == "open", "premature closure")
                require(partial(cond,D)[label] != partial(other,D)[label], "wasted digit")
        require(partial(v,43)[NAMES[2]]=="open" and partial(v,44)[NAMES[2]]=="yes", "critical trit")
        require(not lookup(FIRST+STEP*(u+3))["any_within_73"], "neighbor")
    require(lookup(DEFAULT-1)["status"]=="outside domain", "wrong residue")
    require(lookup(DEFAULT)["marked_partner"]["start"]=="228861197753045889889444897139369",
            "historical witness changed")
    require(set(partial(0,41).values())=={"no"}, "closed no")
    neighbor = 597733634767084747024
    historical = (DEFAULT-FIRST)//STEP
    require(partial(neighbor,43) == partial(historical,43), "changed at digit 43")
    other = lookup(FIRST+STEP*neighbor)
    require(other["unit_within_73"] and not other["marked_within_75"], "other rule")
    require(lookup(FIRST+STEP*ROWS[1][0])["unit_within_73"] is False, "multiple of three")
    return dict(roots=list(map(str,ROOTS)), grid_queries=324, cutoff_pairs=63, refinements_per_row=[27,18,1],
                minimum_trits=list(WIDTH))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument("--start", type=int)
    group.add_argument("--index", type=int, help="q in the fixed progression")
    group.add_argument("--check", action="store_true")
    parser.add_argument("--trits", type=int, help="show only conclusions from this many low trits of q")
    parser.add_argument("--json", action="store_true")
    args=parser.parse_args()
    if args.check:
        if args.trits is not None:
            parser.error("--check has its own set of trit counts")
        print(json.dumps(controls(),indent=2))
        return
    if args.trits is not None and not 0<=args.trits<=44:
        parser.error("Choose between 0 and 44 trits.")
    if args.index is not None and args.index<0:
        parser.error("Use a nonnegative index.")
    if args.start is not None and args.start<=0:
        parser.error("Use a positive start.")
    n=FIRST+STEP*args.index if args.index is not None else args.start or DEFAULT
    q,r=divmod(n-FIRST,STEP)
    if r or q<0:
        print(json.dumps(lookup(n),indent=2))
        return
    if args.trits is not None:
        low=q%3**args.trits
        record=dict(trits=args.trits, visible_index=str(low), answers=partial(low,args.trits),
                    original_step=51, budgets=[73,73,75], permission="not evaluated")
        print(json.dumps(record,indent=2))
        return
    rec=lookup(n)
    if args.json:
        print(json.dumps(rec,indent=2))
        return
    print("Original", n, "  Step 51")
    print(f'{"Allowed partner":20} {"Odd limit":>9}  {"Fits":>4}  {"Steps":>5}  Partner')
    for name,limit,flag,key in zip(NAMES,(73,73,75),("any_within_73","unit_within_73","marked_within_75"),
                                   ("ordinary_partner","ordinary_partner","marked_partner")):
        answer="yes" if rec[flag] else "no"
        row=rec[key] if rec[flag] else {}
        print(f'{name:20} {limit:9}  {answer:>4}  {row.get("ordinary_steps","-"):>5}  {row.get("start","-")}')
    print("Only fresh meetings at this step and within these limits are classified.")


if __name__ == "__main__":
    main()
