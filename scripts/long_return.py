"""Construct a long return, or test just the supplied start. Standard library only."""
import argparse
import json


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def path(x, steps):
    result = [x]
    for _ in range(steps):
        x = 3*x+1 if x & 1 else x//2
        result.append(x)
    return result


def choice(x, remaining):
    """Find a prefix that repays its cost, or use the terminal allowance."""
    m = min(remaining, 11)

    def visit(y, i, paid):
        if i == m:
            return () if 2*paid <= 5*i+3 else None
        if y % 3 == 0:
            return None
        if i and 2*paid <= 5*i:
            return ()
        if i == 10:
            return None
        for a in range(1 if y % 3 == 2 else 2, 7, 2):
            tail = visit((y << a)//3, i+1, paid+a)
            if tail is not None:
                return (a,) + tail
        return None

    # With exactly ten moves left, arrival may be on a multiple of three.
    word = visit(x, 0, 0)
    check(word, "No permitted prefix")
    return word


def reverse(target, k):
    moves = []
    y = target
    while len(moves) < k:
        for a in choice(y, k-len(moves)):
            check(1 <= a <= 6 and (y << a) % 3 == 1, "Nonintegral parent")
            y = (y << a)//3
            moves.append(a)
    check(len(moves) == k and 2*sum(moves) <= 5*k+3, "Halving bound")
    check(3**k*(y+1) <= 2**sum(moves)*(target+1), "Size estimate")
    return y, moves


def fmt(x):
    """Exact JSON strings even for numbers beyond Python's decimal conversion limit."""
    return str(x) if x.bit_length() <= 2000 else hex(x)


def clock(v, r):
    w = 26244*v+20351
    check((w+1) % (1 << r) == 0, "Rise unavailable")
    return 3**r*((w+1) >> r)-1


def inspect(n, r, d):
    """One deterministic choice of backward path. A miss excludes only that choice."""
    v, rem = divmod(n, 4096)
    m = r+d
    h = 13*m//5+37
    result = dict(start=fmt(n), rise=r, extra_trits=d, permission="not evaluated")
    if rem != 3175 or (26244*v+20352) % (1 << r):
        return dict(result, status="outside domain", scope="This residue and rise only.")
    y = clock(v, r)
    z, moves = reverse(4*y, m+16)
    a = sum(moves)
    x1, rem = divmod((z+1) << h, 3**h)
    if rem or x1 % 9 != 5:
        return dict(result, status="open", scope="The selected word lacks the required prefix.",
                    reverse_halvings=a)
    p = (4*x1-5)//3
    j = m+16+a+2*h+4
    i = 17+2*r
    check(0 < p < n and p % 12 == 5, "Smaller checkpoint")
    left, right = path(n, i), path(p, j)
    check(left[-1] == right[-1] == 2*y, "Shared value")
    check(right[-2] == 4*y and right[3+2*h] == z, "Clock boundaries")
    cost = sum(v & 1 for v in right[:-1])
    check(cost == 18*m//5+54 and j <= 10*m+133, "Cost mismatch")
    fresh = set(left[:-1]).isdisjoint(right)
    return dict(result, status="smaller checkpoint", checkpoint=fmt(p),
                original_steps=i, partner_steps=j, partner_odd=cost, reverse_halvings=a,
                first_in_prefixes=fresh, meeting=fmt(2*y), basis="ordinary integer replay")


def generate(r, e=None, d=0, index=0, seed=None, bits=0):
    """Return one member and its arithmetic line without editing the supplied start."""
    if seed is None:
        e = max(2, r) if e is None else e
        if e < max(2, r):
            raise ValueError("The exact run length must be at least two and at least the rise.")
        modulus = 1 << (e-1)
        v = ((1 << (e-2))-5088)*pow(3**8, -1, modulus) % modulus
        v += modulus*((8391-v)*pow(modulus, -1, 3**(8+d)) % 3**(8+d))
        reference = None
    else:
        v, rem = divmod(seed, 4096)
        if rem != 3175 or (26244*v+20352) % (1 << r):
            raise ValueError("The reference needs residue 3175 mod 4096 and the requested rise.")
        word = 26244*v+20352
        e = (word & -word).bit_length()-1
        reference = fmt(seed)
    scale = max(e, bits)
    step_v = (1 << scale)*3**(8+d)
    m = r+d
    h = 13*m//5+37
    v += step_v*(4**(10*m+133))
    y = clock(v, r)
    z, moves = reverse(4*y, m+16)
    s = sum(moves)+scale-r+4
    mod = 3**(h+2)
    t0 = (-(1 << h)*(z+1)-4*3**h)*pow(1 << (h+s), -1, mod) % mod
    v += step_v*(t0+mod*index)
    n = 4096*v+3175
    rec = inspect(n, r, d)
    check(rec["status"] == "smaller checkpoint" and rec["first_in_prefixes"], "Route mismatch")
    check((26244*v+20352) % (2 << e) == 1 << e, "Exact rise length")
    if seed is not None:
        check(n != seed and (n-seed) % (2**bits*3**(8+d)) == 0, "Reference digits")
    else:
        check(n % 6561 == 6193, "Terminal class")
        if d:
            check(n % 19683 == 6193, "Prior price class")
    return dict(rec, index=fmt(index), run_length=e, reference=reference,
                original_stride=fmt(4096*step_v*mod), checkpoint_stride=fmt(3 << (h+s+2)))


def compare(r, d, window=17, bits=9, trits=5):
    """Two distinct pairs with the same visible clock and residue reports."""
    stride = 2**(bits+window)*3**trits
    first = generate(r, d=d)
    other = generate(r, d=d, index=stride)
    modulus = 2**bits * 3**trits

    def view(row):
        x, p = int(row["start"], 0), int(row["checkpoint"], 0)
        return dict(clocks=[row["original_steps"], row["partner_steps"], row["partner_odd"]],
                    low_pairs=[[u % modulus, v % modulus] for u,v in
                               zip(path(x, window), path(p, window))])
    check(first["start"] != other["start"] and view(first) == view(other), "Different readings")
    return dict(visible=view(first), modulus=modulus, different_originals=True,
                same_fate_within_each_pair=True, convergence="not tested",
                permission="not evaluated")


def twins():
    """Exactly the two starts in LongReturn.Demo and the CLEAN PEACHES client."""
    n = 3175
    other = generate(7, d=0, seed=n, bits=206)
    x = int(other["start"], 0)
    mod = 2**8 * 3**8
    left, right = path(n, 198), path(x, 5202)
    check(left.index(1) == 198 and right.index(1) == 5202, "Changed first visit")
    check(max(left) < mod and left == [u % mod for u in right[:199]], "Window differs")
    check(x != n and right[198] != 1, "Lost exact distinction")
    # Independent finite descent for every positive smaller start.
    # Check the marker before stopping at 1 or a previously checked start.
    endpoint = left[32]
    check(endpoint > 4, "Marker lies on the terminal cycle")
    for p in range(2, n):
        y = p
        for _ in range(133):
            check(y != endpoint, "Earlier visit to the marker")
            if y < p:
                break
            y = 3*y+1 if y & 1 else y//2
        else:
            raise ArithmeticError("Descent check exhausted")
    return dict(originals=[str(n), str(x)], modulus=mod, shared_readings=left,
                first_visits=[198, 5202], exact_at_198=["1", str(right[198])],
                smaller_partner_at_31=[False, True],
                larger_example=other, smaller_starts_covered=n-1, permission="not evaluated")


def controls():
    for k in range(1, 301):
        _, word = reverse(4, k)
        check(len(word) == k, "Reverse length")
    rises = [*range(1, 51), 64, 80, 100, 128, 150, 256]
    for r in rises:
        for e in (max(2,r), r+17):
            for d in (0, 1, 4):
                first = generate(r, e, d)
                second = generate(r, e, d, 1)
                for key in ["start", "checkpoint"]:
                    change = int(second[key], 0) - int(first[key], 0)
                    check(change == int(first["original_stride" if key=="start" else "checkpoint_stride"], 0),
                          (r, e, d, key))
        compare(r, 1)
    check(inspect(7498855, 3, 0)["status"] == "open", "Reference must stay open on this word")
    check(inspect(7498855, 4, 0)["status"] == "outside domain", "Impossible rise")
    for d in (0, 1, 4):
        for bits in (0, 24, 64):
            generate(3, d=d, seed=7498855, bits=bits)
    pair = twins()
    return dict(identical_readings=len(pair["shared_readings"]), ordinary_pairs=12*len(rises), reverse_lengths=300, mixed_windows=len(rises),
                references=9, miss_controls=2)


def integer(text):
    return int(text, 16 if text.lower().startswith("0x") else 10)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    modes = cli.add_mutually_exclusive_group()
    modes.add_argument("--test", type=integer, metavar="ORIGINAL")
    modes.add_argument("--lift", type=integer, metavar="REFERENCE")
    modes.add_argument("--compare", action="store_true")
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--demo", action="store_true", help="two starts with a shared display")
    cli.add_argument("--full", action="store_true", help="include exact integers and the shared trace in the demo")
    cli.add_argument("--rise", type=int)
    cli.add_argument("--length", type=int)
    cli.add_argument("--bits", type=int)
    cli.add_argument("--extra-trits", type=int)
    cli.add_argument("--index", type=integer)
    args = cli.parse_args()
    if args.rise is not None and args.rise < 1:
        cli.error("Rise numbers start at 1.")
    if any(x is not None and x < 0 for x in
           [args.bits,args.extra_trits,args.index,args.test,args.lift,args.length]):
        cli.error("Use nonnegative arguments.")
    if args.bits is not None and args.lift is None:
        cli.error("--bits needs --lift")
    if args.length is not None and (args.lift is not None or args.test is not None or args.compare):
        cli.error("--length applies to generation without a reference")
    if args.index is not None and (args.test is not None or args.compare):
        cli.error("--index applies only to generation or lifting")
    r = args.rise or 17
    d = args.extra_trits or 0
    try:
        if args.full and not args.demo:
            cli.error("--full belongs to --demo")
        if args.demo:
            if any(x is not None for x in [args.rise,args.extra_trits,args.index,args.length]):
                cli.error("--demo uses the exact pair checked in Lean")
            result = twins()
            if not args.full:
                print("Low readings agree through step 198, modulo", result["modulus"])
                print("step     display     3,175 is at 1?     637-bit start is at 1?")
                for t in (0, 31, 32, 196, 197, 198):
                    print(f'{t:4}     {result["shared_readings"][t]:7,}     '
                          f'{"yes" if t==198 else "no":17}  no')
                print("First visits to 1   198 and 5,202")
                print("Smaller checkpoint first joining at step 31   no and yes")
                return
        elif args.check:
            if any(x is not None for x in [args.rise,args.extra_trits,args.index,args.length]):
                cli.error("--check runs the fixed replay suite")
            result = controls()
        elif args.test is not None:
            result = inspect(args.test, r, d)
        elif args.compare:
            result = compare(r, d)
        else:
            result = generate(r, args.length, d, args.index or 0, args.lift, args.bits or 0)
    except ValueError as err:
        cli.error(str(err))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
