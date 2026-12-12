#!/usr/bin/env python3
"""Price a first meeting over a class of starts and replay a constructed pair."""
import argparse
import json
from dataclasses import asdict, dataclass
from functools import lru_cache
from itertools import count


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sixth_root(n):
    """Integer floor, including at exact sixth powers."""
    lo, hi = 0, 1 << ((n.bit_length() + 5) // 6)
    while lo + 1 < hi:
        m = (lo + hi) // 2
        if m**6 <= n:
            lo = m
        else:
            hi = m
    return lo


def reaches_four(a, odds, halves):
    while a != 4:
        if a % 2:
            odds -= 1
            a = 3*a - 1
        else:
            halves -= 1
            a //= 2
        if odds < 0 or halves < 0:
            return False
    return odds == 0 and halves == 0


@lru_cache(maxsize=128)
def mirror(r, cap):
    """Exhaust the odd seeds at each feasible halving count in increasing order."""
    require(r > 0 and cap >= 3, "Use a positive rise and a seed cap of at least three.")
    denominator = 3**(6*r)
    for h in count(r):
        limit = sixth_root((2*r + 1) * (4 << h)**6 // denominator)
        for a in range(3, min(cap, limit) + 1, 2):
            if reaches_four(a, r, h):
                return a, h
        if limit > cap:
            raise ValueError(f"Open at {h} halvings. The next complete interval needs "
                             f"seeds through {limit}, above --cap {cap}.")


@dataclass(frozen=True)
class Pair:
    rise: int
    extra_threes: int
    marked: bool
    mirror_seed: int
    mirror_halvings: int
    minimum_odd_moves_in_class: int
    original: int
    partner: int
    original_steps: int
    partner_steps: int
    meeting: int


def path(n, steps):
    xs = [n]
    for _ in range(steps):
        n = 3*n + 1 if n % 2 else n // 2
        xs.append(n)
    return xs


def replay(p):
    """Only ordinary positive steps. Check freshness against both full prefixes."""
    require(0 < p.partner < p.original and p.partner % 3 != 0, "Partner size or unit")
    require(not p.marked or p.partner % 12 == 5, "Checkpoint residue")
    require((p.original + 1) % (2**p.rise * 3**p.extra_threes) == 0, "Original class")
    require(p.original_steps == 2*p.rise - 1, "Original clock")
    left = path(p.original, p.original_steps)
    right = path(p.partner, p.partner_steps)
    require(left[-1] == right[-1] == p.meeting, "Different endpoints")
    require(set(left[:-1]).isdisjoint(right), "Earlier intersection")
    require(sum(x % 2 for x in right[:-1]) == p.minimum_odd_moves_in_class, "Odd budget")


def price(r, e, marked, bits, ref, cap):
    """Choose a new original with the specified binary reading. Never edit ref."""
    require(1 <= r and e >= 0 and bits >= 0 and ref >= 0, "Check the input signs.")
    require((ref + 1) % 2**r == 0, "The reference does not admit this rise.")
    depth = r + e
    require((2*depth + 1)*2**(6*r) <= 3**(6*r) or 2**(112+r) <= 3**r,
            "Outside the proven transfer range. No minimum certified.")
    a, h = mirror(depth, cap)
    D = 4 << h
    scale = 2**r * 3**e
    fee = 2 if marked else 1
    s = 1
    while fee * 2**s * D >= 3**s * scale:
        s += 1
    c = s - int(marked)
    # Force c leading single cuts, with the optional initial two-cut.
    # Solve for u in w+1 = 2^r 3^e u. The binary reading is independent.
    modulus = 3**(c+2)
    phase = 5 * pow(2**c, -1, 9) % 9
    u0 = ((a - 1 + 3**c * phase) * pow(D, -1, modulus)) % modulus
    binary = 2**max(0, bits-r)
    index = (((ref + 1) // 2**r - 3**e * u0) *
             pow(3**e * modulus, -1, binary)) % binary
    u = u0 + modulus*index
    if not u:
        u = modulus*binary
    w = scale*u - 1
    require((w - ref) % 2**bits == 0, "Binary mismatch")
    d, rem = divmod(D*u - a + 1, 3**c)
    require(not rem and d > 0 and 2**c*d % 9 == 5, "Misaligned prefix")
    p = 2**c*d - 1
    if marked:
        p = (4*p - 1) // 3
    pair = Pair(r, e, marked, a, h, depth+s, w, p, 2*r-1,
                2*s + int(marked) + depth+h+1, 2*(3**depth*u - 1))
    replay(pair)
    return pair


def inverse_clocks(r, limit):
    """Independent small control. Grow predecessors from 4 without the seed bound."""
    pending = [(4, 0, 0)]
    seen = set()
    while pending:
        x, a, h = pending.pop()
        if a == r:
            seen.add(h)
            continue
        if h < limit:
            pending.append((2*x, a, h+1))
        if x % 6 == 2:
            pending.append(((x+1)//3, a+1, h))
    return seen


def check():
    for i in range(80):
        require(sixth_root(i**6) == i and sixth_root((i+1)**6-1) == i, "Root boundary")
    for r in range(1, 13):
        _, h = mirror(r, 10000)
        require(inverse_clocks(r, h) == {h}, "Inverse control disagrees")
    expected = {(17, 0): (48, 50), (17, 1): (52, 53), (18, 0): (53, 54)}
    samples = 0
    for r in range(1, 28):
        ref = 2**r - 1
        for e in (0, 1):
            for b in (0, r+1, 96, 352):
                rows = [price(r, e, marked, b, ref, 10000) for marked in (False, True)]
                a, c = costs = tuple(row.minimum_odd_moves_in_class for row in rows)
                require(c-a in (1, 2), "Checkpoint surcharge")
                if (r, e) in expected:
                    require(costs == expected[r, e], "Lean example mismatch")
                samples += 2
    for args in [(17, 0, False, 64, 0, 500), (17, 0, False, 64, 131071, 100),
                 (1, 20, True, 10, 1, 1000)]:
        try:
            price(*args)
        except ValueError:
            continue
        raise ValueError("Invalid input or exhausted search was accepted")
    return {"replayed_pairs": samples, "reverse_tree_controls": 12, "negative_controls": 3}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rise", type=int, default=17)
    ap.add_argument("--threes", type=int, default=0, help="extra factors of 3 required in w+1")
    ap.add_argument("--marked", action="store_true", help="require a partner at 5 modulo 12")
    ap.add_argument("--bits", type=int, default=64, help="low binary digits kept from the reference")
    ap.add_argument("--reference", type=int, help="binary template only, defaults to 2^rise - 1")
    ap.add_argument("--cap", type=int, default=100000, help="largest mirror seed to try")
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    if args.check:
        print(json.dumps(check()))
        return
    if args.rise < 1 or min(args.threes, args.bits) < 0:
        ap.error("Use a positive rise and nonnegative precision.")
    ref = 2**args.rise - 1 if args.reference is None else args.reference
    try:
        result = price(args.rise, args.threes, args.marked, args.bits, ref, args.cap)
        print(json.dumps({"binary_reference": ref, "low_bits_kept": args.bits,
                          "scope": "Minimum over the class. A newly constructed original.",
                          "witness": asdict(result)}, indent=2))
    except ValueError as err:
        ap.error(str(err))


if __name__ == "__main__":
    main()
