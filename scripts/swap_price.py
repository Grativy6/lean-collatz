"""Does looking back through two swaps lower the left price?

The yes/no test uses only two residues of the starting number once
admission is known. --compare actually recovers the competing witness.
Run without arguments for the two pairs, or use --check for controls.
"""
from argparse import ArgumentParser
import json

from exit_reader import split
from wide_reader import FAMILIES

MODULUS = 3**22
PERIOD = 8*MODULUS
CUTOFF = {0: (12, 10, 12, 14, 11, 12), 3: (14, 12, 13, 15, 12, 13)}
PAIRS = ((47634175167728743, 9902532395035), (36238413905947, 57661217265691))


def admissible(n):
    """Exact source and Clean premises, without assuming a global minimum."""
    if n <= 4478976 or (n % 12 != 7 and n % 36 != 23):
        return False
    e, u = split(n+1, 2)
    return (pow(3, e-2, 4)*u % 4 == 3
            and n % 27 not in (13, 22) and n % 243 not in (10, 91)
            and n % 2187 not in (1162, 1891) and n % 6561 != 2512)


def residues(bits, trits):
    """Decision only. The caller must supply readings from an admissible n."""
    if not 0 <= bits < 8 or not 0 <= trits < MODULUS:
        raise ValueError("Remainders out of range")
    # 3^22 is 1 modulo 8, so this is the canonical representative.
    n = PERIOD + trits + MODULUS*((bits-trits) % 8)
    for last, limits in CUTOFF.items():
        stride, base, _, _, modulus, entry = FAMILIES[last]
        if n % stride != base:
            continue
        middle = modulus*(n//stride)+entry
        # Any second edge forces this exponent to be at most four.
        s, v = split(4*middle+3, 3)
        if s > 4 or (2**s*v) % 3 != 2:
            continue
        m = 2**(s+2)*v-1
        for family, limit in zip(FAMILIES, limits):
            stride, base, _, _, modulus, entry = family
            if m % stride != base:
                continue
            earlier = modulus*(m//stride)+entry
            k = limit-s
            u, rem = divmod(4*earlier+3, 3**k)
            if rem == 0 and (2**k*u) % 3 != 1:
                return True
    return False


def solution(n):
    if not admissible(n):
        return None
    return residues(n % 8, n % MODULUS)


def inspect(n, compare=False):
    gain = solution(n)
    if gain is None:
        return dict(start=str(n), cheaper=None, scope="outside this test")
    result = dict(start=str(n), low_bits=n % 8, low_trits=n % MODULUS,
                  cheaper=gain, scope="at most two incoming swaps")
    if compare:
        from grouped_clock import read
        e, core = split(n+1, 2)
        q = (3**(e-2)*core-3)//4
        before, after = (read(q, 0, d) for d in (1, 2))
        if before["minimum_offer"] != n or (after["minimum_offer"] < n) != gain:
            raise ArithmeticError(("receiver mismatch", n, before, after))
        result.update(q=str(q), one_swap=str(before["minimum_offer"]),
                      two_swaps=str(after["minimum_offer"]), word=after["word"])
    return result


def controls():
    import random
    rng = random.Random(11880)
    positive = negative = 0
    for x, y in PAIRS:
        if (solution(x), solution(y)) != (True, False):
            raise ArithmeticError(("control", x, y))
    for a, (n, m) in enumerate(PAIRS):
        if (n-m) % (MODULUS if a == 0 else 3**21) or (n-m) % (2**(2 if a == 0 else 11)):
            raise ArithmeticError(("wrong control residues", a))
    # Hold both remainders fixed and vary the higher digits.
    for n in sum(PAIRS, ()):
        for _ in range(256):
            x = n+PERIOD*(4*rng.getrandbits(80))
            if admissible(x):
                if inspect(x, True)["cheaper"] != solution(n):
                    raise ArithmeticError(("unexpected lift", x))
                if solution(n):
                    positive += 1
                else:
                    negative += 1
    for _ in range(36000):
        n = rng.getrandbits(72)
        if not admissible(n):
            continue
        if inspect(n, True)["cheaper"]:
            positive += 1
        else:
            negative += 1
    if not positive or not negative or solution(7) is not None:
        raise ArithmeticError("Missing control")
    return dict(gain=positive, same=negative, outside_example=inspect(7))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("start", nargs="?", type=int)
    parser.add_argument("--compare", action="store_true", help="Run both backward searches as well")
    parser.add_argument("--check", action="store_true", help="Cross-check against the full reader")
    a = parser.parse_args()
    if a.check:
        if a.start is not None or a.compare:
            parser.error("Use --check on its own")
        data = controls()
    elif a.start is None:
        data = [[inspect(n, a.compare) for n in row] for row in PAIRS]
    else:
        data = inspect(a.start, a.compare)
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
