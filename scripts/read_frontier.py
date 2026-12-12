"""Read the finite Collatz address test, or print the two-clock collision.

All numbers are integers until the displayed percentages. The full table
uses the verified binomial formula instead of enumerating 2^352 children.
"""

import argparse
from collections import Counter
from decimal import Decimal, localcontext
from functools import lru_cache
import json
from math import comb

from check_handoffs import checked_covers, old_addresses
from find_routes import PERIOD
from linear_window import generate
from check_reverse import travel


def odds(n, steps):
    total = 0
    for _ in range(steps):
        n, bit = divmod(n, 2)
        if bit:
            n = 3*n + 2
            total += 1
    return total


@lru_cache(maxsize=None)
def tail(extra_bits, threshold):
    return sum(comb(extra_bits, j) for j in range(max(0, threshold), extra_bits+1))


def count(address, rounds):
    return tail(8*rounds, 5*rounds+5 - odds(address, 11))


def one_odd_meeting(n, rounds):
    """Recover an actual smaller checkpoint from a low score at r >= 24."""
    if n < 131072 or n % 3 == 0 or rounds < 24:
        raise ValueError("The timed lemma requires a large start prime to 3 and at least 24 rounds.")
    x, i = n, 0
    for _ in range(11 + 8*rounds + 1):
        if 64*x <= n:
            e = next(e for e in range(6) if (2**e*x) % 9 == 4)
            p = 5 + 12*((2**e*x)//9)
            j = 3 + e
            assert 3*p < 2*n and p % 12 == 5
            assert i <= 15 + 13*rounds and j <= 8
            assert travel(n, i)[0] == x
            assert travel(p, j) == (x, 1)
            return dict(start=n, companion=p, shared_state=x, forward_steps=i,
                        companion_steps=j, companion_odd_updates=1)
        if x & 1:
            x = 3*x + 1
            i += 1
        x //= 2
        i += 1
    raise AssertionError("A low-score start failed the proved dip bound.")


def summary(rounds, address, q):
    parents, _ = checked_covers(old_addresses())
    scores = Counter(odds(a, 11) for a in parents)
    bits = 8*rounds
    target = 5*rounds+5
    per_parent = 1 << bits
    retained = sum(freq*tail(bits, target-u) for u, freq in scores.items())
    assert all(odds(a % 2048, 11) == odds(a, 11) for a in parents)
    if rounds == 44:
        assert len(parents) <= retained < per_parent
        assert retained <= 44074*3*comb(352, 215) < per_parent
    with localcontext() as ctx:
        ctx.prec = 10
        ratio = str(Decimal(retained)/per_parent)
        fraction = str(Decimal(retained)/(len(parents)*per_parent))
    output = dict(rounds=rounds, extra_bits=bits, shortcut_steps=bits+11,
                  odd_threshold=target, parents=len(parents), initial_scores=dict(sorted(scores.items())),
                  children_per_parent=per_parent, retained_children=retained,
                  share_in_parent_units=ratio, fraction_of_previous=fraction,
                  address=address, eligible_before_test=address in parents,
                  retained_at_address=count(address, rounds))
    if q is not None:
        n = address + PERIOD*q
        score = odds(n, bits+11)
        assert score == odds(address + PERIOD*(q % per_parent), bits+11)
        result = "hit of 1 or smaller checkpoint meeting" if score < target else "undecided by this test"
        output.update(quotient=q, start=n, odd_updates=score, conclusion=result)
        if score < target and rounds >= 24 and n >= 131072 and n % 3:
            output['meeting'] = one_odd_meeting(n, rounds)
    return output


def pair():
    # Use the two congruences established by Clock.yes_slice and Clock.no_slice.
    a = generate(10)["k"]
    base, jump, modulus = 461188233446, 2**46, 3**16
    b = base + jump*((a-base)*pow(jump, -1, modulus) % modulus)
    assert a == 100370811981265126 and b == 1275408155933444274406
    assert a % (2**24*modulus) == b % (2**24*modulus) == 706641170659558
    assert a % 2**25 != b % 2**25
    assert (5+81*(2187+41472*b)) % 2**55 == 0
    return {"questions": ["within-ten-through-110"], "states": [
        {"id":str(k), "reading":str(k % (2**24*modulus)),
         "answers":{"within-ten-through-110":answer}} for k, answer in ((a,"yes"),(b,"no"))]}


def check():
    # Direct shortcut counts for small grids are independent of the binomial shortcut.
    for a in (1, 41, 236201, 4478975):
        for r in range(3):
            n = 8*r
            total = sum(odds(a+PERIOD*k, n+11) >= 5*r+5 for k in range(2**n))
            assert total == count(a, r)
    assert count(236201, 1) == 256
    pair()
    assert one_odd_meeting(236201, 44) == dict(start=236201, companion=19205, shared_state=3601,
                                             forward_steps=81, companion_steps=5,
                                             companion_odd_updates=1)
    for address in checked_covers(old_addresses())[0]:
        n = address + PERIOD
        if odds(n, 363) < 225:
            one_odd_meeting(n, 44)
    for price in range(10, 201):
        result = generate(price)
        assert 2*result["forward"]+50 < 31*price
    print("Passed 12 counts, the collision, 44,074 above-floor inputs and prices 10 through 200.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=44)
    parser.add_argument("--address", type=int, default=236201)
    parser.add_argument("--quotient", type=int)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--pair", action="store_true", help="emit a finite CLEAN PEACHES board")
    mode.add_argument("--check", action="store_true", help="replay the finite controls")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O so the integer checks execute.")
    if args.rounds < 0 or (args.quotient is not None and args.quotient < 0):
        parser.error("rounds and quotient must be nonnegative")
    if not 0 < args.address < PERIOD:
        parser.error("address must be a positive representative below 4478976")
    if args.check:
        check()
        return
    output = pair() if args.pair else summary(args.rounds, args.address, args.quotient)
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
