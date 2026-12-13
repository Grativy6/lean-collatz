"""Exact residue-aware prefix count. Python 3.10+, standard library only.

Propagate ordinary integer counts by the current residue and odd count.
Recover each extra allowance by an integer inequality, without the Lean
table of exponents or its packed state representation.
"""
import argparse
import json
from collections import Counter

from check_handoffs import checked_covers, old_addresses, PERIOD
from read_prefixes import HOME, KEY, mass
from whole_addresses import REMOVED

PRICE = {1:144, 2:72, 4:36, 5:96, 7:108, 8:192, 10:48, 11:72, 13:36,
         14:288, 16:108, 17:48, 19:144, 20:24, 22:36, 23:288, 25:108, 26:128}
BASE = 111392895511726489232114962354708414542478444038268693240532908239357678483345659600039722571888032351814
EXACT = 27275255987189237475816995865092035032683234796479921550041905560964636150994587349023606708594421344066


def allowance(price):
    limit, value, e = 27**485 * 3**1046, price**485, 0
    while value*3 < limit:
        value *= 3
        e += 1
    assert value < limit <= value*3
    return e


EXTRA = {r: allowance(p) for r, p in PRICE.items()}


def evaluate(n, bits):
    """A separate forward walk. Keep the earliest failing shortcut, if any."""
    score, first = 0, None
    for j in range(1, 12+bits):
        score += n%2
        n = (3*n+1)//2 if n%2 else n//2
        if j >= 11 and first is None and 485*score+1045 < 306*j+EXTRA[n%27]:
            first = j
    return n%27, score, first


def initial(addresses):
    states = Counter()
    for n in addresses:
        r, a, low = evaluate(n, 0)
        assert low is None
        states[r, a] += 1
    return states


def advance(states, bits):
    for d in range(1, bits+1):
        children = Counter()
        for (r, a), count in states.items():
            for z, score in ((14*r%27, a), (14*(3*r+1)%27, a+1)):
                if 485*score+1045 >= 306*(11+d)+EXTRA[z]:
                    children[z, score] += count
        states = children
    return states


def check(addresses, initial_states):
    assert set(PRICE) == {r for r in range(27) if r%3}
    assert len(addresses) == 44070 and sum(initial_states.values()) == 44070
    assert 1048577**485 * 3**306 <= 2097152**485
    assert evaluate(HOME+PERIOD*KEY, 33)[2] == 43
    assert evaluate(HOME+PERIOD*137, 8) == (11, 12, None)
    assert evaluate(HOME+PERIOD*225, 8) == (20, 12, 19)
    assert evaluate(HOME+PERIOD*137, 18)[2] == 29
    # Every initial state, including all its lifts through 11 extra bits.
    samples = {evaluate(a, 0)[:2]: a for a in sorted(addresses)}
    assert set(samples) == set(initial_states)
    for state, a in samples.items():
        direct = Counter()
        for k in range(2**11):
            r, score, low = evaluate(a+PERIOD*k, 11)
            if low is None:
                direct[r, score] += 1
        assert direct == advance({state:1}, 11)
    assert mass(addresses, 352)["remaining"] == BASE
    assert sum(advance(initial_states, 352).values()) == EXACT
    assert 24485*BASE < 100000*EXACT < 24486*BASE
    print(f"Direct comparison of {len(samples)*2**11} lifts over {len(samples)} initial states passed.")
    print("The 33-bit exception first fails at shortcut 43 and is counted once.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--bits", type=int, default=352)
    args = parser.parse_args()
    if not 0 <= args.bits <= 704:
        parser.error("use 0 through 704 extra bits")
    parents, _ = checked_covers(old_addresses())
    addresses = parents-REMOVED
    states = initial(addresses)
    if args.check:
        if not __debug__:
            parser.error("checks need Python assertions enabled")
        check(addresses, states)
    if not args.check or args.bits != 352:
        after = sum(advance(states, args.bits).values())
        before = mass(addresses, args.bits)["remaining"]
    else:
        after, before = EXACT, BASE
    print(json.dumps(dict(addresses=len(addresses), extra_bits=args.bits,
                          prior=before, remaining=after), indent=2))


if __name__ == "__main__":
    main()
