"""First visits through six under the twelve-extra-odd allowance.

The ordinary inverse search works on any checkpoint. The sparse
formulas cover all first-at-five gains and the specified binary
shapes at six. The census then applies the earlier live filter.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

from moving_cut import SIZE, column, visit, tables
from fourth_cut import first_four
from check_handoffs import checked_covers, old_addresses
from whole_addresses import REMOVED

ROOT = Path(__file__).resolve().parents[1]
ROWS = (1, 9, 125, 2037)


def first_six(n):
    result = first_four(n)
    if result['original_tick'] is not None:
        return result
    return visit(n, 5) or visit(n, 6) or dict(
        target=n, original_tick=None, excluded_through=6, extra_odd=12)


def forward_branches(exits):
    """Solve the visitor congruences by forward shortcut words.
    Each exit is (initial binary offset, constant at q=0).
    """
    out = bytearray(SIZE)
    for s in range(2, 20 - min(b for b, _ in exits)):
        for p in range(5, 3 * 2**s, 12):
            x, h = p, 0
            for _ in range(s):
                h += x % 2
                x = (3*x+1)//2 if x % 2 else x//2
            if h > 12:
                continue
            m = 3**h
            for b, v in exits:
                if 2**(s+b) >= m or (x-v) % 3:
                    continue
                q = ((x-v)//3)*pow(4*2**b, -1, m) % m
                out[q::m] = bytes([1]) * (SIZE//m)
    return out


def answers():
    """Four tables indexed by q=(n-5)/12 modulo 3^12.
    Code 7 means unresolved at six. It makes no claim at seven.
    """
    first, third, fourth = tables()
    base = bytes(a if a < 4 else b if b == 4 else 7 for a, b in zip(first, fourth))
    even = bytes(t if t < 4 else 7 for t in third)
    five = forward_branches([(3, 49), (5, 197), (6, 397)])
    six = forward_branches([(5, 193), (7, 773)])
    return {1: base,
            9: bytes(6 if f and a == 7 else a for a, f in zip(base, six)),
            125: bytes(5 if f and a == 7 else a for a, f in zip(even, five)),
            2037: even}


def shape(n):
    if n % 8 == 1:
        return n % 16
    if n % 128 == 125:
        return 125
    if n % 2048 == 2037:
        return 2037
    raise ValueError('outside the three starting conditions')


def checks(reverse=None):
    data = answers()
    raw = b''.join(data[b] for b in ROWS)
    if reverse is not None:
        control = Path(reverse).read_bytes()
        if raw != control:
            raise ValueError('ordinary reverse and forward clocks disagree')
        print('Identical first-tick labels', len(raw))
    print('Four binary cases', sha256(raw).hexdigest())
    source = (ROOT/'CollatzMarks/Fifth/Difference.lean').read_text(encoding='utf8')
    for r, name, tick in [(125, 'fifthCodes', 5), (9, 'sixthCodes', 6)]:
        qs = [q for q, t in enumerate(data[r]) if t == tick]
        block = source.split('def '+name+' : List ℕ := [')[1].split(']')[0]
        assert qs == sorted(map(int, re.findall(r'\d+', block)))
        print('First at', tick, 'quotient codes', qs)
    counts = Counter()
    touched, maximum = 0, 0
    clouds = {r: [Counter(a[k::729]) for k in range(729)] for r, a in data.items()}
    live = checked_covers(old_addresses())[0] - REMOVED
    for n in live:
        pop = clouds[shape(n)][column(n) % 729]
        counts.update(pop)
        touched += int(pop[7] < 729)
        maximum = max(maximum, 729-pop[7])
    assert len(live) == 44070 and (touched, maximum) == (33663, 607)
    assert counts == {0:786567, 1:1184, 3:94488, 4:648630, 5:135, 6:56, 7:30595970}
    print('First target tick, 7 for later or unresolved', dict(sorted(counts.items())))
    print('Parents touched', touched, 'maximum', maximum)
    for n in [29, 41, 125, 14949545, 4742141, 476661749, 395457149, 1071450101]:
        result = first_six(n)
        tick = result['original_tick']
        if n != 29:
            assert data[shape(n)][column(n)] == (7 if tick is None else tick)
        print(n, result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', type=int, default=14949545)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--compare', metavar='BYTE_FILE', help='compare the four ordinary clock tables')
    args = parser.parse_args()
    if args.check or args.compare:
        checks(args.compare)
    elif args.target < 5 or args.target % 12 != 5:
        parser.error('target must be a positive checkpoint congruent to 5 modulo 12')
    else:
        print(json.dumps(first_six(args.target), indent=2))


if __name__ == '__main__':
    main()
