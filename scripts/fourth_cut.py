"""Read the fourth ordinary target step at allowance twelve."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from moving_cut import SIZE, column, read, tables, visit
from check_handoffs import old_addresses, checked_covers
from whole_addresses import REMOVED


def first_four(n):
    result = read(n)
    if result['original_tick'] is None:
        return visit(n, 4) or dict(target=n, original_tick=None,
                                   excluded_through=4, extra_odd=12)
    return result


def table(n):
    """Use the old union first. The extra odd entrances need n = 1 mod 8.
    A direct halving to a smaller checkpoint is possible at 77 mod 96.
    """
    if n < 5 or n % 12 != 5:
        raise ValueError("expected a positive checkpoint")
    first, third, fourth = tables()
    j = column(n)
    old = (first if n % 8 == 1 else third)[j]
    if old < 4:
        return old
    if n % 8 == 1:
        return fourth[j]
    return 4 if n % 96 == 77 else 5


def codes():
    """Two representatives per ternary reading for the binary split.
    The special 77 class is handled separately for every full input.
    """
    return bytes(table(5 + 12*q) for q in range(2*SIZE))


def check():
    first, third, fourth = tables()
    odd = [min(t if t < 4 else 5, f) for t, f in zip(first, fourth)]
    even = [t if t < 4 else 5 for t in third]
    populations = [{k: Counter(arm[k::729]) for k in range(729)} for arm in (odd,even)]
    changes = Counter((f < 4, b < 4, a < 5) for f, b, a in zip(first, third, odd))
    assert changes[(False, False, True)] == 4011
    assert changes[(False, True, True)] == 16847
    source = Path(__file__).resolve().parents[1] / 'CollatzMarks/Fourth/Pack.lean'
    pack = int(source.read_text(encoding='utf-8').split('def packed : ℕ := ')[1].split()[0],16)
    for k in range(729):
        x, slot = k, 0
        for _ in range(6):
            x, r = divmod(x,3)
            slot = 3*slot+r
        assert (pack >> (slot*10)) & 1023 == 729-populations[0][k][5]
    live = checked_covers(old_addresses())[0]-REMOVED
    counts = Counter()
    touched, most = 0, 0
    for n in live:
        assert n % 96 != 77
        row = populations[int(n % 8 == 5)][column(n) % 729]
        counts.update(row)
        most = max(most,729-row[5])
        touched += int(row[5] < 729)
    assert counts == {0:786567,1:1184,3:94488,4:648630,5:30596161}
    assert (touched,most) == (33663,607)
    for n in [5,77,137,6653,4495481,4504121,4507865,19138529,5+12*2**137]:
        tick = first_four(n)['original_tick']
        assert table(n) == (5 if tick is None else tick)
    print('First tick (5 means later or unresolved)', dict(sorted(counts.items())))
    print('Parents touched', touched, 'maximum refinements covered', most)
    print('Ternary records after removing 77 mod 96', dict(sorted(changes.items())))
    print('Representative bytes', sha256(codes()).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target',type=int,default=4495481)
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    if args.check:
        check()
    elif args.target < 5 or args.target % 12 != 5:
        parser.error('target must be a positive checkpoint congruent to 5 modulo 12')
    else:
        print(json.dumps(first_four(args.target),indent=2))


if __name__ == '__main__':
    main()
