"""Read direct checkpoint visitors using forward parity representatives.

The target n must be 5 modulo 12. A positive answer produces an
ordinary witness. Exclusions at cost twelve use Across.Three.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json

from check_handoffs import at, checked_covers, old_addresses
from whole_addresses import REMOVED

TRITS = 3**12
COLS = 3**6


@lru_cache(maxsize=1)
def catalogue():
    """Walk forward on p mod 3*2^s. The affine shift keeps every
    parity used and multiplies the high part by 3^h instead of 2^s.
    A representative may end even. Its translated target is odd.
    """
    data = {}
    for s in range(2, 20):
        scale = 3*2**s
        for p in range(5, scale, 12):
            x, h = p, 0
            for _ in range(s):
                h += x%2
                x = (3*x+1)//2 if x%2 else x//2
            if h > 12 or x%3 != 2 or 2**s >= 3**h:
                continue
            assert 0 < p < x < 3**(h+1)
            key = h, x
            data[key] = min(data.get(key, (s, p)), (s, p))
    return data


def read(n):
    if n < 5 or n%12 != 5:
        raise ValueError("use a positive checkpoint congruent to 5 modulo 12")
    data = catalogue()
    for h in range(1, 13):
        multiple, r = divmod(n, 3**(h+1))
        pair = data.get((h, r))
        if pair is None:
            continue
        s, p = pair
        guest = p+3*2**s*multiple
        assert guest%12 == 5 and guest < n and at(guest, s+h) == n
        return dict(target=n, visitor=guest, odd=h, ticks=s+h)
    return dict(target=n, visitor=None, excluded_through_odd=12)


def costs():
    # Use the least odd cost among all overlapping certificates.
    out = bytearray(TRITS)
    for h, x in sorted(catalogue()):
        step = 3**h
        c = ((x-5)//3)*pow(4, -1, step)%step
        for k in range(c, TRITS, step):
            if not out[k]:
                out[k] = h
    return out


def counts(data):
    live = checked_covers(old_addresses())[0] - REMOVED
    widths = Counter(a%2187 for a in live)
    heights = Counter((5+12*k)%2187 for k, h in enumerate(data) if h)
    covered = sum(w*heights[r] for r,w in widths.items())
    touched = sum(w for r,w in widths.items() if heights[r])
    best = max(heights[r] for r in widths)
    return widths, heights, covered, touched, best


def checks():
    data = costs()
    widths, heights, covered, touched, best = counts(data)
    assert sum(widths.values()) == 44070 and len(widths) == 567
    assert touched == 21659 and covered == 786567
    assert best == 591 and [r for r in widths if heights[r] == best] == [137]
    assert widths[59] == 75 and heights[59] == 1 and widths[137] == 83
    assert sum(bool(h) for h in data) == 116970
    # Compare every digit of the kernel-checked packed integer.
    from pathlib import Path
    path = Path(__file__).resolve().parents[1] / "CollatzMarks/Across/Table.lean"
    packed = int(path.read_text(encoding="utf8").split("def packed : ℕ := ")[1].split()[0], 16)
    for k in range(COLS):
        t, index = k, 0
        for _ in range(6):
            t, digit = divmod(t, 3)
            index = index*3+digit
        assert (packed >> (10*index)) & 1023 == heights[(5+12*k)%2187]
    print("Forward minimum-cost bytes", sha256(data).hexdigest())
    print("All 729 packed counts agree. Cost histogram", sorted(Counter(data).items()))
    print("Covered", covered, "of", 44070*COLS, "refinements in", touched, "parents.")
    for q in (0, 1, 137, 2**137):
        target = 6325167101+6530347008*q
        assert read(target) == dict(target=target, visitor=6240032681+6442450944*q, odd=12, ticks=31)
    assert read(137) == dict(target=137, visitor=125, odd=7, ticks=18)
    assert at(41, 19) == 137 and at(40361, 33) == 61373 and at(958973, 35) == 2187137
    assert read(4312901)["ticks"] == 31
    assert read(61373)["visitor"] is None and read(2187137)["visitor"] is None
    print("The 31-step line and all three direct prices replayed at the twelve-odd boundary.")


def main():
    cli = ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--target", type=int)
    group.add_argument("--column", type=int)
    group.add_argument("--check", action="store_true")
    args = cli.parse_args()
    if not __debug__:
        cli.error("enable Python assertions for replay")
    if args.check:
        checks()
        return
    if args.target is not None:
        try:
            print(json.dumps(read(args.target), indent=2))
        except ValueError as error:
            cli.error(str(error))
        return
    r = 137 if args.column is None else args.column
    if not (0 <= r < 2187 and r%3 == 2):
        cli.error("a checkpoint column is below 2187 and 2 modulo 3")
    yes = sum(1 for k, h in enumerate(costs()) if h and (5+12*k)%2187 == r)
    print(json.dumps(dict(column=r, modulus=2187, budget=12, yes=yes, no=COLS-yes,
                          answer="open" if 0 < yes < COLS else "yes" if yes else "no"), indent=2))


if __name__ == "__main__":
    main()
