"""Which target clock is first with twelve extra odd updates?

Use --target for an actual checkpoint or --remainder for the
target modulo 3**13. The four cuts use ordinary ticks 0 to 3.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json
from allowance import walk
from check_handoffs import checked_covers, old_addresses
from whole_addresses import REMOVED

SIZE = 3**12
MODULUS = 3*SIZE


def column(n):
    return ((n-5)//12) % SIZE


def representatives(z):
    """Represent the two checkpoint lifts of one ternary reading."""
    if not 0 <= z < MODULUS or z%3 != 2:
        raise ValueError("a checkpoint reading is 2 modulo 3 and below 1594323")
    a = next(z+i*MODULUS for i in range(4) if (z+i*MODULUS)%12 == 5)
    return [a, a+4*3**14]


def visit(n, i):
    """An ordinary inverse search. A successful path from p<n has
    visitor time below i+3*odd, even if no time limit was supplied.
    """
    y, start_cost = walk(n,i)
    cap = start_cost+12
    stack = [(y,0,0)]
    while stack:
        x, j, used = stack.pop()
        left = cap-used
        if x%3 == 0 or j >= i+3*cap or x*2**left >= 2*n*3**left:
            continue
        if x < n and x%12 == 5:
            assert walk(x,j) == (y,used)
            return dict(target=n, original_tick=i, visitor=x, visitor_tick=j,
                        common_value=y, original_odd=start_cost, visitor_odd=used)
        stack.append((2*x,j+1,used))
        if left and x%6 == 4:
            stack.append((x//3,j+1,used+1))
    return None


def read(n):
    if n < 5 or n%12 != 5:
        raise ValueError("use a positive target congruent to 5 modulo 12")
    for i in range(4):
        entry = visit(n,i)
        if entry is not None:
            return entry
    return dict(target=n, original_tick=None, excluded_through=3, extra_odd=12)


@lru_cache(maxsize=1)
def tables():
    """Enumerate forward visitor words, independently of the inverse tree.

    For s>=2, 5 mod 12 fixes the low two binary digits and the
    residue modulo three. Raising p by 3*2^s raises the endpoint
    by 3^(h+1). Solve for the low digits of q in n=5+12q.
    """
    # Code 4 means no qualifying visitor by the third tick.
    first = bytearray([4])*SIZE
    third = bytearray([4])*SIZE
    # In the optional fourth-tick extension, 5 means unresolved.
    fourth = bytearray([5])*SIZE

    def save(table, tick, prefix, stride):
        for i in range(prefix%stride, SIZE, stride):
            table[i] = min(table[i],tick)

    # At length zero the last odd inverse 4q+1 can itself be the mark.
    # At length one an odd mark maps to an even value 2 modulo three,
    # so it supplies none of the additional entrances.
    save(third, 3, 1, 3)
    for s in range(2,20):
        for p in range(5, 3*2**s, 12):
            x, h = p, 0
            for _ in range(s):
                h += x%2
                x = (3*x+1)//2 if x%2 else x//2
            if h <= 12 and 2**s < 3**h:
                for b, base, tick, dst in ((0,5,0,first), (4,85,1,first),
                                           (6,341,1,first), (0,4,3,third),
                                           (1,11,4,fourth), (5,181,4,fourth),
                                           (7,725,4,fourth), (7,739,4,fourth)):
                    if x%3 != base%3 or 2**(s+b) >= 3**h:
                        continue
                    q = ((x-base)//3) * pow(4*2**b,-1,3**h)
                    save(dst,tick,q,3**h)
            if h <= 11 and 2**s < 3**(h+1):
                # This inverse has already spent one odd move.
                q = (x-1)*pow(4,-1,3**(h+1))
                save(third,3,q,3**(h+1))
    return first, bytearray(map(min, zip(first, third))), fourth


def forward():
    """The original through-three tables, including code 4 for a miss."""
    return tables()[:2]


def cells():
    """One byte per n=5+12q, q increasing, on the full period."""
    odd, even = forward()
    return bytes((odd if q%2 else even)[q%SIZE] for q in range(2*SIZE))


def checks():
    initial = checked_covers(old_addresses())[0]
    live = initial - REMOVED
    profiles = []
    for data in forward():
        by_col = Counter()
        for q,i in enumerate(data):
            by_col[(5+12*q)%2187,i] += 1
        profiles.append(by_col)
    # Test every stored ten-bit population in both Lean tables.
    folder = Path(__file__).resolve().parents[1] / "CollatzMarks/MovingCut"
    for idx, name in enumerate(("First","Both")):
        text = (folder / (name+".lean")).read_text(encoding="utf8")
        packed = int(text.split(f"def packed{name} : ℕ := ")[1].split()[0],16)
        for k in range(729):
            x, slot = k, 0
            for _ in range(6):
                x, r = divmod(x,3)
                slot = 3*slot+r
            assert (packed >> (slot*10)) & 1023 == 729-profiles[idx][(5+12*k)%2187,4]
    counts = Counter()
    for n in live:
        bucket = profiles[int(n%8==5)]
        for i in (0,1,3,4):
            counts[i] += bucket[n%2187,i]
        assert bucket[n%2187,4] >= 138
    assert counts == {0:786567,1:1184,3:94488,4:31244791}
    print("Live first at 0, 1, 3, or later/unresolved", dict(sorted(counts.items())))
    print("Raw tick codes", sha256(cells()).hexdigest())
    for n,i in ((137,0),(802697,1),(6653,3),(19138529,None),(5,None)):
        assert read(n)["original_tick"]==i
    assert 6653%3**14 == 19138529%3**14
    for q in [*range(2000), 3**12, 2**137+17]:
        n = 5+12*q
        out = read(n)
        code = forward()[int(n%8==5)][column(n)]
        assert code == (4 if out["original_tick"] is None else out["original_tick"])
        assert bool(visit(n,1)) == bool(visit(n,2))
    print("Both packed tables and 2,002 ordinary comparisons passed.")


def main():
    cli = ArgumentParser(description=__doc__)
    opts = cli.add_mutually_exclusive_group()
    opts.add_argument("--target", type=int)
    opts.add_argument("--remainder", type=int)
    opts.add_argument("--check", action="store_true")
    args = cli.parse_args()
    if not __debug__:
        cli.error("enable assertions for replay")
    if args.check:
        checks()
        return
    try:
        if args.target is not None:
            output = read(args.target)
        else:
            z = 6653 if args.remainder is None else args.remainder
            both = [read(n) for n in representatives(z)]
            output = dict(modulus=MODULUS,remainder=z,answer="open" if
                          both[0]["original_tick"] != both[1]["original_tick"] else "same",
                          representatives=both)
        print(json.dumps(output,indent=2))
    except ValueError as err:
        cli.error(str(err))


if __name__ == "__main__":
    main()
