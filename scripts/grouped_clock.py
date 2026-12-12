"""Read one exact Collatz clock grouping. Python 3, no extra packages.

python3 -B scripts/grouped_clock.py
python3 -B scripts/grouped_clock.py --arrival 20
python3 -B scripts/grouped_clock.py --odd 31
python3 -B scripts/grouped_clock.py --read 8951392769757825823965 1 9
python3 -B scripts/grouped_clock.py --check
"""
import argparse
from collections import Counter
import json

from exit_reader import ordinary, origin, require, split


def jump(n):
    if n < 0:
        raise ValueError("A nonnegative integer is required")
    e, u = split(n+1, 2)
    z = 3**e * u
    extra = int(z % 4 == 3)
    return (z * 3**extra - 1)//4, 2*e + extra + 2


def sources(w):
    """All natural inputs of jump at w, ordered by ordinary duration."""
    if w < 0:
        raise ValueError("A nonnegative destination is required")
    r, v = split(4*w+1, 3)
    return [(2**(i//2) * 3**(r-(i+1)//2) * v - 1, i+2) for i in range(2*r+1)]


def minimum(w, unit=False):
    """Return None when the fibre has no sender prime to three."""
    r, v = split(4*w+1, 3)
    lo = 2**max(r-1, 0)*v - 1
    if not unit or lo % 3:
        return lo
    if not r:
        return None
    return 2*v-1 if r == 1 else 3*2**(r-2)*v-1


def arrival(w):
    rows = sources(w)
    for n, t in rows:
        require(jump(n) == (w, t) and ordinary(n, t) == w, (n, w, t))
    return dict(destination=w, senders=len(rows), sender_bits=(len(rows)-1).bit_length(),
                least=minimum(w), least_prime_to_three=minimum(w, True),
                by_ordinary_duration=[dict(steps=d, start=s) for s, d in rows])


def pair(y):
    if y < 1 or y % 2 == 0:
        raise ValueError("Choose a positive odd starting number")
    x = 2*(3*y+1)
    w, total = jump(y)
    a, first = jump(x)
    b, last = jump(a)
    require((first, first+last, b) == (2, total, w), "grouped clocks disagree")
    require(ordinary(x, 1) == ordinary(y, 1), "first ordinary step")
    row = [y]
    for _ in range(total):
        row.append(ordinary(row[-1], 1))
    require(row[first] == a and row[-1] == w, "ordinary replay")
    return dict(starts=[y, x], first_meeting=dict(step=1, value=row[1]),
                first_common_grouped_sample=dict(step=total, value=w),
                sample_times=[[0, total], [0, first, total]],
                common_tail_from_step_one=row[1:])


def lower_companion(q):
    n, r = origin(q)
    require(q % 1024 == 103 and r == 8, "outside the tested family")
    a = q//1024
    w, spent = n, 0
    for _ in range(5):
        w, t = jump(w)
        spent += t
    y = minimum(w, True)
    require((w, y, spent) == (729*a+74, 432*a+43, 36), "wrong fifth reading")
    require(y < n and ordinary(n, 36) == ordinary(y, 7) == w, "smaller companion")
    require(all(ordinary(n, i) >= n for i in range(37)), "earlier ordinary dip")
    return dict(start=n, fifth=w, companion=y, clocks=[36, 7])


def read(w, direction, depth, *, frontier=False):
    """Return the least offered witness within the stated inverse depth."""
    from wide_reader import pair as endpoints, parents

    if min(w, depth) < 0 or direction not in (0, 1):
        raise ValueError("Use a nonnegative destination and depth, with side 0 or 1")
    rows = [(w, 0, "")]
    winner = None
    visited = 0
    for d in range(depth+1):
        if not rows:
            break
        for q, time, word in rows:
            original_side = (direction + d) % 2
            anchor = endpoints(q)[original_side]
            require(ordinary(anchor, time) == endpoints(w)[direction], (q, word, time))
            aim = jump(anchor)[0] if original_side else 27*q+20
            offer = minimum(aim, True)
            require(offer is not None and offer % 3 and jump(offer)[0] == aim, (q, aim))
            require(ordinary(anchor, jump(anchor)[1] if original_side else 2) == aim,
                    ("disconnected offer", q, aim))
            row = (offer, d, q, time, word, original_side)
            if winner is None or row < winner:
                winner = row
            visited += 1
        if d < depth:
            rows = [(q, dt+t, char+rest) for end, t, rest in rows
                    for q, dt, char in parents(end)]
    val, depth_used, parent, time, letters, start_side = winner
    output = dict(destination=w, side=direction, search_depth=depth, visited=visited,
                  minimum_offer=val, via=parent, origin_side=start_side,
                  swaps=depth_used, ordinary_steps=time, word=letters)
    if frontier:
        # A child exists precisely when this level has a valid incoming edge.
        output["exhausted"] = not any(next(parents(p), None) for p, _, _ in rows)
    return output


def check(limit=65537):
    # No input of w can exceed 4w. Check the complete fibres up to limit.
    table = [[] for _ in range(limit+1)]
    for x in range(4*limit+1):
        w, t = jump(x)
        require(ordinary(x, t) == w and x <= 4*w, ("forward", x, w, t))
        if w <= limit:
            table[w].append((x, t))
    for w, rows in enumerate(table):
        require(sorted(sources(w)) == rows, ("inverse", w))
        require(minimum(w) == rows[0][0], ("minimum", w))
        require(minimum(w, True) == next((v for v, _ in rows if v % 3), None),
                ("unit price", w))
        if len(rows) > 1:
            require(rows[0][1] == len(rows), ("clock", w))
    for i in range(1, 1025):
        pair(2**i-1)
    base = 72098311971369328992762254439
    for k in range(100):
        lower_companion(base+2**80*3**16*k)
    w = 8951392769757825823965
    reverse = read(w, 1, 9)
    require(reverse["minimum_offer"] < origin(base)[0], "receiver must improve both senders")
    for q in range(96):
        for side in (0, 1):
            shallow = read(q, side, 0)
            deep = read(q, side, 3)
            require(deep["minimum_offer"] <= shallow["minimum_offer"], ("minimum grew", q, side))
    samples = [read(188025603, 0, d)["minimum_offer"] for d in range(4)]
    require(samples == [594253759, 352150375, 231607039, 137248615], ("history", samples))
    return dict(deeper=samples, receiver=reverse, last_input=4*limit, last_destination=limit,
                fibre_size_counts=dict(sorted(Counter(map(len, table)).items())),
                odd_pairs=1024, lower_rows=100, example=lower_companion(base))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--odd", type=int, help="Compare this odd input with twice its first output")
    group.add_argument("--arrival", type=int, help="Recover all senders of a grouped reading")
    group.add_argument("--read", type=int, nargs=3, metavar=("DEST", "SIDE", "DEPTH"),
                       help="Read backward from the left (0) or right (1) side of a swap")
    group.add_argument("--check", action="store_true", help="Run the finite cross-checks")
    a = cli.parse_args()
    if a.check:
        answer = check()
    elif a.read is not None:
        try:
            answer = read(*a.read)
        except ValueError as exc:
            cli.error(str(exc))
    elif a.arrival is not None:
        if a.arrival < 0:
            cli.error("--arrival must be nonnegative")
        answer = arrival(a.arrival)
    elif a.odd is not None:
        if a.odd < 1 or a.odd % 2 == 0:
            cli.error("--odd must be a positive odd number")
        answer = pair(a.odd)
    else:
        answer = dict(ordinary_and_grouped=pair(7), reverse=arrival(20))
    print(json.dumps(answer, indent=2))


if __name__ == "__main__":
    main()
