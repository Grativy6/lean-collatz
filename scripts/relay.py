"""Rebuild the proposed row assignments from reusable words.
Words are search hints only. Each successful hint will be checked again
on its full arithmetic progression by Mixed.Jump.sound.
"""
from pathlib import Path

WORDS = Path(__file__).with_name('relay_words.txt')


def route(r, b, d, word):
    # Original n + m*q and visited v + s*q. Asking for one more
    # ternary digit refines both lines while keeping q nonnegative.
    m = s = 1 << b
    n = v = r
    e = 0
    for ch in word:
        if ch == "U":
            if s % 2:
                return
            if v % 2:
                v, s = 3*v + 1, 3*s
            v //= 2
            s //= 2
        elif ch == "E":
            s *= 2
            v *= 2
        elif ch in ("O", "J"):
            target = 2 if ch == "O" else 1
            if s % 3 != 0:
                if e == d:
                    return
                digit = (target - v) * s % 3
                v += s*digit
                n += m*digit
                s *= 3
                m *= 3
                e += 1
            if v % 3 != target:
                return
            if ch == "O":
                v = (2*v-1)//3
                s = 2*(s//3)
            else:
                # x = 3p+1. Either p is the smaller partner now
                # or x is odd and the next ordinary value is 3x+1.
                if not (4 <= v < 3*n+1 and s <= 3*m):
                    return
                v, s = 3*v + 1, 3*s
        elif ch == "T":
            if not (2 <= v < 2*n and s <= 2*m):
                return
            v, s = 3*v + 2, 3*s
        else:
            raise ValueError(ch)
    if 0 < v < n and s <= m:
        return (e, n % (3**e), word)


def add_relays(b, d, rows, trits, slots, groups, file=WORDS):
    words = sorted(file.read_text().splitlines(), key=lambda z: (len(z), z))
    old = sum(map(len, slots.values()))
    for r in rows:
        candidates = [rule for word in words if (rule := route(r, b, d, word))]
        for rule in sorted(candidates, key=lambda p: p[0]):
            e, tag, _ = rule
            hits = trits.intersection(range(tag, 3**d, 3**e))
            if hits - slots[r]:
                if not e:
                    groups[r].clear()
                groups[r].append(rule)
                slots[r].update(hits)
    return sum(map(len, slots.values())) - old
