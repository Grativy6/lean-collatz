"""Construct an exact-price prefix of 236201 + 4478976*k.

With Python 3.10+ run python3 scripts/linear_window.py 10 for the worked
Lean example. The direct arithmetic checks two actual paths. The Lean
certificate also excludes every cheaper path through the chosen time.
"""

import argparse

from check_reverse import step, travel


def balanced(halvings):
    lo, hi = 0, 2 * halvings
    while lo < hi:
        mid = (lo + hi) // 2
        if 3**(mid + 1) >= 2**(mid + halvings + 1):
            hi = mid
        else:
            lo = mid + 1
    assert 2 * 2**(lo + halvings) <= 3**(lo + 1) < 3 * 2**(lo + halvings)
    return lo


def build_tail(price):
    # Start with two seven-cuts, then allow either nonzero ternary
    # residue while growing the tail. The last lift selects residue two.
    marks = [7, 7]
    m = 1835
    for size in range(3, price + 1):
        mark = ({1: 5, 2: 4, 4: 3, 5: 2, 7: 3, 8: 2}[m % 9]
                if size < price else
                next(k for k in range(2, 8) if (2**k * m + 1) % 9 == 6))
        m, rem = divmod(2**mark * m + 1, 3)
        assert rem == 0 and m % 3
        marks.append(mark)
    assert m % 3 == 2
    return marks[::-1], m


def replay_marks(start, marks):
    value = start
    for mark in marks:
        assert value % 2 == 1
        value = step(value)
        for _ in range(mark):
            assert value % 2 == 0
            value = step(value)
    assert value % 2 == 1
    return value


def generate(price):
    if price < 10:
        raise ValueError("This construction starts at price 10.")
    marks, m = build_tail(price)
    cuts = sum(marks)
    assert 2 * price + 5 <= cuts <= 4 * price - 3
    assert 3**price * (m + 1) <= 2 ** (cuts + 1)
    rise = balanced(cuts + 1 - price) - 9
    assert rise >= max(8, price - 10)

    # Require z + m divisible by 2^(cuts+1), where z + 1 = 2 * 3^rise * v.
    # The resulting residue of v is odd. Then x+1 = 5+81q = 2^(rise+1) * v.
    binary = 2**cuts
    v = (-(m - 1) // 2 * pow(3**rise, -1, binary)) % binary
    assert v % 2 == 1
    period = 2 ** (rise + 1) * binary
    ternary = 3 ** (price - 6)
    q = ternary * (((2 ** (rise + 1) * v - 5) * pow(81 * ternary, -1, period)) % period)
    if q % (3 * ternary) == 0:
        q += ternary * period
    assert q % ternary == 0 and q % (3 * ternary) != 0
    n = 5 + 108 * q
    k, remainder = divmod(n - 236201, 4478976)
    assert q > 0 and remainder == 0 and k >= 0

    x = step(step(step(n)))
    assert x == 4 + 81 * q
    z = replay_marks(x, [1] * rise)
    y = replay_marks(z, marks)
    assert 2**cuts * (y + 1) == 3**price * (z + m)
    time = 3 + 2 * rise + price + cuts
    assert time < 16 * price and y > n
    budget = price - 10
    assert 3 ** (budget + 1) * (n + 1) < 2 ** (budget + 1) * (y + 1)
    assert 2**budget * (y + 1) <= 3 ** (budget + 1) * n

    h, remainder = divmod(y + 1, 3**price)
    assert remainder == 0 and h % 3
    b = 2 ** (price - 1) * h
    first_mark = 3 if b % 3 == 1 else 5
    p, remainder = divmod(2**first_mark * (3 * b - 1) - 1, 3)
    assert remainder == 0 and p % 12 == 5 and 0 < p < n
    companion_marks = [first_mark] + [1] * (price - 1)
    assert replay_marks(p, companion_marks) == y
    companion_time = len(companion_marks) + sum(companion_marks)
    assert travel(n, time) == (y, 1 + rise + price)
    assert travel(p, companion_time) == (y, price)
    return dict(price=price, rise=rise, marks=marks, forward=time, companion=companion_time,
                q=q, k=k, n=n, p=p, endpoint=y)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the integer checks execute.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("price", type=int, nargs="?", default=10)
    args = parser.parse_args()
    if args.price < 10:
        parser.error("The price must be at least 10.")
    for name, value in generate(args.price).items():
        if isinstance(value, int) and value.bit_length() > 2000:
            value = hex(value)
        print(f"{name} = {value}")
