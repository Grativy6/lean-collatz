"""Independent checks for the cycle bounds, using only exact Python integers.

The logarithm comparison uses rational series bounds, independently of
Lean's integer squaring intervals. No logarithm is evaluated as a float.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd
import json


@lru_cache(maxsize=None)
def log_interval(a, b=1, terms=80):
    """For x=a/b >= 1, log(x) lies between the rational endpoints."""
    assert a >= b > 0
    z = Fraction(a-b, a+b)
    current, acc = z, Fraction(0)
    for j in range(terms):
        acc += 2*current / (2*j+1)
        current *= z*z
    return acc, acc + 2*current / ((2*terms+1)*(1-z*z))


def band(a, b, close, upper):
    # Both endpoint tests are one-sided. The determinant is exactly one.
    p, s = close
    u, v = upper
    l2, h2 = log_interval(2)
    l3, _ = log_interval(3)
    _, hg = log_interval(a, b)
    assert s*u-p*v == 1
    assert p*h2 < s*l3 and v*hg < u*l2
    return [p+u, s+v]


def cover(floor, correction, limit):
    """Ordinary integer intervals, re-centered independently of the ray checker.

    At each leaf the surviving starts have one residue modulo 2^t and
    satisfy all the lower bounds obtained by avoiding the floor so far.
    The affine equation is 2^t * y = 3^u * x + offset.
    """
    extra, divisor = correction
    den = divisor*floor
    num = 3*den + extra
    todo = [(0, 0, 0, floor+1)]
    widths = Counter()
    while todo:
        t, u, offset, lower = todo.pop()
        power, gain = 1 << t, 3**u
        # Propagate the exact lower bound, then take the first integer in this class.
        lower = max(lower, (power*(floor+1)-offset+gain-1)//gain)
        first = lower + ((-offset - gain*lower)*pow(gain, -1, power)) % power
        current, rem = divmod(gain*first+offset, power)
        assert rem == 0 and current > floor
        if t and den**u*(gain*first + offset) <= num**u*first:
            assert den**u*gain <= num**u
            widths[t] += 1
            continue
        assert t < limit, ("cover incomplete", t, u)
        todo.extend(((t+1, u, offset, first), (t+1, u+1, 3*offset+power, first)))
    assert sum(count * (1 << (limit-depth)) for depth, count in widths.items()) == 1 << limit
    return dict(floor=floor, correction=correction, leaves=sum(widths.values()),
                deepest=max(widths), nodes=2*sum(widths.values())-1)


def main():
    if not __debug__:
        raise SystemExit("Run without -O so the independent checks execute.")
    floor, external = 4_478_976, 2**71
    sweep = (4*external)//3
    lower, upper = (103768467013, 65470613321), (10439860591, 6586818670)
    pair = tuple(band(3*external+1, external, lower, upper))
    assert pair == (114208327604, 72057431991)
    full = band(3*sweep*10000+7223, sweep*10000, lower, pair)
    assert full == [217976794617, 137528045312]
    verified = band(3*floor*25+17, 25*floor, (1054, 665), (14187, 8951))
    assert verified == [15241, 9616]
    next_upper = (pair[0]+upper[0], pair[1]+upper[1])
    assert pair[0]+next_upper[0] > full[0] and gcd(*pair) == 1
    # This second pair of neighbours leaves no reduced fraction between
    # the exceptional pair and the naive top endpoint at a smaller numerator.
    assert pair[1]*next_upper[0] - pair[0]*next_upper[1] == 1
    p, s = pair
    l2, h2 = log_interval(2)
    l3, h3 = log_interval(3)
    assert p*h2 < s*log_interval(3*external+1, external)[0]
    assert next_upper[1]*log_interval(3*external+1, external)[1] < next_upper[0]*l2
    min_lo, min_hi = log_interval(external+1, external)
    turns = 13012221340
    assert p*l2 > s*h3+(turns-1)*min_hi
    assert p*h2 < s*l3+turns*min_lo
    rows = [1]
    for i in range(1,69):
        rows = [left+right if upper[1]*i < upper[0]*j else 0
                for j, (left,right) in enumerate(zip(rows+[0],[0]+rows))]
    assert sum(rows) == 364249198012174112
    assert 6400*sum(rows) < external and sweep-external < 3*2**68
    example = external+1055
    y, count = example, 0
    for i in range(1,111):
        count += y & 1
        y = y//2 if y%2 == 0 else (3*y+1)//2
        if i <= 68:
            assert upper[1]*i < upper[0]*count
        if i < 110:
            assert y >= example
    assert example%12 == 7 and example <= sweep and y == 1517737779670061234621 < example
    print(json.dumps(dict(
        checked_covers=[cover(floor,(17,25),22), cover(sweep,(7223,10000),72)],
        verified_period_lower=dict(shortcuts=verified[0], odd_updates=verified[1],
                                   ordinary=sum(verified)),
        conditional_on_2_pow_71=dict(shortcut_target=full[0], exception_only=pair,
            minimum_turns_if_exception=turns, candidate_address_upper_bound=sum(rows)),
        gate_control=dict(start=example, first_drop=110, value=y)), indent=2))


if __name__ == "__main__":
    main()
