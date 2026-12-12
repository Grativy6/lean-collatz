"""Replay two exact-price examples of Reverse.exact_of_word using integers.

The Lean proof supplies the minimum over every smaller checkpoint. This
script constructs a witness and checks both ordinary trajectories for each
example without printing the six-figure binary expansions.
"""

from hashlib import sha256


def step(x):
    return 3*x + 1 if x & 1 else x >> 1


def travel(x, time):
    odds = 0
    for _ in range(time):
        odds += x & 1
        x = step(x)
    return x, odds


def example(cost):
    # The checked examples are deliberately small in cost. The interval
    # length grows exponentially with this parameter.
    L = cost - 10
    r = L + 9
    J = 2 * 3**r + 1
    lo, hi = 0, 2 * J
    while lo < hi:
        mid = (lo + hi) // 2
        if 3**(mid + 1) >= 2**(mid + J + 1):
            hi = mid
        else:
            lo = mid + 1
    s = lo
    assert J <= s and 2 * 2**(s+J) <= 3**(s+1) < 3 * 2**(s+J)
    R = s + L

    # x + 1 = 2^(R+1) v fixes the R initial marks at one. Choose v
    # so that (3^(R+1) v - 1) / 2^(J-1) is odd, fixing the final mark.
    v0 = ((1 + 2**(J-1)) * pow(3**(R+1), -1, 2**J)) % 2**J
    M = 3**(5*L+51)
    P = 2**(R+J+1)
    q = M * (((2**(R+1)*v0 - 5) * pow(81*M, -1, P)) % P)
    n = 5 + 108*q
    assert q > 0 and q % M == 0 and n % 4478976 == 236201
    x = 4 + 81*q
    assert travel(n, 3) == (x, 1)
    v, rem = divmod(x+1, 2**(R+1))
    assert rem == 0 and v & 1
    z = 2*3**R*v - 1
    y, rem = divmod(3*z+1, 2**J)
    assert rem == 0 and y & 1 and n < y
    assert 3**(L+1)*(n+1) < 2**(L+1)*(y+1)
    assert 2**L*(y+1) <= 3**(L+1)*n
    i = 3 + 2*R + 1 + J
    assert travel(n, i) == (y, R+2)

    # Undo r one-cuts and a first mark of three or five.
    u, rem = divmod(y+1, 2*3**(r+1))
    assert rem == 0 and u > 0 and u % 3 != 0
    b = 2**(r+1)*u
    first = 3 if b % 3 == 1 else 5
    p, rem = divmod(2**first*(3*b-1)-1, 3)
    assert rem == 0 and 0 < p < n and p % 12 == 5
    j = first + 2*r + 1
    assert travel(p, j) == (y, cost)
    digest = sha256(n.to_bytes((n.bit_length()+7)//8, "big")).hexdigest()
    print(f"C={cost}  n_bits={n.bit_length()}  i={i}  j={j}  p_odds={cost}  n_sha256={digest}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Checks require Python assertions. Run without -O.")
    assert travel(236201, 42)[0] == travel(8417, 1)[0] == 25252
    assert travel(12411818153, 36) == (14153800361, 14)
    assert travel(23545540265, 38) == (40275188393, 15)
    for c in (10, 11):
        example(c)
