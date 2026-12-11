#!/usr/bin/env python3
"""Deterministic finite regression tests, not a proof of the conjecture."""
import json
from collections import Counter
from itertools import product


def v2(n):
    if n == 0:
        raise ValueError("v2(0) is not finite")
    n = abs(n)
    return (n & -n).bit_length() - 1


def odd_step(a, n):
    assert a > 0 and n > 0 and a % 2 and n % 2
    y = a * n + 1
    k = v2(y)
    return y >> k, k


def prefix(a, n, word):
    for j, k in enumerate(word):
        n, seen = odd_step(a, n)
        if k != seen:
            return j, n
    return len(word), n


def word_data(a, word):
    K = S = 0
    for k in word:
        S = a * S + 2**K
        K += k
    return a**len(word), 2**K, S, K


def representative(a, word):
    A, Q, S, _ = word_data(a, word)
    return ((Q-S) * pow(A, -1, 2*Q)) % (2*Q)


def trajectory(n, limit=10000):
    word = []
    peak = n
    while n != 1 and len(word) < limit:
        peak = max(peak, 3*n+1)
        n, k = odd_step(3, n)
        word.append(k)
    assert n == 1, "finite fixture did not finish within budget"
    return word, peak


def run():
    word, peak = trajectory(21859)
    t, K = len(word), sum(word)
    assert (t, K, peak) == (57, 105, 98368)
    assert prefix(3, 21859, word) == (t, 1)
    # Check every actual prefix's residue; do not guess intermediate values.
    reps = [representative(3, word[:j]) for j in range(1, t+1)]
    assert reps == sorted(reps) and reps[-1] == 21859
    alternative = 3 + 2**(K+1)
    matched, endpoint = prefix(alternative, 21859, word)
    assert matched == t and endpoint != 1
    assert prefix(3 + 2**K, 21859, word)[0] < t

    finite_words = 0
    start_checks = 0
    multiplier_checks = 0
    recurrence_checks = 0
    for a in (1, 3, 5, 7):
        for length in range(1, 5):
            for w in product(range(1, 5), repeat=length):
                A, Q, S, k_total = word_data(a, w)
                r = representative(a, w)
                assert 0 < r < 2*Q and r % 2
                finite_words += 1
                for i in range(3):
                    n = r + 2*Q*i
                    m, endpoint = prefix(a, n, w)
                    assert m == len(w)
                    start_checks += 1
                    assert Q*endpoint == A*n+S
                    recurrence_checks += 1
                    for c in (a+Q, a+2*Q, a+4*Q):
                        assert (prefix(c,n,w)[0] == len(w)) == ((c-a) % (2*Q) == 0)
                        multiplier_checks += 1
                # Odd neighboring residue differs in its final constrained bit.
                assert prefix(a, (r+Q)%(2*Q), w)[0] < len(w)
                start_checks += 1

    repeats = 0
    cycles = 0
    for a in (1,3,5,7):
        for length in range(1,4):
            for w in product(range(1,4), repeat=length):
                A,Q,S,Kw = word_data(a,w)
                for n in range(1,128,2):
                    D=(Q-A)*n-S
                    if D == 0:
                        assert prefix(a,n,w*5) == (5*len(w), n)
                        cycles += 1
                    else:
                        r = (v2(D)-1)//Kw
                        assert prefix(a,n,w*r)[0] == len(w)*r
                        assert prefix(a,n,w*(r+1))[0] < len(w)*(r+1)
                    repeats += 1

    replenishments=[]
    for r in range(2,102,2):
        x=(2**(r+3)-5)//3
        assert (2**(r+3)-5)%3 == 0
        y,k=odd_step(3,x)
        assert k==2 and y==2**(r+1)-1 and v2(x+1)-1==0 and v2(y+1)-1==r
        replenishments.append(r)

    return {
        "status": "FINITE_PYTHON_PREFLIGHT_PASS",
        "scope": "Exact integer arithmetic; finite fixtures only; no Lean executed",
        "specimen": {"start":21859,"odd_transitions":t,"total_cuts":K,"ordinary_steps":t+K,
                     "peak":peak,"marks":word,"mark_frequencies":dict(sorted(Counter(word).items())),
                     "prefix_representatives":reps,"first_prefix_recovering_start":reps.index(21859)+1,
                     "matching_alternate_multiplier":str(alternative),
                     "alternate_endpoint_digits":len(str(prefix(alternative,21859,word)[1]))},
        "checks":{"word_multiplier_pairs":finite_words,"starting_residue_checks":start_checks,
                  "endpoint_identity_checks":recurrence_checks,"multiplier_boundary_checks":multiplier_checks,
                  "repetition_checks":repeats,"zero_defect_cases":cycles,"replenishment_checks":len(replenishments)},
        "bounds":{"word_multipliers":[1,3,5,7],"word_lengths":[1,4],"cut_counts":[1,4],
                  "positive_representatives_per_class":3,"repetition_multipliers":[1,3,5,7],
                  "repetition_word_lengths":[1,3],"repetition_cut_counts":[1,3],"repetition_starts":"odd 1..127",
                  "replenishment_r":"even 2..100"},
        "unresolved":"Universal convergence, Lean compilation, literature priority"
    }

if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
