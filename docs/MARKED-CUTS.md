# The marks carried by a cut

**Status:** preliminary mathematical derivations, independently replayable finite checks, no Lean verification yet. The universal convergence claim remains open. The names below are descriptive, not priority claims.

## 1. Exact marked history

Fix a positive odd multiplier a, a positive odd start n₀, and a nonempty word of positive cut counts k₀,…,kₜ₋₁. Put Kⱼ = Σᵢ<ⱼ kᵢ and K = Kₜ. In a genuine odd-to-odd orbit, a nⱼ + 1 = 2^{kⱼ} nⱼ₊₁ with nⱼ₊₁ odd. The lifted coordinate Wⱼ = 2^{Kⱼ}nⱼ satisfies

    Wⱼ₊₁ = a Wⱼ + 2^{Kⱼ}.

Consequently

    Pₜ(a,n₀) = aᵗ n₀ + Sₜ(a),
    Sₜ(a) = Σⱼ₌₀^{t−1} a^{t−1−j} 2^{Kⱼ},
    2^K nₜ = Pₜ(a,n₀).

For a prescribed word (not necessarily realized), the final expression is a rational number with a power-of-two denominator. The word is genuine exactly when Pₜ ≡ 2^K (mod 2^{K+1}). Necessity follows from oddness. For sufficiency, use Pⱼ₊₁ = a Pⱼ + 2^{Kⱼ} backward. If v₂(Pⱼ₊₁)=Kⱼ₊₁>Kⱼ, then Pⱼ=(Pⱼ₊₁−2^{Kⱼ})/a has v₂(Pⱼ)=Kⱼ. Since a and n₀ are positive, every intermediate quotient is positive and odd, and each proposed cut is exact.

## 2. Multiplier preservation

**Proposition.** For fixed positive odd n₀ and a genuine cut word of total K under a positive odd multiplier a, another positive odd multiplier c realizes the same ordered word iff c ≡ a (mod 2^{K+1}).

**Proof.** Regard Pₜ as a polynomial in the multiplier. Its two leading coefficients n₀ and 1 are odd; all remaining coefficients are even (since Kⱼ≥1 for j≥1). For distinct odd a,c, the divided difference (Pₜ(a)−Pₜ(c))/(a−c) is an integer congruent to t+(t−1) ≡ 1 mod 2, by the difference-of-powers formula. Hence v₂(Pₜ(a)−Pₜ(c))=v₂(a−c). Equality of the prescribed endpoint residue modulo 2^{K+1} is equivalent to the stated multiplier congruence. Apply the backward argument from §1. The case a=c is immediate. □

This is a finite-word assertion. The matching large multiplier may have a very different endpoint. In the 21859 specimen, the genuine a=3 word has 57 odd transitions and 105 cuts. The first positive alternate multiplier in its class is 3+2^{106}; it realizes the same word but does not reach 1 at that endpoint. The Python receipt gives its digit count.

## 3. Finite repetition budgets

Fix a nonempty word w, let A=a^t, Q=2^K, S=Sₜ(a), and define F(x)=(Ax+S)/Q, D(x)=(Q−A)x−S. Direct algebra gives

    Q D(F(x)) = A D(x),
    D(F^r(x)) = (A/Q)^r D(x).

For an odd positive start x and nonzero defect D(x), exactly r consecutive copies of the word are *possible as a prefix* iff v₂(D(x)) ≥ rK+1. Indeed Q−A is odd and S is odd; F^r(x) is a dyadic rational and is odd integral iff its defect is even integral. This equivalence follows by clearing its power-of-two denominator, using the odd coefficient Q−A. The endpoint criterion in §1 then recovers all intervening cuts of the repeated word. For r=0 there is no cut condition and the initial defect is even. Thus the maximum number of consecutive complete copies is floor((v₂(D(x))−1)/K). If D(x)=0, then F(x)=x, and §1 validates the word; it repeats forever in a cycle.

For ordinary Collatz and the one-cut word, D(x)=−x−1. Its maximum run length is v₂(x+1)−1. A positive integer cannot sustain this word indefinitely. Any eventually periodic infinite cut history from a positive integer likewise forces an integer cycle. This does not exclude all nontrivial cycles.

## 4. A local budget is not a global budget

For positive even r, choose x=(2^{r+3}−5)/3. It is a positive odd integer with x≡1 (mod 4). Its first exact cut count is two because 3x+1=4(2^{r+1}−1). The next odd state 2^{r+1}−1 has one-cut budget r, compared with zero at x. Replenishment is unbounded over this family. There is no justification for summing local budgets as though no new budget were created.

A separate obstruction to a proposed infinite history: from nⱼ₊₁+1 ≤ (3/2)(nⱼ+1), a one-cut run of length L beginning at transition j needs

    L+1 ≤ log₂(n₀+1) + j log₂(3/2).

The word with one-cut runs of lengths 1,2,4,8,… separated by single two-cut steps violates this inequality eventually, since the ratio L/j tends to 1 and log₂(3/2)<1. It is therefore impossible from a fixed positive integer despite its low average cut count.

## 5. Reconstructing the starting point

For a fixed odd multiplier a and any prescribed finite word, §1 gives a unique starting residue class:

    n₀ ≡ (2^K−Sₜ(a)) (a^t)^{-1} (mod 2^{K+1}).

The inverse exists because a is odd. The residue is odd, since S is odd and K≥1. Every such residue class contains infinitely many positive odd integers. So no finite word of positive cuts is globally forbidden.

Successive prefix residues are nested. Their least positive representatives are nondecreasing; if bounded, they are eventually constant, giving a single positive odd starting integer realizing the infinite word. Conversely the true word of any positive odd start gives bounded representatives, eventually equal to that start. The infinite 2-adic sum follows by reversing the marked recurrence:

    n₀ = −Σⱼ≥0 2^{Kⱼ}/a^{j+1}    (in Z₂).

For ordinary Collatz, the constant-one cut word corresponds to −1, and the constant-two word to 1. The latter evaluation is 2-adic; the ordinary real series diverges.

The universal conjecture is equivalent to showing that every infinite cut word with bounded positive representatives eventually becomes the constant-two tail. This is a change of coordinates, not a proof of termination. Infinite nonperiodic strings can be generated by finite programs, so a count of marks alone is not an information-overflow proof.

## 6. A restriction on a counterexample

If ordinary Collatz is false, let m be the least positive counterexample. It is odd and greater than 1. Every iterate is at least m, since any smaller positive integer reaches 1. Thus nₜ ≤ m(3+1/m)^t/2^{Kₜ}, giving Kₜ/t ≤ log₂(3+1/m) for t≥1. If the orbit never repeats, its positive integer states tend to infinity (only finitely many integers below any bound). The exact logarithmic identity

    log₂(nₜ/n₀) = t log₂ 3 − Kₜ + Σⱼ<t log₂(1+1/(3nⱼ))

then gives limsup Kₜ/t ≤ log₂3 for an escaping trajectory, since the mean additive term tends to zero and log₂(nₜ/n₀) is eventually nonnegative. An aperiodic escaping history would have to satisfy all these restrictions while encoding a finite positive integer. That is not yet a contradiction.

## 7. The open bridge

Find an invariant, information-cost bound, or entirely different argument forcing descent for every positive n>1. Strong induction on n gives the canonical ordinary Collatz statement from that premise. The finite cut-history results, complex frozen-word endpoint polynomial, and statistical drift do not by themselves establish it. No relationship to P=NP is asserted.
