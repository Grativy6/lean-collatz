import CollatzMarks.Route
import CollatzMarks.Returns
import CollatzMarks.Obstruction

/-! A direct proof of the 2-and-3-power case of K. M. Monks's progression
sufficiency theorem. Lifting a base-three digit uses the ordinary orbit
shared by an odd integer and four times that integer plus one. -/

namespace CollatzMarks

namespace Progression

/-- The offset of a block of `3^j` applications of the odd sibling map
`y ↦ 4y+1`. Tripling the block gives the next base-three digit. -/
private def offset : ℕ → ℕ
  | 0 => 1
  | j+1 =>
    let s := offset j
    3 * s * (1 + 3*s + 3*s^2)

private def turn (j y : ℕ) := y + (3*y+1) * offset j

private theorem turn_succ (j y : ℕ) : turn (j+1) y = turn j (turn j (turn j y)) := by
  simp only [turn, offset]
  ring

private theorem turn_scale (j y : ℕ) :
    3 * turn j y + 1 = 4^(3^j) * (3*y+1) := by
  induction j generalizing y with
  | zero => simp [turn, offset]; ring
  | succ j ih =>
    rw [turn_succ, ih, ih, ih, pow_succ 3 j, pow_mul]
    ring

private theorem offset_unit (j : ℕ) : ∃ u, offset j = 3^j * (3*u+1) := by
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨u, hu⟩ := ih
    let v := offset j + (offset j)^2
    refine ⟨3*u*v + u + v, ?_⟩
    change 3 * offset j * (1 + 3 * offset j + 3 * (offset j)^2) =
      3^(j+1) * (3*(3*u*v+u+v)+1)
    rw [show 1 + 3 * offset j + 3 * (offset j)^2 = 3*v+1 by dsimp [v]; ring, hu, pow_succ]
    ring

private theorem turn_digit (j y : ℕ) : ∃ u, turn j y = y + 3^j * (3*u+1) := by
  obtain ⟨v,hv⟩ := offset_unit j
  exact ⟨3*y*v+y+v, by unfold turn; rw [hv]; ring⟩

private theorem turn_meets {y : ℕ} (hy : y % 2 = 1) (j : ℕ) :
    Meet y (turn j y) ∧ (turn j y) % 2 = 1 := by
  induction j generalizing y with
  | zero =>
    rw [show turn 0 y = 4*y+1 by simp [turn, offset]; omega]
    exact ⟨meets_four_mul_add_one hy, by omega⟩
  | succ j ih =>
    obtain ⟨h0,ho⟩ := ih hy
    obtain ⟨h1,ho'⟩ := ih ho
    obtain ⟨h2,ho''⟩ := ih ho'
    rw [turn_succ]
    exact ⟨(h0.trans h1).trans h2, ho''⟩

private theorem lift_digit {m z r u : ℕ} (h : z ≡ r [MOD m])
    (hu : z / m + u ≡ r / m [MOD 3]) : z + m*u ≡ r [MOD m*3] := by
  have hv := Nat.mod_add_div z m
  change z % m = r % m at h
  calc
    z + m*u = r % m + m * (z / m + u) := by rw [Nat.mul_add]; omega
    _ ≡ r % m + m * (r / m) [MOD m*3] := (hu.mul_left' m).add_left _
    _ = r := Nat.mod_add_div r m

/-- The odd sibling moves can prescribe any finite number of ternary digits
without leaving the given ordinary Collatz component. Record the exact
power of four relating the two odd numerators. -/
theorem prescribe_digits {y : ℕ} (hy : y % 2 = 1) (r b : ℕ) :
    ∃ z ≥ y, z % 2 = 1 ∧ Meet y z ∧ z ≡ r [MOD 3^b] ∧ ∃ e : ℕ, 3*z+1 = 4^e * (3*y+1) := by
  induction b with
  | zero => exact ⟨y, le_rfl, hy, ⟨0,0,rfl⟩, by change y % 1 = r % 1; omega, 0, by simp⟩
  | succ j ih =>
    obtain ⟨z,hyz,ho,hm,hr,e,hscale⟩ := ih
    let m := 3^j
    have hmod : z ≡ r [MOD m] := hr
    obtain ⟨u, h1⟩ := turn_digit j z
    obtain ⟨v, h2⟩ := turn_digit j (turn j z)
    obtain ⟨hm1, ho1⟩ := turn_meets ho j
    obtain ⟨hm2, ho2⟩ := turn_meets ho1 j
    change turn j z = z + m*(3*u+1) at h1
    change turn j (turn j z) = turn j z + m*(3*v+1) at h2
    have h12 : turn j (turn j z) = z + m*((3*u+1)+(3*v+1)) := by
      rw [h2,h1]; ring
    have cases' : z/m % 3 = r/m % 3 ∨ (z/m + (3*u+1)) % 3 = r/m % 3 ∨
        (z/m + ((3*u+1)+(3*v+1))) % 3 = r/m % 3 := by omega
    rw [pow_succ]
    rcases cases' with h | h | h
    · refine ⟨z,hyz,ho,hm,?_,e,hscale⟩
      simpa using (lift_digit (u := 0) hmod (by simpa only [Nat.add_zero] using (show z/m ≡ r/m [MOD 3] from h)))
    · refine ⟨_, by rw [h1]; omega, ho1, hm.trans hm1, h1 ▸ lift_digit hmod h, 3^j+e, ?_⟩
      rw [turn_scale, hscale, pow_add, Nat.mul_assoc]
    · refine ⟨_, by rw [h12]; omega, ho2, (hm.trans hm1).trans hm2,
        h12 ▸ lift_digit hmod h, 3^j+(3^j+e), ?_⟩
      rw [turn_scale, turn_scale, hscale, pow_add, pow_add, Nat.mul_assoc, Nat.mul_assoc]

private theorem large_odd {x : ℕ} (hx : 0 < x) (B : ℕ) :
    ∃ y ≥ B, y % 2 = 1 ∧ Meet x y := by
  induction B with
  | zero =>
    obtain ⟨k,m,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
    exact ⟨m, Nat.zero_le _, Nat.odd_iff.mp ho, k, 0, by rw [he]; exact halve_pow k m⟩
  | succ B ih =>
    obtain ⟨z, hz, ho, hm⟩ := ih
    exact ⟨4*z+1, by omega, by omega, hm.trans (meets_four_mul_add_one ho)⟩

/-- Every component meeting a positive integer has arbitrarily large indices
in every progression with difference `2^a * 3^b`. -/
theorem meets_every_address {x : ℕ} (hx : 0 < x) (a b r B : ℕ) :
    ∃ q ≥ B, 0 < r + (2^a * 3^b)*q ∧ Meet (r + (2^a * 3^b)*q) x := by
  let p := shortcutProfile a r
  let m := 3^(p.1+b)
  have hm : 0 < m := Nat.pow_pos (by decide)
  obtain ⟨y,hy,ho,hxy⟩ := large_odd hx (p.2 + m*(B+1))
  obtain ⟨z,hz,_,hyz,hr,_⟩ := prescribe_digits ho p.2 (p.1+b)
  have hle : p.2 ≤ z := by omega
  have hd : m ∣ z-p.2 := (Nat.modEq_iff_dvd' hle).mp hr.symm
  obtain ⟨q,hq⟩ := hd
  have hl : m*(B+1) ≤ m*q := by omega
  have hbig := Nat.le_of_mul_le_mul_left hl hm
  have hstart : 0 < (2^a * 3^b)*q := Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))) (by omega)
  have he : 3^p.1 * (3^b*q) + p.2 = z := by
    rw [← Nat.mul_assoc, ← pow_add]
    change m*q+p.2 = z
    omega
  have hn := ordinary_profile a (3^b*q) r
  change (collatzStep^[a+p.1]) (2^a * (3^b*q) + r) = 3^p.1 * (3^b*q) + p.2 at hn
  have hv : Meet (r+(2^a*3^b)*q) z := ⟨_,0, by
    rw [show r+(2^a*3^b)*q = 2^a*(3^b*q)+r by ring]; exact hn.trans he⟩
  exact ⟨q, by omega, by omega, hv.trans (hxy.trans hyz).symm⟩

/-- Settling a single entire arithmetic progression of this form is equivalent
to settling the unrestricted conjecture. The index bound may be arbitrarily large. -/
theorem collatz_iff_one_address (a b r B : ℕ) : CollatzTarget ↔
    ∀ q ≥ B, 0 < r + (2^a * 3^b)*q → ReachesOne (r + (2^a * 3^b)*q) := by
  constructor
  · intro h q _ hpos
    exact h _ hpos
  · intro h n hn
    obtain ⟨q,hq,hpos,hm⟩ := meets_every_address hn a b r B
    exact hm.reachesOne_iff.mp (h q hq hpos)

/-- Any given finite marked history can be realized, with the same marks,
by starts in any chosen positive component. The original start's ternary
digits can be kept to any prescribed precision during translation. -/
theorem prefix_in_every_component {n w z x : ℕ} {word : List ℕ} (h : History 3 n word z)
    (hx : 0 < x) (B : ℕ) :
    ∃ q ≥ B, History 3 (n + 2^(word.sum+1) * (3^w*q)) word
      (z + 2 * 3^(word.length+w)*q) ∧ Meet (z + 2 * 3^(word.length+w)*q) x := by
  obtain ⟨q,hq,_,hm⟩ := meets_every_address hx 1 (word.length+w) z B
  refine ⟨q,hq,?_,hm⟩
  have ht := h.translate (by decide) (3^w*q)
  simpa only [pow_add 3 word.length w, Nat.mul_assoc] using ht

/-- Seventeen modulo 384 is a sufficient progression for ordinary Collatz. -/
theorem collatz_iff_seventeen : CollatzTarget ↔ ∀ q, ReachesOne (17 + 384*q) := by
  simpa using (collatz_iff_one_address 7 1 17 0)

/-- On one infinite subfamily the seven-step return stays in the same
progression and strictly decreases the index. -/
theorem seventeen_index_drop (q : ℕ) :
    (collatzStep^[7]) (17 + 384*(25+32*q)) = 17 + 384*(7+9*q) ∧ 7+9*q < 25+32*q := by
  refine ⟨(return_17 (25+32*q)).1.trans (by ring), by omega⟩

/-- Each address contains arbitrarily large starts with a genuine finish. -/
theorem convergent_in_every_address (a b r B : ℕ) :
    ∃ q ≥ B, ReachesOne (r + (2^a * 3^b)*q) := by
  obtain ⟨q,hq,_,hm⟩ := meets_every_address (x := 1) (by decide) a b r B
  exact ⟨q,hq,hm.reachesOne_iff.mpr ⟨0,rfl⟩⟩

/-- If a positive counterexample exists, every such progression contains
arbitrarily large counterexamples as well. -/
theorem failure_in_every_address (h : ¬CollatzTarget) (a b r B : ℕ) :
    ∃ q ≥ B, 0 < r + (2^a * 3^b)*q ∧ ¬ReachesOne (r + (2^a * 3^b)*q) := by
  by_contra hn
  apply h
  apply (collatz_iff_one_address a b r B).mpr
  intro q hq hp
  by_contra hf
  exact hn ⟨q,hq,hp,hf⟩

/-- Ten ordinary steps translate the `17 mod 384` index to a purely ternary address. -/
theorem seventeen_after_ten (q : ℕ) :
    (collatzStep^[10]) (17+384*q) = 4+81*q := by
  have hp : shortcutProfile 7 17 = (3,4) := by decide
  simpa only [hp, Nat.reducePow, Nat.reduceAdd, ← Nat.mul_assoc, Nat.reduceMul, Nat.add_comm]
    using ordinary_profile 7 (3*q) 17

theorem seven_step_index_iff (q s : ℕ) :
    (collatzStep^[7]) (17+384*q) = 17+384*s ↔ 32*s+1 = 9*q := by
  rw [(return_17 q).1]
  omega

/-- Returning from the seven-step endpoint by first choosing an equal or
larger common state for the ten-step formula always increases the index. -/
theorem upward_refit_increases {q s : ℕ}
    (h : (collatzStep^[7]) (17+384*q) ≤ (collatzStep^[10]) (17+384*s)) : q < s := by
  rw [(return_17 q).1, seventeen_after_ten] at h
  omega

/-- Arbitrarily large *convergent* starts at 4 modulo 81 can avoid ordinary
descent throughout any prescribed finite window. This is the ternary address
reached by the ten-step identity. -/
theorem long_wait_with_finish (T B : ℕ) :
    ∃ q ≥ B, ReachesOne (4+81*q) ∧
      ∀ j ≤ T, 4+81*q ≤ (collatzStep^[j]) (4+81*q) := by
  let m := 2^(T+2)
  have hm : 0 < m := Nat.two_pow_pos _
  have co : Nat.Coprime m 81 := (by decide : Nat.Coprime 2 81).pow_left _
  let seed := Nat.chineseRemainder co (m-1) 4
  let r := seed.val
  have hr1 : r % m = m-1 :=
    (show r % m = (m-1) % m from seed.property.1).trans (Nat.mod_eq_of_lt (by omega))
  have hr2 : r % 81 = 4 := seed.property.2
  obtain ⟨k,hk,_,hmeet⟩ := meets_every_address (x := 1) (by decide) (T+2) 4 r (B+1)
  let n := r + (m*81)*k
  have hits : ReachesOne n := hmeet.reachesOne_iff.mpr ⟨0,rfl⟩
  obtain ⟨d,hd⟩ : m ∣ r+1 := ⟨r/m+1, by have := Nat.mod_add_div r m; rw [Nat.mul_succ]; omega⟩
  let u := d+81*k
  have hu : 0 < u := by dsimp [u]; omega
  have he : n + 1 = m*u := by
    dsimp [n,u]; rw [Nat.mul_add, ← hd, Nat.mul_assoc]; omega
  have hs : n = 2^(T+2)*u-1 := by change n = m*u-1; omega
  have high (j : ℕ) (hj : j ≤ T) : n ≤ (collatzStep^[j]) n := by
    rw [hs]
    exact above_start_during_ones (ones_run (T+1) u hu) j (by omega)
  let q := r/81+m*k
  have heq : n = 4+81*q := by
    have hdiv := Nat.mod_add_div r 81
    dsimp [n,q]
    rw [Nat.mul_add, show m*81*k = 81*(m*k) by ring]
    omega
  have hq : B ≤ q := by have := Nat.le_mul_of_pos_left k hm; dsimp [q]; omega
  exact ⟨q,hq,heq ▸ hits,heq ▸ high⟩

end Progression
end CollatzMarks
