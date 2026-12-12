import CollatzMarks.Crossing

/-! Detect a connection from finitely many low bits. This is a
sufficient condition for shortening a discrepancy, without a claim
that the pair already agrees. -/
namespace CollatzMarks.Crossing
open Roll Finset
open private profile_shift from CollatzMarks.Window

def test (t q : ℕ) :=
  let x := shortcutProfile (t+1) (left q)
  let y := shortcutProfile t (right q)
  decide (y.1=x.1+2 ∧ x.2%3=2 ∧ y.2=3*x.2+2)

theorem offset {t q : ℕ} (ok : test t q=true) :
    Offset q (t+1+(shortcutProfile (t+1) (left q)).1)
      (shortcutProfile (t+1) (left q)).2 := by
  simp only [test,decide_eq_true_eq] at ok
  obtain ⟨steps,rem,eq⟩ := ok
  have a := ordinary_profile (t+1) 0 (left q)
  have b := ordinary_profile t 0 (right q)
  simp only [Nat.mul_zero,Nat.zero_add] at a b
  rw [eq,steps,show t+((shortcutProfile (t+1) (left q)).1+2)=
    t+1+(shortcutProfile (t+1) (left q)).1+1 by omega] at b
  exact ⟨a,b,rem⟩

theorem offset_connection {q d v : ℕ} (off : Offset q d v) :
    Connection (left q) (right q) := by
  refine ⟨d,d+1,?_⟩
  change (atLeft q d)%3=2 ∧ atRight q (d+1)=3*(atLeft q d)+2
  rw [off.1]
  exact ⟨off.2.2,off.2.1⟩

private theorem shift (t q k : ℕ) : test t (q+2^t*k)=test t q := by
  have a : left (q+2^t*k)=2^(t+1)*(9*k)+left q := by unfold left;rw [pow_succ];ring
  have b : right (q+2^t*k)=2^t*(3*k)+right q := by unfold right;ring
  simp only [test,a,b,profile_shift]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  by_cases counts : (shortcutProfile t (right q)).1=(shortcutProfile (t+1) (left q)).1+2
  · rw [counts,pow_add]
    generalize (shortcutProfile (t+1) (left q)).2=v
    generalize (shortcutProfile t (right q)).2=w
    generalize 3^(shortcutProfile (t+1) (left q)).1=u
    rw [show u*3^2*(3*k)=27*(u*k) by ring,show u*(9*k)=9*(u*k) by ring]
    omega
  · simp [counts]

theorem test_mod (t q : ℕ) : test t (q%2^t)=test t q := by
  have h := shift t (q%2^t) (q/2^t)
  rw [Nat.mod_add_div] at h
  exact h.symm

def free : ℕ → ℕ → Bool
  | 0,q => !test 0 q
  | t+1,q => free t q && !test (t+1) q

theorem free_iff (t q : ℕ) : free t q=true ↔ ∀ i≤t, test i q=false := by
  induction t with
  | zero => simp [free]
  | succ t ih =>
    rw [free,Bool.and_eq_true,Bool.not_eq_true',ih]
    constructor
    · rintro ⟨old,last⟩ i hi
      rcases hi.eq_or_lt with rfl|lt
      · exact last
      · exact old _ (by omega)
    · intro h
      exact ⟨fun i le => h _ (by omega),h _ le_rfl⟩

theorem free_mod (t q : ℕ) : free t (q%2^t)=free t q := by
  have eq (i : ℕ) (le : i≤t) : test i (q%2^t)=test i q := by
    rw [←test_mod i (q%2^t),Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le),test_mod]
  apply Bool.eq_iff_iff.mpr
  rw [free_iff,free_iff]
  exact ⟨fun h i l => by rw [←eq i l];exact h i l,fun h i l => by rw [eq i l];exact h i l⟩

def remaining (t : ℕ) := (range (2^t)).filter fun a => free t a=true

theorem survivors_iff (t : ℕ) :
    CollatzTarget ↔ ∀ q, q%2^t ∈ remaining t →
      (ReachesOne (left q) ↔ ReachesOne (right q)) := by
  constructor
  · intro all q _
    exact iff_of_true (all _ (by unfold left;omega)) (all _ (by unfold right;omega))
  · intro h
    apply reduced.mpr
    intro q no
    apply h
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
    rw [free_mod,free_iff]
    intro i _
    cases e : test i q with
    | false => rfl
    | true => exact (no.1 (offset_connection (offset e))).elim

/-- This family lies outside both original offset entries. -/
theorem twelve (a : ℕ) :
    Outside (512*a+192) ∧ First (512*a+192) 12 ∧
    atLeft (512*a+192) 12=486*a+184 := by
  have eq : 512*a+192=(192:ℕ)+2^7*(4*a) := by ring
  have ok : test 7 (512*a+192)=true := by rw [eq,shift];decide +kernel
  have h := offset ok
  have p : shortcutProfile 8 (left (512*a+192))=(2,324*a+122) := by
    rw [show left (512*a+192)=2^8*(36*a)+3469 by unfold left;ring,
      profile_shift,show shortcutProfile 8 3469=(2,122) by decide +kernel]
    simp;ring
  rw [p] at h
  have first : First (512*a+192) 12 := h.hit (by dsimp;omega)
  have last := ordinary_profile 8 (6*a) 578
  rw [show shortcutProfile 8 578=(4,184) by decide +kernel,
    show 2^8*(6*a)+578=right (512*a+192) by unfold right;ring] at last
  refine ⟨by unfold Outside;omega,first,first.1.trans ?_⟩
  exact last.trans (by dsimp;ring)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem count : (remaining 10).card=845 := by decide +kernel

end CollatzMarks.Crossing
