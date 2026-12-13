import CollatzMarks.Side.Answers
import CollatzMarks.Carry
import CollatzMarks.Beyond.Label

/-! On the two progression families the entire deadline response
through allowance twelve can be read from the original start
modulo m exactly when the eighth trit is present. -/
namespace CollatzMarks.Side
open private affine from CollatzMarks.Beyond.Label
variable {k m t v d h : ℕ}

def sample (t : ℕ) := (∃ i, t=left i) ∨ (∃ i, t=right i)
def flag (t : ℕ) := decide (home t%6561=4433)

theorem flag_left (i : ℕ) : flag (left i)=true := by
  unfold flag home left
  rw [decide_eq_true_eq];omega

theorem flag_right (i : ℕ) : flag (right i)=false := by
  unfold flag home right
  rw [decide_eq_false_iff_not];omega

theorem decode (ht : sample t) (le : d≤12) :
    By t d h ↔ (if d=12 ∧ flag t=true then 3 else 31)≤h := by
  rcases ht with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [flag_left]
    by_cases eq : d=12
    · rw [eq,if_pos ⟨rfl,rfl⟩,twelve]
    rw [if_neg (by tauto),light (by omega)]
  rw [flag_right,if_neg (by simp),other le]

private theorem remove_threes (miss : ¬3^(k+1)∣m) :
    ∃ s, Nat.Coprime s 3 ∧ m∣3^k*s := by
  induction k generalizing m with
  | zero =>
    rw [pow_one] at miss
    exact ⟨m,(Nat.prime_three.coprime_iff_not_dvd.mpr miss).symm,dvd_mul_left ..⟩
  | succ k ih =>
    by_cases dv : 3∣m
    · obtain ⟨u,rfl⟩ := dv
      have low : ¬3^(k+1)∣u := fun h => miss (by rw [pow_succ'];exact Nat.mul_dvd_mul_left _ h)
      obtain ⟨s,co,yes⟩ := ih low
      exact ⟨s,co,by rw [pow_succ',Nat.mul_assoc];exact Nat.mul_dvd_mul_left _ yes⟩
    exact ⟨m,(Nat.prime_three.coprime_iff_not_dvd.mpr dv).symm,dvd_mul_left ..⟩

theorem collide (miss : ¬6561∣m) (B : ℕ) :
    ∃ j>B, home (right j) ≡ home (left 0) [MOD m] := by
  obtain ⟨s,co,dv⟩ := remove_threes (k:=7) miss
  have live : 0<s := by by_contra! no;rw [show s=0 by omega] at co;revert co;decide
  obtain ⟨j,hit⟩ := affine (co.pow_right 6) live (by decide) 326 0
  let i := j+s*(B+1)
  have big : B < i := by
    have := Nat.le_mul_of_pos_left (B+1) live
    unfold i;omega
  have good : s∣729*i+326 := by
    have h : i ≡ j [MOD s] := Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)
    exact Nat.modEq_zero_iff_dvd.mp (((h.mul_left 729).add_right 326).trans hit)
  refine ⟨i,big,?_⟩
  rw [show home (right i)=home (left 0)+2^25*(3^7*(729*i+326)) by
    unfold home left right;ring]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right (dv.trans (Nat.mul_dvd_mul_left _ good)) _)

def Decides (m : ℕ) := ∀ t v, sample t → sample v → home t ≡ home v [MOD m] →
  ∀ d≤12, ∀ h, By t d h ↔ By v d h

theorem exact_modulus (m : ℕ) : Decides m ↔ 6561∣m := by
  constructor
  · intro know
    by_contra no
    obtain ⟨j,_,same⟩ := collide no 0
    have earlier : By (left 0) 12 3 := twelve.mpr le_rfl
    have later := (know _ _ (.inr ⟨j,rfl⟩) (.inl ⟨0,rfl⟩) same 12 le_rfl 3).mpr earlier
    have := (other le_rfl).mp later
    omega
  intro full t v a b eq d le h
  have rem : home t%6561=home v%6561 := eq.of_dvd full
  rw [decode a le,decode b le,flag,flag,rem]

theorem same_bits (L B : ℕ) :
    ∃ j>B, Carry.Same L (home (left 0)) (home (right j)) ∧
      By (left 0) 12 3 ∧ ¬By (right j) 12 3 := by
  have no : ¬6561∣2^L := fun h =>
    (Nat.prime_three.coprime_iff_not_dvd.mp ((by decide : Nat.Coprime 3 2).pow_right L))
      ((by decide : 3∣6561).trans h)
  obtain ⟨j,large,eq⟩ := collide no B
  exact ⟨j,large,(Carry.same_iff ..).mpr eq.symm,twelve.mpr le_rfl,
    fun h => (by decide : ¬31≤3) ((other le_rfl).mp h)⟩

end CollatzMarks.Side
