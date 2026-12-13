import CollatzMarks.Across.Exit

/-! Three targets from column 137. For each, a single visitor
attains both minima. Neither minimization assumes an upper bound
on the other clock. -/
namespace CollatzMarks.Across
open FirstCheckpoint Route Reverse Entrance
variable {b q p h s v n j : ℕ}

def track (b : ℕ) : Line := ⟨57395628,b⟩
def third (b : ℕ) : Line := ⟨43046721,3*(b/4)+1⟩

def Best (n h j : ℕ) := Visit n h j ∧
  ∀ p < n, p%12=5 → ∀ k, (collatzStep^[k]) p=n → h ≤ oddMoves p k ∧ j ≤ k

def Test (b p s h v : ℕ) :=
  decide (b%12=5 ∧ p%12=5 ∧ p<b ∧ 2^s*v ≤ 57395628 ∧ 12 ∣ 2^s*v ∧
    3^h*v=57395628 ∧ shortcutProfile s p=(h,b)) &&
  Side.priceTree (track b) 48 (h-1) (track b) &&
  FirstCheckpoint.tree true (third b) (s+h-4) (track b)

private theorem duration (test : FirstCheckpoint.tree true (third b) (j-4) (track b)=true)
    (mark : b%12=5) (small : p < (track b).value q) (rem : p%12=5)
    {k : ℕ} (hit : (collatzStep^[k]) p=(track b).value q) : j ≤ k := by
  by_contra! no
  have odd : (track b).value q%2=1 := by unfold track Line.value; dsimp; omega
  have enough : 3 ≤ k := by
    by_contra! lo
    interval_cases k
    · exact small.ne hit
    · rw [Function.iterate_one,collatzStep,if_neg (by rw [Nat.even_iff];omega)] at hit
      omega
    rw [show 2=1+1 by decide,Function.iterate_succ_apply',Function.iterate_one,
        show collatzStep p=3*p+1 by rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)],collatzStep,
        if_pos (by rw [Nat.even_iff];omega)] at hit
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' enough
  obtain ⟨a,rfl⟩ : ∃ a,p=12*a+5 := ⟨p/12,by omega⟩
  have go : (collatzStep^[3]) (12*a+5)=9*a+4 := by
    rw [show 12*a+5=4*(3*a+1)+1 by ring,three_steps_four_one];ring
  have lt : 9*a+4 < (third b).value q := by
    unfold third Line.value
    unfold track Line.value at small
    dsimp at small ⊢; omega
  rw [Function.iterate_add_apply,go] at hit
  exact tree_ok test q _ lt (fun _ => by omega) i (by omega) hit

theorem joint (valid : Test b p s h v=true) (q : ℕ) :
    Best ((track b).value q) h (s+h) := by
  rw [Test,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨mark,rem,small,coeff,dv,bill,data⟩,cost⟩,clock⟩ := valid
  constructor
  · have line := path data (v*q)
    rw [←Nat.mul_assoc,←Nat.mul_assoc,bill] at line
    have shift := dvd_mul_of_dvd_left dv q
    refine ⟨2^s*v*q+p,?_,by omega,line⟩
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ coeff) small
  intro a lt ok k hit
  refine ⟨?_,duration clock mark lt ok hit⟩
  by_contra! cheap
  exact Side.priceTree_ok cost lt ok ⟨k,hit,by omega⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16384 in
theorem tests :
    Test 4312901 4254845 19 12 108=true ∧
    Test 61373 40361 20 13 36=true ∧
    Test 2187137 958973 21 14 12=true := by decide +kernel

theorem at_twelve (q : ℕ) : Best ((track 4312901).value q) 12 31 := joint tests.1 q
theorem at_thirteen (q : ℕ) : Best ((track 61373).value q) 13 33 := joint tests.2.1 q
theorem at_fourteen (q : ℕ) : Best ((track 2187137).value q) 14 35 := joint tests.2.2 q

end CollatzMarks.Across
