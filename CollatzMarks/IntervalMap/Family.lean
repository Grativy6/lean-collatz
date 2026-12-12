import CollatzMarks.IntervalMap.Clocks
import CollatzMarks.IntervalMap.Gate

/-! A specified first meeting deadline is compatible with every
positive component and every finite choice of ternary digits. -/
namespace CollatzMarks.IntervalMap
open PairMap ExitBudget

def Turn (k r : ℕ) := ∃ u, k+1=2^r*u ∧ u%2=1 ∧ endValue k r%4=2

theorem Turn.clocks {k r : ℕ} (ok : Turn k r) (long : 2≤r) (h : ℕ) :
    Box (2*k) (2*k+1) h ↔ 2*r+3≤h := by
  obtain ⟨_,start,_,side⟩ := ok
  exact deadline start long side h

theorem Turn.joint {k r : ℕ} (ok : Turn k r) (long : 2≤r) :
    Meet (2*k) (2*k+1) := by
  obtain ⟨i,_,j,_,eq⟩ := (ok.clocks long (2*r+3)).mpr le_rfl
  exact ⟨i,j,eq⟩

theorem Turn.equivalent {k r : ℕ} (ok : Turn k r) (long : 2≤r) :
    Good (2*k) ↔ ReachesOne k := by
  have join := (ok.joint long).reachesOne_iff
  have l : Meet (2*k) k := ⟨1,0,by simp [collatzStep]⟩
  rw [Good,←join,or_self,l.reachesOne_iff]

theorem every_component {z : ℕ} (pos : 0<z) (r d c floor : ℕ) :
    ∃ k>floor, k ≡ c [MOD 3^d] ∧ Turn k r ∧ Meet k z := by
  let base := 2^r*3^(r+1)-1
  have live : 0<2^r*3^(r+1) := by positivity
  let cop := ((by decide : Nat.Coprime 2 3).pow_left (r+2)).pow_right d
  let v := Nat.chineseRemainder cop base c
  obtain ⟨q,big,_,meet⟩ := Progression.meets_every_address pos (r+2) d v.val (floor+1)
  let k := v.val+2^(r+2)*3^d*q
  have large : floor<k := by
    have := Nat.le_mul_of_pos_left q (by positivity : 0<2^(r+2)*3^d)
    unfold k;omega
  have phase : k+1 ≡ 2^r*3^(r+1) [MOD 2^(r+2)] := by
    have eq : k ≡ base [MOD 2^(r+2)] :=
      (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) q)).trans v.property.1
    simpa only [base,Nat.sub_add_cancel live] using eq.add_right 1
  have rem : k ≡ c [MOD 3^d] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) q)).trans v.property.2
  have div : 2^r∣k+1 := Nat.modEq_zero_iff_dvd.mp
    ((phase.of_dvd (pow_dvd_pow 2 (by omega : r≤r+2))).trans (dvd_mul_right ..).modEq_zero_nat)
  obtain ⟨u,start⟩ := div
  rw [start,pow_add 2 r] at phase
  have choice : u ≡ 3^(r+1) [MOD 4] := Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos r).ne' phase
  have side : 3^r*u ≡ 3 [MOD 4] := by
    apply (choice.mul_left _).trans
    rw [pow_succ 3 r,←Nat.mul_assoc,←mul_pow]
    simpa using ((show 3*3 ≡ 1 [MOD 4] by decide).pow r).mul_right 3
  have digit : (3^r*u)%4=3 := side
  have odd : u%2=1 := by
    have yes : (3^r*u)%2=1 := by omega
    rw [Nat.mul_mod, Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow),one_mul,Nat.mod_mod] at yes
    exact yes
  exact ⟨k,large,rem,⟨u,start,odd,by have := end_eq start;omega⟩,meet⟩

theorem one_deadline {r : ℕ} (long : 2≤r) (d c floor : ℕ) :
    CollatzTarget ↔ ∀ k>floor, k ≡ c [MOD 3^d] → Turn k r → Good (2*k) := by
  constructor
  · exact fun all k positive _ _ => .inl (all _ (by omega))
  intro test z pos
  obtain ⟨k,big,rem,ok,meet⟩ := every_component pos r d c floor
  exact meet.reachesOne_iff.mp ((ok.equivalent long).mp (test k big rem ok))

end CollatzMarks.IntervalMap
