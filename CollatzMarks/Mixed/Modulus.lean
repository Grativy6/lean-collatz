import CollatzMarks.Mixed.LastTrit

/-! An arbitrary modulus works on all sufficiently large members
of any fixed single-even rise precisely when it contains 3^11. -/
namespace CollatzMarks.Entrance
open IntervalMap ExitBudget
variable {k w d m r : ℕ}

theorem add_multiple (turn : Turn k r) (extra : 2^(r+2)∣w) : Turn (k+w) r := by
  obtain ⟨u,eq,odd,side⟩ := turn
  obtain ⟨j,rfl⟩ := extra
  have base : k+2^(r+2)*j+1=2^r*(u+4*j) := by
    rw [show k+2^(r+2)*j+1=(k+1)+2^(r+2)*j by omega,eq,pow_add];ring
  have a := end_eq base
  have b := end_eq eq
  rw [Nat.mul_add,Nat.mul_left_comm (3^r) 4 j] at a
  exact ⟨_,base,by omega,by omega⟩

private theorem missing_power (h : ¬3^(d+1)∣m) :
    ∃ j, 3^d∣m*j ∧ ¬3^(d+1)∣m*j := by
  induction d with
  | zero => exact ⟨1,by simp,by simpa using h⟩
  | succ d ih =>
    by_cases present : 3^(d+1)∣m
    · exact ⟨1,by simpa using present,by simpa using h⟩
    obtain ⟨j,a,b⟩ := ih present
    refine ⟨j*3,?_,?_⟩
    · rw [pow_succ,←Nat.mul_assoc]
      exact Nat.mul_dvd_mul a (dvd_refl 3)
    rw [pow_succ _ (d+1),←Nat.mul_assoc]
    exact fun hh => b ((Nat.mul_dvd_mul_iff_right (by decide : 0<3)).mp hh)

def Determines (r m floor : ℕ) :=
  ∀ x y, floor≤x → floor≤y → Turn x r → Turn y r → x ≡ y [MOD m] →
    (Has x r 11 ↔ Has y r 11)

theorem exact_modulus (long : 2≤r) (m B : ℕ) (high : 6^11≤B) :
    Determines r m B ↔ 177147∣m := by
  refine ⟨?_,fun full x y lo hi a b same =>
    eleven_congr a b long long (high.trans lo) (high.trans hi) (same.of_dvd full)⟩
  intro all
  by_contra miss
  have co := ((by decide : Nat.Coprime 3 2).pow_left 11).pow_right (r+2)
  have loss : ¬3^(10+1)∣m*2^(r+2) := fun h => miss (co.dvd_of_dvd_mul_right h)
  obtain ⟨j,some,short⟩ := missing_power loss
  let v := m*2^(r+2)*j
  change 59049∣v at some
  change ¬177147∣v at short
  obtain ⟨x,big,tag,turn,_⟩ := every_component (by decide : 0<1) r 11 1989 B
  have first : x%177147=1989 := tag
  have base : x%59049=1989 := (show x ≡ 1989 [MOD 177147] from tag).of_dvd
    (by decide : 59049∣177147)
  have right := add_multiple turn (w:=v)
    (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have same : x+v ≡ x [MOD m] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  have yes := (last_trit turn long (high.trans big.le) base).mpr first
  have tall : B≤x+v := by omega
  have next := (all _ _ tall big.le right turn same).mpr yes
  have carry : (x+v)%59049=1989 := by exact (show x+v ≡ x [MOD 59049] from Nat.add_modEq_left_iff.mpr some).trans (show x ≡ 1989 [MOD 59049] from base)
  have change := (last_trit right long (high.trans tall) carry).mp next
  exact short (Nat.add_modEq_left_iff.mp (show x+v ≡ x [MOD 177147] from change.trans first.symm))

end CollatzMarks.Entrance
