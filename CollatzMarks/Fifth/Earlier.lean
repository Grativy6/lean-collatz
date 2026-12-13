import CollatzMarks.Fifth.Sharp

/-! One of the fifteen fifth-tick signals is special. A compatible
objection to it is excluded by a family already in RouteData.
Here is the actual ordinary clock behind that exclusion. -/
namespace CollatzMarks.Fifth
open MovingCut LocalFloor Across Reverse
variable {n : ℕ}

theorem old_route (k : ℕ) :
    let n := 70709+139968*k
    let p := 49661+98304*k
    p<n ∧ p%12=5 ∧ (collatzStep^[7]) n=19888+39366*k ∧
      (collatzStep^[22]) p=19888+39366*k ∧ oddMoves n 7=2 ∧ oddMoves p 22=8 := by
  have a := VisitRay.push 70709 7 (show 2∣4374*k from dvd_mul_of_dvd_left (by decide) k)
  have b := VisitRay.push 49661 22 (show 2∣6*k from dvd_mul_of_dvd_left (by decide) k)
  rw [show VisitRay.halves 70709 7=5 by decide +kernel,←Nat.mul_assoc,
    show oddMoves 70709 7=2 by decide +kernel,
    show (collatzStep^[7]) 70709=19888 by decide +kernel,←Nat.mul_assoc] at a
  rw [show VisitRay.halves 49661 22=14 by decide +kernel,←Nat.mul_assoc,
    show oddMoves 49661 22=8 by decide +kernel,
    show (collatzStep^[22]) 49661=19888 by decide +kernel,←Nat.mul_assoc] at b
  exact ⟨by omega,by omega,a.1,b.1,a.2,b.2⟩

theorem seventh (eq : n%139968=70709) : By n 7 := by
  have rep := Nat.mod_add_div n 139968
  rw [eq] at rep
  obtain ⟨small,tag,one,two,a,b⟩ := old_route (n/139968)
  rw [←rep]
  exact ⟨_,small,tag,7,le_rfl,22,two.trans one.symm,by rw [a,b];decide⟩

theorem record725 (mark : n%12=5) (h : Fifth.code n=395178) : n%2187=725 := by
  have small := congrArg (fun z => z%729) h
  change (n/12%531441)%729=395178%729 at small
  rw [Nat.mod_mod_of_dvd _ (by decide : 729∣531441)] at small
  have eq : n%8748=5+12*(395178%729) := by
    rw [show 8748=12*729 by decide,Nat.mod_mul,mark,small]
  rw [←Nat.mod_mod_of_dvd n (by decide : 2187∣8748),eq]

theorem filtered (mark : n%12=5) (h : Fifth.code n=395178) (arm : n%2048=2037) :
    key n ∉ live ∧ ¬By n 6 ∧ By n 7 := by
  have col := record725 mark h
  have dropped : key n ∉ live := by
    rw [key,arm,col,←live_iff]
    decide +kernel
  have residue : n%139968=70709 := by
    have bits : n%64=53 := by
      rw [←Nat.mod_mod_of_dvd n (by decide : 64∣2048),arm]
    have eq : n ≡ 70709 [MOD 64*2187] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 64 2187)).mp ⟨bits,col⟩
    exact eq
  have old := stop_iff (n/12)
  rw [show 5+12*(n/12)=n by clear * - mark;omega,if_pos (by clear * - arm;omega)] at old
  have same : n/12 ≡ 395178 [MOD 3^12] := h
  rw [both_period same] at old
  have miss : ¬By n 3 := old.not.mp (by decide +kernel)
  refine ⟨dropped,?_,seventh residue⟩
  have shape : Shape n := .inr (.inr arm)
  rw [sixth mark shape, at5 mark (by clear * - arm;omega), Fourth.even_cut mark
    (by clear * - arm;omega)]
  simp only [miss,show n%96≠77 by clear * - arm;omega,
    show n%16≠9 by clear * - arm;omega]
  simp

end CollatzMarks.Fifth
