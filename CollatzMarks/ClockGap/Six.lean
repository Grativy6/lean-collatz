import CollatzMarks.ClockGap.Contact

/-! A local certificate on rise lengths through 158.
The test depends on the rise alone. Each successful row applies
to every lift, including arbitrarily large starts. -/
namespace CollatzMarks.ClockGap
open Side Entrance
open Reverse (oddMoves)
variable {t k r s : ℕ}

def table (r : ℕ) : Option ℕ := match r with
  | 11 => some 16
  | 15 => some 22
  | 17 => some 24
  | 26 => some 37
  | 27 => some 38
  | 158 => some 237
  | _ => none

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem checked : ∀ r∈List.range 159, 3≤r → locate r=table r := by decide +kernel

theorem six (lo : 3≤r) (hi : r≤158) : locate r=table r :=
  checked _ (List.mem_range.mpr (by omega)) lo

theorem lookup (pick : selected r k t) (lo : 3≤r) (hi : r≤158)
    (pos : 0<s) (le : s<width r) :
    fresh (home t) (visitor t) (whenAt r s) ↔ table r=some (r+s) := by
  rw [←reports pick lo pos le,six lo hi]

theorem at158 (pick : selected 158 k t) :
    (collatzStep^[415]) (home t)=(collatzStep^[430]) (visitor t) ∧
      oddMoves (home t) 415=166 ∧ oddMoves (visitor t) 430=172 := by
  have tag := (lookup (s:=79) pick (by decide) le_rfl (by decide) (by decide)).mpr (by decide)
  have price : oddMoves (home t) 415=166 := (falling pick (s:=79) (by decide)).2
  exact ⟨tag.1.1.symm,price,tag.1.2.trans (congrArg (·+6) price)⟩

theorem corner158 (pick : selected 158 k t) :
    Corner collatzStep (home t) (visitor t) 415 430 :=
  first_in_box (s:=79) pick (by decide) (by decide) (by decide)
    ((six (by decide : 3≤158) le_rfl).trans (by decide)) (by decide +kernel)

theorem first158 (pick : selected 158 k t) {d : ℕ} (lo : 6≤d) (hi : d≤239) (h : ℕ) :
    Seen (visitor t) (home t) d h ↔ 415≤h := by
  have limit : Seen (visitor t) (home t) 239 h ↔ 415≤h :=
    first_for_pair (s:=79) pick (by decide) (by decide) (by decide)
      ((six (by decide : 3≤158) le_rfl).trans (by decide)) (by decide) (by decide +kernel) h
  constructor
  · rintro ⟨a,b,j,e,f⟩
    exact limit.mp ⟨a,b,j,e,by omega⟩
  intro enough
  obtain ⟨eq,orig,guest⟩ := at158 pick
  exact ⟨415,enough,430,eq.symm,by omega⟩

end CollatzMarks.ClockGap
