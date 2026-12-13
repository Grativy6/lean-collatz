import CollatzMarks.First158.Unique

/-! All incoming clocks are quantified. At the first possible
time there is just one marked partner at allowance six. -/
namespace CollatzMarks.First158
open ClockGap Thin Reverse Entrance
variable {p t i j k d : ℕ}

theorem previous (seg : segmentAt 158 80 t) : segmentAt 158 79 t :=
  ⟨seg.1,(pow_dvd_pow 2 (by decide : 79≤80)).trans seg.2⟩

theorem value (seg : segmentAt 158 80 t) :
    (collatzStep^[415]) (Side.home t)=2*((collatzStep^[416]) (Side.home t)) := by
  have h : Side.high 158 t=2^79*((collatzStep^[415]) (Side.home t)) :=
    (fall_at (previous seg)).1
  have g : Side.high 158 t=2^80*((collatzStep^[416]) (Side.home t)) := (fall_at seg).1
  have same := h.symm.trans g
  rw [show 80=79+1 by decide,pow_succ 2 79,Nat.mul_assoc] at same
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) same

theorem advance {n : ℕ} (even : (collatzStep^[415]) n=2*((collatzStep^[416]) n))
    (hit : (collatzStep^[j]) p=(collatzStep^[415]) n) :
    (collatzStep^[j+1]) p=(collatzStep^[416]) n ∧ oddMoves p (j+1)=oddMoves p j := by
  rw [Function.iterate_succ_apply',oddMoves,hit,even]
  exact (show ∀ y m : ℕ, collatzStep (2*y)=y ∧ m+oddUpdate (2*y)=m by
    intro y m;simp [collatzStep,oddUpdate]) _ _

theorem exact_hit (seg : segmentAt 158 80 t) (small : p<Side.home t)
    (mark : p%12=5) (hit : (collatzStep^[j]) p=(collatzStep^[415]) (Side.home t))
    (cost : oddMoves p j≤172) :
    p=visitor t ∧ j=430 ∧ oddMoves p j=172 := by
  obtain ⟨go,bill⟩ := advance (value seg) hit
  have dst : Side.high 158 t=2^80*((collatzStep^[416]) (Side.home t)) := (fall_at seg).1
  obtain ⟨id,len,price⟩ := ordinary_at seg.1 dst small mark go (bill.trans_le cost)
  exact ⟨id,Nat.succ.inj len,bill.symm.trans price⟩

theorem only (seg : segmentAt 158 80 t) (small : p<Side.home t) (mark : p%12=5)
    (deadline : i≤415) (cost : oddMoves p j≤oddMoves (Side.home t) i+6)
    (hit : (collatzStep^[j]) p=(collatzStep^[i]) (Side.home t)) :
    p=visitor t ∧ i=415 ∧ j=430 ∧ oddMoves (Side.home t) i=166 ∧ oddMoves p j=172 := by
  have yes : Side.By t 6 i := ⟨p,small,mark,i,le_rfl,j,hit,cost⟩
  have eq := Nat.le_antisymm deadline ((early seg).mp yes)
  subst i
  have c : oddMoves (Side.home t) 415=166 := (fall_at (previous seg)).2
  rw [c] at cost
  obtain ⟨id,len,price⟩ := exact_hit seg small mark hit cost
  exact ⟨id,rfl,len,c,price⟩

theorem price_at_first (seg : segmentAt 158 80 t) : Side.By t d 415 ↔ 6≤d := by
  apply need_six ((early seg).mpr le_rfl)
  rintro ⟨p,lt,mark,i,bound,j,hit,cost⟩
  have h : oddMoves p j≤oddMoves (Side.home t) i+6 :=
    cost.trans (Nat.add_le_add_left (by decide : 5≤6) _)
  obtain ⟨_,_,_,a,b⟩ := only seg lt mark bound h hit
  rw [a,b] at cost
  exact (by decide : ¬172≤166+5) cost

end CollatzMarks.First158
