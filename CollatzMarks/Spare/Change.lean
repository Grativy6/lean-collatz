import CollatzMarks.Spare.New

/-! In the long cases the answer can first change at surplus
nine. All questions ask for a smaller start with its own clock. -/
namespace CollatzMarks.Spare
open Halving Entrance
open Second (Row Later)
variable {n r s i d : ℕ}

theorem available (pos : 0<n) (price : 9≤d) (new : New r i (n%19683)) :
    Routes n r i d := by
  have tag {k : ℕ} (eq : n%19683=k) (lo : 0<k) : (n-1)%19683=k-1 := by omega
  rcases new with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · have t := tag h (by decide)
    simp [Routes,paid,line16_7,Row.matches,price,t]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h <;> have t := tag h (by decide) <;>
      simp [Routes,paid,line16_5,Row.matches,price,t]
  · have t := tag h (by decide)
    simp [Routes,paid,line32_5,Row.matches,price,t]
  · have t := tag h (by decide)
    simp [Routes,paid,line32_5,Row.matches,price,t]

def Gain (n r s : ℕ) := ∃ i, 0 < i ∧ i < s ∧ New r i (n%19683)

theorem labels : Gain n r s ↔
    (r=4 ∧ 2≤s ∧ n%19683=10456) ∨
    (r=5 ∧ 2≤s ∧ n%19683∈[14454,16530,19221]) ∨
    (r=5 ∧ 3≤s ∧ n%19683=12301) ∨
    (r=7 ∧ 2≤s ∧ n%19683=12301) := by
  constructor
  · rintro ⟨i,_,lt,⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩⟩
    · exact .inl ⟨rfl,lt,h⟩
    · exact .inr (.inl ⟨rfl,lt,h⟩)
    · exact .inr (.inr (.inl ⟨rfl,lt,h⟩))
    exact .inr (.inr (.inr ⟨rfl,lt,h⟩))
  rintro (⟨rfl,lt,h⟩|⟨rfl,lt,h⟩|⟨rfl,lt,h⟩|⟨rfl,lt,h⟩)
  · exact ⟨1,by decide,lt,.inl ⟨rfl,rfl,h⟩⟩
  · exact ⟨1,by decide,lt,.inr (.inl ⟨rfl,rfl,h⟩)⟩
  · exact ⟨2,by decide,lt,.inr (.inr (.inl ⟨rfl,rfl,h⟩))⟩
  exact ⟨1,by decide,lt,.inr (.inr (.inr ⟨rfl,rfl,h⟩))⟩

theorem change (q : Stage n r s) (cap : d≤10) :
    Extra n r s d ↔ Later n r d ∨ r+s=3 ∨
      (Double n r s ∧ (r+s≤6 ∨ r≤3 ∨ (9≤d ∧ Gain n r s))) := by
  rw [q.decision,Rescue]
  by_cases miss : Later n r d
  · simp [miss]
  by_cases high : r≤3
  · simp [high]
  refine or_congr_right (or_congr_right (and_congr Iff.rfl (or_congr_right (or_congr_right ?_))))
  have lo : 4≤r := by omega
  rw [q.assess lo]
  constructor
  · rintro ⟨i,pos,lt,path⟩
    have route := (Lane.routes ⟨q,lo,pos,lt⟩ cap).mp path
    obtain ⟨price,hit⟩ := fresh q miss route
    exact ⟨price,i,pos,lt,hit⟩
  rintro ⟨price,i,pos,lt,hit⟩
  exact ⟨i,pos,lt,(Lane.routes ⟨q,lo,pos,lt⟩ cap).mpr
    (available (by have := q.pos;omega) price hit)⟩

theorem earlier (q : Stage n r s) (cap : d≤10) : Later n r d ↔ Has n r d := by
  rw [Second.complete_window q.turn q.long q.pos (by omega)]
  refine or_iff_left ?_
  rintro ⟨_,⟨_,tag⟩|⟨_,tag⟩⟩ <;>
    simp [Second.first,Second.third,Row.matches,show ¬11≤d by omega,
      show ¬12≤d by omega] at tag

end CollatzMarks.Spare
