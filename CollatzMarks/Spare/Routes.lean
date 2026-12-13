import CollatzMarks.Spare.Doors

/-! Read the eight possible entries using just six targets. -/
namespace CollatzMarks.Spare
open Halving Entrance
variable {n r s i b c a w d : ℕ}

def Routes (n r i d : ℕ) :=
  (r=4 ∧ i=1 ∧ paid n d line16_7) ∨
  (r=5 ∧ i=1 ∧ paid n d line16_5) ∨
  (r=4 ∧ i=1 ∧ paid n d line32_13) ∨
  (r=4 ∧ i=2 ∧ paid n d line32_7) ∨
  (r=5 ∧ i=1 ∧ paid n d line32_9) ∨
  (r=5 ∧ i=2 ∧ paid n d line32_5) ∨
  (r=6 ∧ i=1 ∧ paid n d line32_7) ∨
  (r=7 ∧ i=1 ∧ paid n d line32_5)

private theorem reach (h : Lane n r s i) (ok : Shape r i b c a w)
    (yes : Sender n (gate n b c a w) d) : Hit n r i d := by
  obtain ⟨p,pos,lt,paid⟩ := yes
  obtain ⟨hit,price⟩ := h.suffix ok
  rw [Hit,Nat.add_comm (r+i)]
  exact ⟨p,pos,lt,Second.append paid ⟨_,hit,price.le⟩⟩

theorem Lane.routes (h : Lane n r s i) (cap : d≤10) :
    Hit n r i d ↔ Routes n r i d := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩ := checked
  have large := floor h.stage h.high
  rw [Routes,←sender a₁ (.inl rfl) (by decide) (by decide) large cap,
    ←sender a₂ (.inl rfl) (by decide) (by decide) large cap,
    ←sender a₃ (.inr rfl) (by decide) (by decide) large cap,
    ←sender a₄ (.inr rfl) (by decide) (by decide) large cap,
    ←sender a₅ (.inr rfl) (by decide) (by decide) large cap,
    ←sender a₆ (.inr rfl) (by decide) (by decide) large cap]
  constructor
  · rintro ⟨p,pos,lt,path⟩
    obtain ⟨b,c,a,w,ok,fee,pre⟩ := h.extract lt path
    have tag := ok.listed h.high h.live fee cap
    have gateHit : Sender n (gate n b c a w) d := ⟨p,pos,lt,pre⟩
    rcases tag with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
      repeat' first | exact ⟨rfl,rfl,gateHit⟩ | exact Or.inl ⟨rfl,rfl,gateHit⟩ | right
  rintro (⟨rfl,rfl,go⟩|⟨rfl,rfl,go⟩|⟨rfl,rfl,go⟩|⟨rfl,rfl,go⟩|⟨rfl,rfl,go⟩|⟨rfl,rfl,go⟩|⟨rfl,rfl,go⟩|⟨rfl,rfl,go⟩)
  · exact reach h (by decide +kernel : Shape 4 1 2 2 11 7) go
  · exact reach h (by decide +kernel : Shape 5 1 2 2 11 5) go
  · exact reach h (by decide +kernel : Shape 4 1 2 3 11 13) go
  · exact reach h (by decide +kernel : Shape 4 2 3 2 15 7) go
  · exact reach h (by decide +kernel : Shape 5 1 2 3 11 9) go
  · exact reach h (by decide +kernel : Shape 5 2 3 2 15 5) go
  · exact reach h (by decide +kernel : Shape 6 1 2 3 11 7) go
  · exact reach h (by decide +kernel : Shape 7 1 2 3 11 5) go

end CollatzMarks.Spare
