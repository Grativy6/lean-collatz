import CollatzMarks.Mixed.Relay
import CollatzMarks.Mixed.Clocks

/-! A receipt gives two ordinary clocks observing a common value.
When joining receipts, advance only as far as the later observation
of their shared trajectory. This minimum is relative to the supplied
receipts. It makes no claim that the underlying orbits first meet here. -/
namespace CollatzMarks.Stitch

abbrev Clocks := ℕ × ℕ

def join (a b : Clocks) : Clocks := (a.1+(b.1-a.2), b.2+(a.2-b.1))

def lag (a : Clocks) : ℤ := (a.1:ℤ)-a.2

def Shows {X : Type*} (f : X → X) (x y : X) (a : Clocks) :=
  (f^[a.1]) x=(f^[a.2]) y

variable {X : Type*} {f : X → X} {x y z : X} {a b : Clocks}

theorem sync (left : Shows f x y a) (right : Shows f y z b)
    {i j : ℕ} (same : a.2+i=b.1+j) : Shows f x z (a.1+i,b.2+j) := by
  change (f^[a.1+i]) x=(f^[b.2+j]) z
  unfold Shows at left right
  rw [Nat.add_comm a.1,Function.iterate_add_apply,left,←Function.iterate_add_apply,
    Nat.add_comm,same,Nat.add_comm b.1,Function.iterate_add_apply,right,
    Nat.add_comm b.2,Function.iterate_add_apply]

theorem Shows.joined (left : Shows f x y a) (right : Shows f y z b) :
    Shows f x z (join a b) := sync left right (by omega)

/-- All valid ways of extending both supplied receipts are obtained by
a common extra delay from this one. -/
theorem every_extension (a b : Clocks) (i j : ℕ) :
    a.2+i=b.1+j ↔ ∃ t : ℕ,
      (a.1+i,b.2+j)=((join a b).1+t,(join a b).2+t) := by
  simp only [join, Prod.mk.injEq]
  constructor
  · intro same
    exact ⟨min i j,by omega,by omega⟩
  rintro ⟨t,h,g⟩
  omega

theorem saves (a b : Clocks) :
    (a.1+b.1,a.2+b.2)=((join a b).1+min a.2 b.1,(join a b).2+min a.2 b.1) := by
  simp only [join, Prod.mk.injEq]
  omega

theorem assoc (a b c : Clocks) : join (join a b) c=join a (join b c) := by
  simp only [join, Prod.mk.injEq]
  omega

theorem lag_add (a b : Clocks) : lag (join a b)=lag a + lag b := by
  unfold lag join
  simp only
  omega

/-- A signed offset is sufficient to transfer another signed offset,
but it loses exactly the common waiting time. -/
theorem same_lag (a b : Clocks) :
    lag a=lag b ↔ ∃ i j : ℕ, (a.1+i,a.2+i)=(b.1+j,b.2+j) := by
  simp only [lag, Prod.mk.injEq]
  constructor
  · intro same
    exact ⟨b.1,a.1,by omega,by omega⟩
  rintro ⟨i,j,h,g⟩
  omega

theorem forced {a b c : Clocks} (eq : lag a=lag b) :
    lag (join a c)=lag (join b c) := by rw [lag_add,lag_add,eq]

end CollatzMarks.Stitch
