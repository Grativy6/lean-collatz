import CollatzMarks.Alternates.Lines

/-! A query on q reads its own digits. It does not change the
original to make the congruence true. -/
namespace CollatzMarks.Alternates
open Reverse ClockCheck

def fits (m : Bool) (q : ℕ) := q%modulus m=startCode m (row q)
instance (m : Bool) (q : ℕ) : Decidable (fits m q) := by unfold fits;infer_instance

def quoteFor (m : Bool) (q : ℕ) :=
  (sourceLine m (row q)).eval (q/modulus m)

theorem admits {m : Bool} {q : ℕ} (ok : fits m q) :
    reaches q (quoteFor m q) (duration m) ∧ oddMoves (quoteFor m q) (duration m)=price m := by
  have e := Nat.mod_add_div q (modulus m)
  rw [show q%modulus m=startCode m (row q) from ok] at e
  have eq := line_origin m (row q) (q/modulus m)
  rw [e] at eq
  have lt := smaller m (row q) (q/modulus m)
  obtain ⟨h,ct⟩ := paths m (row q) (q/modulus m)
  rw [eq] at lt h
  exact ⟨⟨lt,h⟩,ct⟩

private theorem plain_price {i : Row} {p q : ℕ}
    (eq : 2^41*(pivot i q+1)=3^41*(p+1)) (ok : q%3^41=code i) :
    p=(sourceLine false i).eval (q/3^41) := by
  let t := q/3^41
  have decomp : q=code i+3^41*t := by rw [←ok];exact (Nat.mod_add_div ..).symm
  have e := (raw i).2.2.2.2.2.1
  have shift : 3^41*(p+1)=3^41*(2^103*t+ordinaryBase i+1) := by
    rw [←eq,decomp]
    calc
      _ = 2^41*(pivot i (code i)+1)+3^41*(2^103*t) := by unfold pivot;ring
      _ = _ := by rw [e];ring
  have := Nat.eq_of_mul_eq_mul_left (by decide : 0<3^41) shift
  exact Nat.add_right_cancel this

private theorem mark_price {i : Row} {p q : ℕ}
    (eq : 2^44*(pivot i q+1)=3^42*(3*p+5)) (ok : q%3^44=markCode i) :
    p=(sourceLine true i).eval (q/3^44) := by
  let t := q/3^44
  have decomp : q=markCode i+3^44*t := by rw [←ok];exact (Nat.mod_add_div ..).symm
  have e := (raw i).2.2.2.2.2.2.1
  have shift : 3^42*(3*p+5)=3^42*(3*(3*2^106*t+markedBase i)+5) := by
    rw [←eq,decomp]
    calc
      _ = 2^44*(pivot i (markCode i)+1)+3^44*(2^106*t) := by unfold pivot;ring
      _ = _ := by rw [e];ring
  have := Nat.eq_of_mul_eq_mul_left (by decide : 0<3^42) shift
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<3) (Nat.add_right_cancel this)

theorem plain_iff {p q j : ℕ} :
    Can q p j ↔ fits false q ∧ p=quoteFor false q ∧ j=175 := by
  constructor
  · intro yes
    obtain ⟨time,x,go,ct,eq⟩ := any_prefix yes
    obtain ⟨i,rfl⟩ := possibilities go ct
    obtain ⟨fine,coarse⟩ := plain_match eq
    rw [fits,quoteFor,coarse]
    exact ⟨fine,plain_price eq fine,time⟩
  rintro ⟨ok,rfl,rfl⟩
  have a := admits ok
  exact ⟨a.1,a.2.le⟩

theorem marked_iff {p q j : ℕ} :
    Marked q p j ↔ fits true q ∧ p=quoteFor true q ∧ j=180 := by
  constructor
  · intro yes
    obtain ⟨time,x,go,ct,eq⟩ := mark_prefix yes
    obtain ⟨i,rfl⟩ := possibilities go ct
    obtain ⟨fine,coarse⟩ := marked_match yes.2.1 eq
    rw [fits,quoteFor,coarse]
    exact ⟨fine,mark_price eq fine,time⟩
  rintro ⟨ok,rfl,rfl⟩
  have a := admits ok
  exact ⟨a.1,checkpoint ..,a.2.le⟩

theorem decision (q : ℕ) :
    ((∃ p j, Can q p j) ↔ fits false q) ∧ ((∃ p j, Marked q p j) ↔ fits true q) := by
  constructor
  · exact ⟨by rintro ⟨_,_,h⟩;exact (plain_iff.mp h).1,
      fun ok => ⟨_,_,plain_iff.mpr ⟨ok,rfl,rfl⟩⟩⟩
  exact ⟨by rintro ⟨_,_,h⟩;exact (marked_iff.mp h).1,
    fun ok => ⟨_,_,marked_iff.mpr ⟨ok,rfl,rfl⟩⟩⟩

end CollatzMarks.Alternates
