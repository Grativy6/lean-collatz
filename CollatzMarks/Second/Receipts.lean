import CollatzMarks.Second.Halving

/-! The low ternary digits determine which of the three targets
have a smaller sender. Each row includes an actual forward route.
Necessity uses the affine correction of an arbitrary incoming path. -/
namespace CollatzMarks.Second
open Thin Entrance Reverse

structure Row where
  fee : ℕ
  tag : ℕ
  ticks : ℕ
  start : ℕ

def first : List Row :=
  [⟨11,105180,11,77823⟩,⟨12,400425,13,395035⟩,⟨12,361059,13,356199⟩,
   ⟨12,511962,13,505071⟩,⟨12,81123,13,80031⟩,⟨12,325338,13,320959⟩,
   ⟨12,311001,13,306815⟩,⟨12,124296,13,122623⟩,⟨12,176973,13,174591⟩,
   ⟨12,389238,13,383999⟩,⟨12,176454,13,174079⟩,⟨12,211745,13,208895⟩]

def duplicate : List Row := [⟨12,282327,12,278527⟩]
def third : List Row := [⟨12,141163,12,139263⟩]

def Row.ok (L w : ℕ) (row : Row) := decide (
  0<row.start ∧ row.start<row.tag ∧ row.tag<3^row.fee ∧
  2^row.ticks*L≤3^row.fee ∧
  shortcutProfile row.ticks row.start=(row.fee,L*(row.tag+1)+w))

def Row.matches (n d : ℕ) (row : Row) :=
  decide (row.fee≤d ∧ n%3^row.fee=row.tag)

def Row.covers (L w e t i : ℕ) (row : Row) := decide (
  row.fee≤e ∧ (2^t*(L*(row.tag+1)+w+1))%3^row.fee=offset e t i%3^row.fee)

instance (e t L : ℕ) : Decidable (Form e t L) := by unfold Form;infer_instance

/-- Check a block of odd prices with zero or one unpaired halving.
The caller supplies the admissible clocks for its own width. -/
def validFrom (lo span : ℕ) (ask : ℕ → ℕ → Bool) (L w : ℕ) (rows : List Row) :=
  rows.all (Row.ok L w) &&
  (List.range (2*span)).all (fun j =>
    let e := lo+j/2
    let t := e+j%2
    !(ask e t) || (List.range (e+1)).all (fun i =>
      rows.any (Row.covers L w e t i)))

def valid (L w : ℕ) (rows : List Row) :=
  validFrom 11 3 (fun e t => decide (Form e t L)) L w rows

set_option maxRecDepth 6000 in
theorem checked :
    valid 64 1 first=true ∧ valid 128 3 duplicate=true ∧ valid 128 1 third=true := by
  decide +kernel

variable {n p t e d L w i : ℕ} {z : Row} {rows : List Row}

theorem Row.route (ok : z.ok L w=true) (hit : z.matches n d=true) :
    Sender n (L*(n+1)+w) d := by
  simp only [Row.ok,Row.matches,decide_eq_true_eq] at ok hit
  obtain ⟨pos,lt,_,slope,profile⟩ := ok
  obtain ⟨cap,tag⟩ := hit
  let q := n/3^z.fee
  have eq : 3^z.fee*q+z.tag=n := by rw [←tag];exact Nat.div_add_mod ..
  have go := path profile (L*q)
  rw [show 3^z.fee*(L*q)+(L*(z.tag+1)+w)=L*(n+1)+w by
    conv_rhs => rw [←eq]
    ring] at go
  refine ⟨_,by omega,?_,_,go.1,go.2.le.trans cap⟩
  rw [←Nat.mul_assoc]
  exact (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q slope) lt).trans_eq eq

private theorem select {lo span : ℕ} {ask : ℕ → ℕ → Bool}
    (table : validFrom lo span ask L w rows=true) (shape : ask e t=true)
    (fee : lo≤e) (cap : e<lo+span) (time : t=e ∨ t=e+1) (le : i ≤ e) :
    ∃ z∈rows, z.covers L w e t i=true := by
  let j := (e-lo)*2+(t-e)
  rw [validFrom,Bool.and_eq_true] at table
  have entry := List.all_eq_true.mp table.2 j (List.mem_range.mpr (by unfold j;omega))
  have eq : lo+j/2=e := by unfold j;omega
  have clock : e+j%2=t := by unfold j;omega
  simp only [eq,clock,shape,Bool.not_true,Bool.false_or] at entry
  exact List.any_eq_true.mp (List.all_eq_true.mp entry i (List.mem_range.mpr (by omega)))

private theorem decode (unit : Nat.Coprime 3 L) (ok : z.ok L w=true)
    (code : z.covers L w e t i=true) (small : e≤d)
    (eq : 2^t*(L*(n+1)+w+1)=3^e*(p+1)+offset e t i) :
    z.matches n d=true := by
  simp only [Row.ok,Row.covers,Row.matches,decide_eq_true_eq] at ok code ⊢
  have left : 2^t*(L*(n+1)+w+1) ≡ offset e t i [MOD 3^e] := by
    rw [eq];exact Nat.add_modEq_right_iff.mpr (dvd_mul_right ..)
  have right : 2^t*(L*(z.tag+1)+w+1) ≡ offset e t i [MOD 3^z.fee] := code.2
  have rel := (left.of_dvd (pow_dvd_pow 3 code.1)).trans right.symm
  have affine (u : ℕ) :
      2^t*(L*(u+1)+w+1)=2^t*L*u+2^t*(L+w+1) := by ring
  rw [affine,affine z.tag] at rel
  have cop : Nat.Coprime (3^z.fee) (2^t*L) :=
    Nat.Coprime.mul_right (((by decide : Nat.Coprime 3 2).pow_left _).pow_right _)
      (unit.pow_left _)
  have same : n%3^z.fee=z.tag%3^z.fee :=
    (rel.add_right_cancel' _).cancel_left_of_coprime cop
  exact ⟨code.1.trans small,same.trans (Nat.mod_eq_of_lt ok.2.2.1)⟩

theorem tagged {lo span : ℕ} {ask : ℕ → ℕ → Bool}
    (table : validFrom lo span ask L w rows=true) (unit : Nat.Coprime 3 L)
    (shape : ask e t=true) (fee : lo≤e) (cap : e<lo+span)
    (time : t=e ∨ t=e+1) (price : e≤d)
    (go : (shortcut^[t]) p=L*(n+1)+w) (bill : odds t p=e) :
    rows.any (Row.matches n d)=true := by
  obtain ⟨i,le,eq⟩ := address bill time
  rw [go] at eq
  obtain ⟨z,mem,code⟩ := select table shape fee cap time le
  rw [validFrom,Bool.and_eq_true] at table
  exact List.any_eq_true.mpr ⟨z,mem,decode unit (List.all_eq_true.mp table.1 z mem) code price eq⟩

theorem sender_iff (table : valid L w rows=true) (many : L=64 ∨ L=128)
    (odd : w%2=1) (high : 7≤n) (cap : d≤13) :
    Sender n (L*(n+1)+w) d ↔ rows.any (Row.matches n d)=true := by
  constructor
  · rintro ⟨p,hp,lt,j,hit,price⟩
    have out : (L*(n+1)+w)%2=1 := by rcases many with rfl|rfl <;> omega
    obtain ⟨t,_,go,bill,form⟩ := access lt high many (Nat.le_add_right ..) out hit (price.trans cap)
    exact tagged (show validFrom 11 3 (fun e t => decide (Form e t L)) L w rows=true from table)
      (by rcases many with rfl|rfl <;> decide) (decide_eq_true form)
      (by unfold Form at form;omega) (by omega) (by unfold Form at form;omega) price go bill
  intro yes
  obtain ⟨z,mem,hit⟩ := List.any_eq_true.mp yes
  rw [valid,validFrom,Bool.and_eq_true] at table
  exact Row.route (List.all_eq_true.mp table.1 z mem) hit

end CollatzMarks.Second
