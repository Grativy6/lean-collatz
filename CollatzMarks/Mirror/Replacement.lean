import CollatzMarks.Mirror.SecondTail

/-! Exact unit and marked replacement criteria on the third of the
line whose 48-move partner is divisible by three. -/
namespace CollatzMarks.Mirror.Seventeen
open Reverse
open private remove_cut prepend_cut from CollatzMarks.Mirror.FreshLink

def nextPartner (k : ℕ) := 2464895826194034554095+2^72*k

private theorem inverse (j p : ℕ) :
    81*(p+1)=16*(4*partner j+3) ↔ ∃ k, j=42+81*k ∧ p=nextPartner k := by
  have formula (k : ℕ) : 81*(nextPartner k+1)=16*(4*partner (42+81*k)+3) := by
    unfold nextPartner partner;ring
  constructor
  · intro eq
    have x : 16*(4*partner j+3) ≡ 16*(4*partner 42+3) [MOD 81] := by
      rw [←eq];exact (dvd_mul_right ..).modEq_zero_nat.trans (by decide +kernel)
    have remove (a b c : ℕ) (cp : Nat.Coprime 81 c) (h : c*a ≡ c*b [MOD 81]) :
        a ≡ b [MOD 81] := h.cancel_left_of_coprime cp.gcd_eq_one
    have same := remove _ _ 4 (by decide) (Nat.ModEq.add_right_cancel' 3
      (remove _ _ 16 (by decide) x))
    have id := remove _ _ (2^66) (by decide +kernel)
      (Nat.ModEq.add_left_cancel' 20580775643620311039 same)
    have rem : j%81=42 := id
    have which : j=42+81*(j/81) := by omega
    refine ⟨j/81,which,?_⟩
    have test := formula (j/81)
    rw [←which,←eq] at test
    exact (Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (by decide : 0<81) test)).symm
  rintro ⟨k,rfl,rfl⟩
  exact formula k

private theorem residue9 (k : ℕ) : nextPartner k%9=(4+k)%9 := by
  have h : nextPartner k ≡ 4+k [MOD 9] :=
    (show 2464895826194034554095 ≡ 4 [MOD 9] by decide +kernel).add
      (by simpa using (show 2^72 ≡ 1 [MOD 9] by decide +kernel).mul_right k)
  exact h

/-- The price is exact on these lifts, including the partner's clock.
An unmarked unit need not itself have the checkpoint residue. -/
theorem unit52 {j p b : ℕ} (gap : j%3=0) :
    UnitRoute j p b ↔ b=123 ∧ ∃ k, j=42+81*k ∧ p=nextPartner k ∧ k%3≠2 := by
  constructor
  · intro hit
    obtain ⟨time,_,eq⟩ := forced52 gap hit
    obtain ⟨k,which,rfl⟩ := (inverse _ _).mp eq
    have := hit.2.1
    have := residue9 k
    exact ⟨time,k,which,rfl,by omega⟩
  rintro ⟨rfl,k,which,who,unit⟩
  apply achieves52 ((inverse _ _).mpr ⟨k,which,who⟩)
  rw [who]
  have := residue9 k
  omega

theorem unit_classes {j : ℕ} (gap : j%3=0) :
    (∃ p b, UnitRoute j p b) ↔ j%243=42 ∨ j%243=123 := by
  constructor
  · rintro ⟨p,b,hit⟩
    obtain ⟨_,k,which,_,ok⟩ := (unit52 gap).mp hit
    omega
  intro choice
  exact ⟨nextPartner (j/81),123,(unit52 gap).mpr ⟨rfl,j/81,by omega,rfl,by omega⟩⟩

/-- A checkpoint with at most 53 odd operations must spend its first
two-cut reaching the unit winner. -/
theorem checkpoint53 {j : ℕ} (gap : j%3=0) :
    AtMost true 17 (source j) 53 ↔ j%729=42 := by
  have run : 2^17∣source j+1 := ⟨quotient j,by rw [given,pow_zero,mul_one]⟩
  constructor
  · rintro ⟨_,_,p,b,lt,mark,hit,paid⟩
    have hp := mark rfl
    let q := (3*p+1)/4
    have start : 3*p+1=2^2*q := by unfold q;norm_num;omega
    obtain ⟨go,ct⟩ := LongReturn.cut (a:=2) (by decide) start
    change (collatzStep^[3]) p=q at go
    change oddMoves p 3=1 at ct
    have lo : 48≤oddMoves p b := (one_trit_prices _).1.mp
      ⟨by decide,_,p,b,lt,by simp,by rw [pow_zero,mul_one];exact run,hit,le_rfl⟩
    have := moves_le p b
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3≤b)
    rw [oddMoves_add,go,ct] at paid
    rw [Nat.add_comm 3] at hit
    have route : UnitRoute j q t :=
      ⟨by unfold q;omega,by unfold q;omega,remove_cut go hit,by omega⟩
    obtain ⟨_,k,eq,id,_⟩ := (unit52 gap).mp route
    have code : q%9=4 := by unfold q;omega
    rw [id,residue9] at code
    clear * - code eq
    omega
  intro rem
  let q := nextPartner (j/81)
  have route : UnitRoute j q 123 :=
    (unit52 gap).mpr ⟨rfl,j/81,by omega,rfl,by omega⟩
  have code : q%9=4 := by unfold q;rw [residue9];omega
  let p := (4*q-1)/3
  have mark : p%12=5 := by unfold p;omega
  have edge : 3*p+1=2^2*q := by unfold p;norm_num;omega
  obtain ⟨_,bill,eq⟩ := forced52 gap route
  have ratio : 256*partner j<243*source j := by rw [line];unfold partner;norm_num;omega
  have lt : p<source j := by
    clear * - edge eq ratio
    norm_num at edge;omega
  have price := (LongReturn.cut (a:=2) (by decide) edge).2
  have go := (LongReturn.cut (a:=2) (by decide) edge).1
  refine ⟨by decide,run,p,123+(1+2),lt,fun _ => mark,
    prepend_cut run lt route.1 (.inr rfl) edge route.2.2.1,?_⟩
  rw [Nat.add_comm 123,oddMoves_add,go,price,bill]

/-- A second chance for a least failing unit, including the address 42. -/
theorem additional {j : ℕ} (ok : j%243=42 ∨ j%243=123) :
    ¬LeastUnitFailure (source j) := by
  obtain ⟨p,b,lt,unit,first,_⟩ := (unit_classes (j:=j) (by omega)).mpr ok
  exact fun bad => bad.no_meeting lt unit ⟨_,_,first.1⟩

end CollatzMarks.Mirror.Seventeen
