import CollatzMarks.Beyond.Dial

/-! A bounded orbit of small representatives extends the
initial band beyond the residues zero and one. The representative
six allows the full integer base-three logarithm on 3^d+6. -/
namespace CollatzMarks.Beyond
open Reverse Entrance Incoming Thin
open private envelope profile_end from CollatzMarks.Window
variable {n d t q k L w : ℕ}

def Bounded (k : ℕ) := ∀ v≤k, ∀ t, (shortcut^[t]) v≤2*k

theorem six : Bounded 6 := by
  have inside : ∀ v, v≤6 ∨ v=8 → shortcut v≤6 ∨ shortcut v=8 := by
    rintro v (le|rfl)
    · interval_cases v <;> decide
    decide
  intro v small t
  have stay : (shortcut^[t]) v≤6 ∨ (shortcut^[t]) v=8 := by
    induction t with
    | zero => exact .inl small
    | succ i ih => rw [Function.iterate_succ_apply'];exact inside _ ih
  omega

theorem Bounded.protect (safe : Bounded k) (src : n=3^d*q+k)
    (odd : (L*n+w)%2=1) (width : 2≤L) (low : 0<w) (short : w<2*L) :
    ¬Sender n (L*n+w) d := by
  rintro ⟨p,_,small,j,hit,paid⟩
  obtain ⟨t,go,clock⟩ := Cycle.ordinary_to_short odd hit
  have cost := (profile_bill t p).1
  rw [clock] at cost
  let e := odds t p
  have le : e≤d := cost.ge.trans paid
  obtain ⟨Q,base⟩ : ∃ Q, n=3^e*Q+k := by
    obtain ⟨u,div⟩ := pow_dvd_pow 3 le
    exact ⟨u*q,by rw [←Nat.mul_assoc,←div,src]⟩
  have value : (shortcut^[t]) p=3^e*(L*Q)+(L*k+w) := by rw [go,base];ring
  obtain ⟨v,_,shift,prof⟩ := Second.peel (by omega : 0<L*k+w) value (rfl : odds t p=e)
  have gt : k<v := by
    by_contra! close
    have stay := safe v close t
    rw [←profile_end,prof] at stay
    change L*k+w≤2*k at stay
    have := Nat.mul_le_mul_right k width
    omega
  have step := (envelope t v).1
  rw [←profile_end,prof] at step
  change 3^e*(v+1)≤2^t*(L*k+w+1) at step
  have top : L*k+w+1≤L*(v+1) := by
    have high := Nat.mul_le_mul_left L gt
    rw [Nat.mul_succ] at high
    rw [Nat.mul_succ];omega
  have price : 3^e≤2^t*L := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos v)
    rw [Nat.mul_assoc];exact step.trans (Nat.mul_le_mul_left _ top)
  rw [base,shift,←Nat.mul_assoc] at small
  exact small.not_ge (Nat.add_le_add (Nat.mul_le_mul_right _ price) gt.le)

theorem Bounded.start (safe : Bounded k) (src : n=3^d*q+k) (odd : n%2=1)
    (div : 3∣n) : Band n n d 8 8 := by
  refine ⟨by decide,le_rfl,?_⟩
  intro h y lo hi shape
  by_cases same : y=n
  · subst y;exact no_three div le_rfl
  have par := shape.resolve_right same
  have bound : y+1≤2^h*(n+2) := by
    rw [←Nat.mul_succ,Nat.mul_left_comm (2^h)] at hi
    exact Nat.le_of_mul_le_mul_left hi (by decide)
  have high : 1≤h := by by_contra! low;rw [show h=0 by omega] at lo bound;omega
  have width := Nat.pow_le_pow_right (by decide : 0<2) high
  have := dvd_mul_of_dvd_left (pow_dvd_pow 2 high) n
  have narrow : y-2^h*n<2*2^h := by rw [Nat.mul_add,Nat.mul_comm _ 2] at bound;omega
  have eq : 2^h*n+(y-2^h*n)=y := by omega
  have no := safe.protect src (by rwa [eq]) width (by omega) narrow
  rwa [eq] at no

theorem price (hi : 2≤d) : Nat.log 3 (3^d+6)=d := by
  apply Nat.log_eq_of_pow_le_of_lt_pow (by omega)
  have := Nat.pow_le_pow_right (by decide : 0<3) hi
  rw [pow_succ];omega

end CollatzMarks.Beyond
