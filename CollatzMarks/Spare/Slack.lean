import CollatzMarks.Spare.Table

/-! Only two incoming widths survive. Every prefix of a smaller
visitor at these widths has at most one unpaired halving. -/
namespace CollatzMarks.Spare
open Entrance Thin Incoming Reverse Halving
open private count_le from CollatzMarks.Window
open private ratio from CollatzMarks.Mirror.Charge
variable {p n x L E j t e r s : ℕ}

theorem floor (q : Stage n r s) (high : 4≤r) : 31≤n := by
  obtain ⟨u,ini,odd,phase⟩ := q.turn
  by_cases four : r=4
  · subst r
    have := ExitBudget.end_eq ini
    norm_num at ini this
    omega
  have := (Nat.pow_le_pow_right (by decide : 0<2) (show 5≤r by omega)).trans
    (Nat.le_mul_of_pos_right _ (by omega : 0<u))
  omega

private theorem few (small : p<n) (high : 31≤n) (many : 16≤L)
    (price : e≤10) (paid : 2^e*E*(L*n)<3^e*(p+E)) : E<4 := by
  have cmp : 2^10*E*(16*n)≤3^10*(p+E) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos e)
    calc
      _ ≤ 2^10*(2^e*E*(L*n)) := by
        rw [show 2^e*(2^10*E*(16*n))=2^10*(2^e*E*(16*n)) by ring]
        gcongr
      _ ≤ 2^10*(3^e*(p+E)) := Nat.mul_le_mul_left _ paid.le
      _ = 3^e*2^10*(p+E) := by ring
      _ ≤ 2^e*3^10*(p+E) := Nat.mul_le_mul_right _ (ratio price)
      _ = _ := by ring
  by_contra! four
  obtain ⟨v,base⟩ := Nat.exists_eq_add_of_le high
  have large := Nat.mul_le_mul_right v four
  rw [base] at cmp small
  ring_nf at cmp
  omega

def Form (e t L : ℕ) : Prop :=
  (L=16 ∧ t=e ∧ 7≤e) ∨ (L=16 ∧ t=e+1 ∧ 9≤e) ∨ (L=32 ∧ t=e ∧ 9≤e)

instance : Decidable (Form e t L) := by unfold Form;infer_instance

private theorem tight (small : p<n) (high : 31≤n) (shape : L=16 ∨ L=32)
    (low : L*n≤x) (go : (shortcut^[t]) p=x)
    (count : odds t p=e) (price : e≤10) : Form e t L := by
  have le : e≤t := by rw [←count];exact count_le ..
  have top := rearrange t p
  rw [go,count] at top
  have strict := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_succ_of_le low) (Nat.two_pow_pos t)) top
  have lim := strict
  rw [show 2^t=2^e*2^(t-e) by rw [←pow_add,Nat.add_sub_of_le le]] at lim
  have bound := few small high (by omega : 16≤L) price lim
  have one : t-e<2 := Nat.lt_of_not_ge fun no =>
    bound.not_ge (Nat.pow_le_pow_right (by decide : 0<2) no)
  have side : t=e ∨ t=e+1 := by omega
  clear * - small high strict price side shape
  unfold Form
  rcases side with rfl|rfl <;> rcases shape with rfl|rfl <;>
    first | (interval_cases e <;> norm_num at * <;> omega)
          | (interval_cases t <;> norm_num at * <;> omega)

theorem access (small : p<n) (high : 31≤n) (shape : L=16 ∨ L=32)
    (low : L*n≤x) (odd : x%2=1)
    (visit : (collatzStep^[j]) p=x) (cap : oddMoves p j≤10) :
    ∃ t, j=t+oddMoves p j ∧ (shortcut^[t]) p=x ∧ odds t p=oddMoves p j ∧
      Form (oddMoves p j) t L := by
  obtain ⟨t,go,paid⟩ := Cycle.ordinary_to_short odd visit
  have fee := (profile_bill t p).1
  rw [paid] at fee
  exact ⟨_,by omega,go,fee.symm,tight small high shape low go fee.symm cap⟩

end CollatzMarks.Spare
