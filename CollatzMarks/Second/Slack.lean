import CollatzMarks.Second.Queries

/-! A visitor approaching any of the three possible return lines
must spend all but at most one of its shortcuts on odd inputs. -/
namespace CollatzMarks.Second
open Entrance Thin Incoming Reverse
open private count_le from CollatzMarks.Window
open private ratio from CollatzMarks.Mirror.Charge
variable {n p x L e t E d : ℕ}

private theorem bound (small : p<n) (high : 7≤n) (many : 64≤L)
    (price : e≤13) (paid : 2^e*E*(L*(n+1))<3^e*(p+E)) : E<4 := by
  have cmp : 2^13*E*(64*(n+1))≤3^13*(p+E) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos e)
    calc
      _ ≤ 2^13*(2^e*E*(L*(n+1))) := by
        rw [show 2^e*(2^13*E*(64*(n+1)))=2^13*(2^e*E*(64*(n+1))) by ring]
        gcongr
      _ ≤ 2^13*(3^e*(p+E)) := Nat.mul_le_mul_left _ paid.le
      _ = 3^e*2^13*(p+E) := by ring
      _ ≤ 2^e*3^13*(p+E) := Nat.mul_le_mul_right _ (ratio price)
      _ = _ := by ring
  by_contra! four
  obtain ⟨v,base⟩ := Nat.exists_eq_add_of_le high
  have large := Nat.mul_le_mul_right v four
  rw [base] at cmp small
  ring_nf at cmp
  omega

theorem advantage (small : p<n) (high : 7≤n) (many : 64≤L)
    (large : L*(n+1)≤x) (go : (shortcut^[t]) p=x)
    (count : odds t p=e) (price : e≤13) :
    (t=e ∨ t=e+1) ∧ 2^t*L<3^e := by
  have le : e≤t := by rw [←count];exact count_le ..
  have top := rearrange t p
  rw [go,count] at top
  have strict := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_succ_of_le large) (Nat.two_pow_pos t)) top
  have lim := strict
  rw [show 2^t=2^e*2^(t-e) by rw [←pow_add,Nat.add_sub_of_le le]] at lim
  have few := bound small high many price lim
  have one : t-e<2 := Nat.lt_of_not_ge fun no =>
    few.not_ge (Nat.pow_le_pow_right (by decide : 0<2) no)
  have side : t=e ∨ t=e+1 := by omega
  have budget : 2^(t-e)≤2 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : t-e≤1)
  refine ⟨side,Nat.lt_of_mul_lt_mul_right (a:=n+1) ?_⟩
  rw [Nat.mul_assoc]
  exact strict.trans_le (Nat.mul_le_mul_left _ (by omega))

def Form (e t L : ℕ) : Prop :=
  (11≤e ∧ t=e ∧ L=64) ∨
    (12≤e ∧ ((t=e+1 ∧ L=64) ∨ (t=e ∧ L=128)))

theorem tight (small : p<n) (high : 7≤n) (shape : L=64 ∨ L=128)
    (large : L*(n+1)≤x) (go : (shortcut^[t]) p=x)
    (count : odds t p=e) (price : e≤13) :
    Form e t L := by
  obtain ⟨length,cheap⟩ := advantage small high (by omega : 64≤L) large go count price
  clear * - shape length cheap price
  unfold Form
  rcases length with rfl|rfl <;> rcases shape with rfl|rfl <;>
    first | (interval_cases e <;> norm_num at *) | (interval_cases t <;> norm_num at *)

theorem access {j : ℕ} (small : p<n) (high : 7≤n) (shape : L=64 ∨ L=128)
    (large : L*(n+1)≤x) (odd : x%2=1)
    (visit : (collatzStep^[j]) p=x) (cap : oddMoves p j≤13) :
    ∃ t, j=t+oddMoves p j ∧ (shortcut^[t]) p=x ∧ odds t p=oddMoves p j ∧
      Form (oddMoves p j) t L := by
  obtain ⟨t,go,paid⟩ := Cycle.ordinary_to_short odd visit
  have fee := (profile_bill t p).1
  rw [paid] at fee
  exact ⟨_,by omega,go,fee.symm,tight small high shape large go fee.symm cap⟩

end CollatzMarks.Second
