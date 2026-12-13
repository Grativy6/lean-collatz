import CollatzMarks.First158.Frontier

/-! The backward certificate has two conclusions. Before the cut
it limits the number of odd inputs. At the cut it also prices
the actual inherited offset. Only arrival counts are bounded,
never the number of preceding ordinary halvings. -/
namespace CollatzMarks.First158
open Thin ClockGap
open private odds_next from CollatzMarks.Thin
open private count_le from CollatzMarks.Window
variable {x d c t b : ℕ}

def Covers (x t d c b : ℕ) :=
  8^odds t x*4^(d-t)≤4*b ∧
  (t=d → ∀ z, 3^odds t x*(x+z)=2^d*((shortcut^[t]) x)+c →
    8^odds t x*price z≤b)

theorem stop (le : t≤d) (low : c*c+10*8^d≤b) : Covers x t d c b := by
  constructor
  · have cap : odds t x≤t := count_le ..
    calc
      _ ≤ 8^t*8^(d-t) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) cap)
        (Nat.pow_le_pow_left (by decide) _)
      _ = 8^d := by rw [←pow_add,Nat.add_sub_of_le le]
      _ ≤ _ := by omega
  rintro rfl z hit
  exact (branch_bound hit).trans low

private theorem free (live : x%3≠0)
    (entry : 3^(odds t x+1)∣2^d*((shortcut^[t]) x)+c) : c%3≠0 := by
  intro wrong
  have tri := (pow_dvd_pow 3 (show 1≤odds t x+1 by omega)).trans entry
  have prod : 3∣2^d*((shortcut^[t]) x) := by omega
  exact SievePath.prime live t (Nat.mod_eq_zero_of_dvd
    (((by decide : Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left prod))

theorem guard (ok : check d c b=true) (unit : x%3≠0) (le : t≤d)
    (entry : 3^(odds t x+1)∣2^d*((shortcut^[t]) x)+c) : Covers x t d c b := by
  induction d generalizing c b t with
  | zero =>
    have ne := free unit entry
    simp only [check,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq] at ok
    exact stop le (ok.resolve_left ne)
  | succ d ih =>
    have ne := free unit entry
    simp only [check,beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true,
      bne_iff_ne,decide_eq_true_eq] at ok
    rcases ok with (wrong|low)|⟨⟨room,left⟩,right⟩
    · contradiction
    · exact stop le low
    cases t with
    | zero =>
      refine ⟨?_,by omega⟩
      change 8^0*4^(d+1-0)≤_
      rw [pow_zero,one_mul,Nat.sub_zero,pow_succ'];exact Nat.mul_le_mul_left _ room
    | succ t =>
      have cap : t≤d := by omega
      let y := (shortcut^[t]) x
      by_cases even : y%2=0
      · have cost : odds (t+1) x=odds t x := by
          rw [odds_next,oddUpdate,if_pos even,Nat.add_zero]
        have val : 2^(d+1)*(shortcut^[t+1]) x=2^d*(shortcut^[t]) x := by
          rw [Function.iterate_succ_apply',pow_succ,Nat.mul_assoc]
          have h : 2*shortcut y=y := by rw [shortcut,if_pos even];omega
          rw [h]
        rw [cost,val] at entry
        have recd := ih left cap entry
        rw [Covers,cost,val,Nat.add_sub_add_right]
        exact ⟨recd.1,fun h => recd.2 (by omega)⟩
      have cost : odds (t+1) x=odds t x+1 := by rw [odds_next,oddUpdate,if_neg even]
      have val : 2^(d+1)*(shortcut^[t+1]) x+c =
          3*(2^d*((shortcut^[t]) x))+(c+2^d) := by
        have h : 2*shortcut y=3*y+1 := by rw [shortcut,if_neg even];omega
        rw [Function.iterate_succ_apply',pow_succ,Nat.mul_assoc,h]
        unfold y;ring
      rw [cost,val] at entry
      have tri := (pow_dvd_pow 3 (show 1≤odds t x+1+1 by omega)).trans entry
      have dv : 3∣c+2^d := by omega
      have right := right.resolve_left (by omega)
      let a := (c+2^d)/3
      have factor : c+2^d=3*a := (Nat.mul_div_cancel' dv).symm
      rw [factor,←Nat.mul_add,pow_succ'] at entry
      have recd := ih right cap (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) entry)
      refine ⟨?_,?_⟩
      · rw [cost,pow_succ',Nat.mul_assoc,Nat.add_sub_add_right]
        have := recd.1;omega
      intro h z hit
      rw [cost,pow_succ',Nat.mul_assoc,val,factor,←Nat.mul_add] at hit
      have hi := recd.2 (by omega) z (Nat.eq_of_mul_eq_mul_left (by decide : 0<3) hit)
      rw [cost,pow_succ',Nat.mul_assoc]
      omega

end CollatzMarks.First158
