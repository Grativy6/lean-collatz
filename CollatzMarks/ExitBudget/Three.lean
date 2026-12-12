import CollatzMarks.ExitBudget.Anchor

/-! At the lifted comparison the final 49 odd operations have
only three possible odd entries. The data are affine in the supplied j. -/
namespace CollatzMarks.ExitBudget
open Reverse Mirror Mirror.Seventeen
open private shift from CollatzMarks.Mirror.At53.Entries

def firstSeed (j : ℕ) := 41161551287240622073+2^67*j

def Entry (j t x : ℕ) :=
  (t=115 ∧ x=firstSeed j) ∨ (t=116 ∧ x=2*firstSeed j+1) ∨
    (t=117 ∧ x=4*firstSeed j+1)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private theorem table : Alternates.roots 117 anchor0 49 =
    [164646205148962488294,164646205148962488293,164646205148962488292] :=
  by decide +kernel

theorem only_three {j t x : ℕ} (odd : x%2=1) (visit : (collatzStep^[t]) x=anchor j)
    (ct : oddMoves x t=49) (limit : t≤117) : Entry j t x := by
  let d := 117-t
  have time : 117=d+t := (Nat.sub_add_cancel limit).symm
  have go : (collatzStep^[117]) (2^d*x)=anchor0+3^49*(2*j) := by
    rw [time,Nat.add_comm,Function.iterate_add_apply,halve_pow,visit,anchor];ring
  have paid : oddMoves (2^d*x) 117=49 := by
    rw [time,oddMoves_add,oddMoves_halves,halve_pow,ct]
  obtain ⟨a,mem,eq⟩ := Alternates.lift go paid
  rw [table] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  have forms : 2^(117-t)*x=4*firstSeed j ∨
      2^(117-t)*x=4*firstSeed j+1 ∨ 2^(117-t)*x=4*firstSeed j+2 := by
    change 2^(117-t)*x=a+2^68*(2*j) at eq
    rcases mem with rfl|rfl|rfl <;> rw [eq] <;> unfold firstSeed <;> norm_num <;> omega
  have base : firstSeed j%2=1 := by unfold firstSeed;norm_num;omega
  have low : 115≤t := by
    by_contra! early
    have div := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 3≤117-t)) x
    norm_num at div
    omega
  unfold Entry
  clear * - low limit forms odd base
  interval_cases t <;> norm_num at forms ⊢ <;> omega

set_option maxRecDepth 6000 in
theorem realize_entry {j t x : ℕ} (yes : Entry j t x) :
    (collatzStep^[t]) x=anchor j ∧ oddMoves x t=49 := by
  have form : anchor j=anchor0+3^49*(2*j) := by unfold anchor;ring
  rw [form]
  rcases yes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show firstSeed j=41161551287240622073+2^(115-49)*(2*j) by unfold firstSeed;ring]
    exact shift (k:=49) (t:=115) (z:=anchor0) (x:=41161551287240622073)
      (by decide +kernel) (by decide +kernel) j
  · rw [show 2*firstSeed j+1=82323102574481244147+2^(116-49)*(2*j) by unfold firstSeed;ring]
    exact shift (k:=49) (t:=116) (z:=anchor0) (x:=82323102574481244147)
      (by decide +kernel) (by decide +kernel) j
  rw [show 4*firstSeed j+1=164646205148962488293+2^(117-49)*(2*j) by unfold firstSeed;ring]
  exact shift (k:=49) (t:=117) (z:=anchor0) (x:=164646205148962488293)
    (by decide +kernel) (by decide +kernel) j

/-- Halvings above the required one after each odd update in the prefix. -/
def extra (e : ℕ) := e-3

def Budget (j e : ℕ) := ∃ p t, p%3≠0 ∧ t≤115+2*e+extra e ∧
    (collatzStep^[t]) p=anchor j ∧ oddMoves p t=49+e

theorem budget_iff (j : ℕ) :
    Reach (source j) (anchor j) 54 ↔ ∃ e, 2≤e ∧ e≤5 ∧ Budget j e := by
  constructor
  · rintro ⟨p,t,small,unit,visit,ct⟩
    have lo := minimum small visit
    obtain ⟨e,eq⟩ := Nat.exists_eq_add_of_le (by omega : 49≤oddMoves p t)
    have low : 2≤e := by omega
    have high : e≤5 := by omega
    refine ⟨e,low,high,p,t,unit,Alternates.early visit eq ?_,visit,eq⟩
    clear * - small low high
    rw [line] at small
    unfold extra anchor anchor0
    interval_cases e <;> norm_num at small ⊢ <;> omega
  rintro ⟨e,low,high,p,t,unit,le,visit,eq⟩
  refine ⟨p,t,?_,unit,visit,by omega⟩
  have lo := At53.base_lower t p
  rw [visit,eq] at lo
  have bound := lo.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le))
  clear * - bound low high
  rw [line]
  unfold extra anchor anchor0 at bound
  interval_cases e <;> norm_num at bound ⊢ <;> omega

end CollatzMarks.ExitBudget
