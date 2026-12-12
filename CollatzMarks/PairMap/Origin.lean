import CollatzMarks.PairMap.Charge

/-! The first actual input on the 48-move line. The partner here
is RunPair.partner, distinct from the 48-move witness. -/
namespace CollatzMarks.PairMap
open Reverse Mirror.Seventeen

def lhs (q : ℕ) := source q
def rhs (q : ℕ) := RunPair.partner (source q)
def scale : ℕ := 2^15*3^31

theorem left (q : ℕ) : lhs q=22581399132720201727+4*scale*q := by
  rw [lhs,line];unfold scale;ring

theorem right (q : ℕ) : rhs q=16936049349540151295+3*scale*q := by
  unfold rhs RunPair.partner
  rw [line];norm_num [scale];omega

private def walk : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,x,c => (x,c)
  | i+1,x,c => walk i (collatzStep x) (c+oddUpdate x)

private theorem replay (i x c : ℕ) :
    walk i x c=((collatzStep^[i]) x,c+oddMoves x i) := by
  induction i generalizing x c with
  | zero => simp [walk,oddMoves]
  | succ i ih =>
    rw [walk,ih,Function.iterate_succ_apply,Nat.add_comm i 1,oddMoves_add]
    simp [oddMoves,Nat.add_assoc]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
theorem origin :
    (collatzStep^[734]) (lhs 0)=1 ∧ charge (lhs 0) 734 = -43 ∧
    (collatzStep^[519]) (rhs 0)=1 ∧ charge (rhs 0) 519 = -9 := by
  have l : walk 734 (lhs 0) 0=(1,259) := by decide +kernel
  have r : walk 519 (rhs 0) 0=(1,176) := by decide +kernel
  simp only [replay, zero_add, Prod.mk.injEq] at l r
  rw [charge,charge,l.2,r.2]
  exact ⟨l.1,by decide,r.1,by decide⟩

theorem no_bound : ¬Bounded (4*scale) (3*scale) (lhs 0) (rhs 0) := by
  intro ok
  obtain ⟨a,b,c,d⟩ := origin
  have eq := (charge_iff (show 0<scale by decide) a c).mp ok.balanced
  omega

/-- Agreement modulo the loop length alone misses this obstruction. -/
theorem phase_example : (collatzStep^[29]) 43=1 ∧ (collatzStep^[5]) 32=1 ∧
    29%3=5%3 ∧ ¬Bounded 4 3 43 32 := by
  have a : (collatzStep^[29]) 43=1 := by decide +kernel
  have b : (collatzStep^[5]) 32=1 := by decide +kernel
  refine ⟨a,b,rfl,fun ok => ?_⟩
  have ne : charge 43 29≠charge 32 5 := by decide +kernel
  exact ne ((charge_iff (by decide : 0<1) a b).mp ok.balanced)

end CollatzMarks.PairMap
