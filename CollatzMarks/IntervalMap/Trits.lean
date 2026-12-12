import CollatzMarks.IntervalMap.Bits

/-! A ternary observation of the minimum. The high part remains
arbitrary throughout the reverse walk. The two accumulators are
powers of two (cost) and three (gain). -/
namespace CollatzMarks.IntervalMap

/-- A successful reverse path forces a smaller positive start in
the same component. Exhausting fuel or digits leaves the case open. -/
def smaller (z d cost gain : ℕ) : ℕ → Bool
  | 0 => decide (cost<gain)
  | h+1 => decide (cost<gain) ||
    (d != 0 && ((z%3 == 2 && smaller ((2*z-1)/3) (d-1) (2*cost) (3*gain) h) ||
      smaller (2*z) d (2*cost) gain h))

private theorem no_parent {n : ℕ} (bad : Minimum n) (h : ℕ) (x z d a c g : ℕ)
    (pos : 0<x) (hit : Meet n x) (eq : x=z+3^d*a) (price : g*(x+1)≤c*(n+1)) :
    smaller z d c g h=false := by
  have bound := bad.floor pos hit
  have ng : g≤c := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left g (Nat.succ_le_succ bound)).trans price) (by omega)
  induction h generalizing x z d a c g with
  | zero => simp [smaller,not_lt_of_ge ng]
  | succ h ih =>
    have even : Meet x (2*x) := ⟨0,1,by simp [collatzStep]⟩
    have twice : smaller (2*z) d (2*c) g h=false := by
      have p : g*(2*x+1)≤2*c*(n+1) := calc
        _ ≤ g*(2*(x+1)) := Nat.mul_le_mul_left g (by omega)
        _ = 2*(g*(x+1)) := by ring
        _ ≤ 2*(c*(n+1)) := Nat.mul_le_mul_left 2 price
        _ = _ := by ring
      exact ih (2*x) (2*z) d (2*a) (2*c) g (by omega) (hit.trans even)
        (by rw [eq];ring) p (by omega) (by omega)
    rw [smaller,twice]
    by_cases low : d=0
    · simp [low,not_lt_of_ge ng]
    by_cases z2 : z%3=2
    · let v := (2*x-1)/3
      have fact : x=z+3*(3^(d-1)*a) := by
        rw [←Nat.mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤d),eq]
      have res : x%3=2 := by omega
      have live : 0<v := by unfold v;omega
      have link : 3*v+1=2*x := by unfold v;omega
      have join : Meet x v := by
        refine ⟨0,2,?_⟩
        change x=collatzStep (collatzStep v)
        rw [show collatzStep v=2*x from (if_neg (by rw [Nat.even_iff];omega) : collatzStep v=3*v+1).trans link]
        simp [collatzStep]
      have p : 3*g*(v+1)≤2*c*(n+1) := calc
        _ = g*(3*(v+1)) := by ring
        _ = g*(2*(x+1)) := by rw [show 3*(v+1)=2*(x+1) by omega]
        _ ≤ _ := by rw [Nat.mul_left_comm,Nat.mul_assoc 2];exact Nat.mul_le_mul_left 2 price
      have up : v=(2*z-1)/3+3^(d-1)*(2*a) := by
        rw [Nat.mul_left_comm (3^(d-1)) 2];omega
      have cg : 3*g≤2*c := Nat.le_of_mul_le_mul_right
        ((Nat.mul_le_mul_left _ (Nat.succ_le_succ (bad.floor live (hit.trans join)))).trans p) (by omega)
      have odd := ih v _ _ _ _ _ live (hit.trans join) up p (bad.floor live (hit.trans join)) cg
      simp [not_lt_of_ge ng,z2,odd]
    simp [not_lt_of_ge ng,z2]

def trits (d h : ℕ) := (List.range (3^d)).filter fun r => !smaller r d 1 1 h

theorem Minimum.trits {n : ℕ} (bad : Minimum n) (d h : ℕ) : n%3^d∈trits d h := by
  have keep := no_parent bad h n (n%3^d) d (n/3^d) 1 1 bad.pos ⟨0,0,rfl⟩
    (Nat.mod_add_div n _).symm le_rfl
  rw [IntervalMap.trits,List.mem_filter,List.mem_range]
  exact ⟨Nat.mod_lt _ (by positivity),by simp only [keep,Bool.not_false]⟩

end CollatzMarks.IntervalMap
