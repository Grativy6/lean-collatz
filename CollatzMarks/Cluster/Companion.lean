import CollatzMarks.Cluster.Neighbours

/-! Smaller senders attached to all six offsets. The price is exact
for the specified companion, not an optimality claim over all paths. -/
namespace CollatzMarks.Bridge
open Origin Roll Wide RunPair

def companion : Fin 6 → ℕ → ℕ
  | 0, a => 6*a+1
  | 1, a => 27*a+16
  | 2, a => 27*a+25
  | 3, a => 24*a+11
  | 4, a => 72*a+19
  | 5, a => 54*a+43

def ceiling : Fin 6 → ℕ
  | 0 => 9
  | 1 => 7
  | 2 => 8
  | 3 => 10
  | 4 => 8
  | 5 => 8

private theorem cut {x y d : ℕ} (odd : x%2=1) (eq : 3*x+1=2^d*y) : Meet x y := by
  have h : collatzStep x=2^d*y := by rw [collatzStep,if_neg (by rw [Nat.even_iff];omega),eq]
  refine ⟨d+1,0,?_⟩
  rw [Function.iterate_succ_apply,h,halve_pow]
  rfl

private theorem link (i : Fin 6) (a : ℕ) :
    let v := (shape i).value a
    companion i a%3≠0 ∧ up ((v-2)/3)=v ∧ Meet (companion i a) ((v-2)/3) := by
  fin_cases i <;> norm_num [shape,Shape.value,companion,up] <;>
    refine ⟨by omega,by omega,?_⟩
  · exact cut (d:=1) (by omega) (by norm_num;omega)
  · exact ⟨0,0,by simp;omega⟩
  · exact ⟨0,0,by simp;omega⟩
  · exact (cut (d:=1) (y:=36*a+17) (by omega) (by ring)).trans
      (cut (d:=2) (by omega) (by norm_num;omega))
  · exact (cut (d:=1) (y:=108*a+29) (by omega) (by ring)).trans
      (cut (d:=2) (by omega) (by norm_num;omega))
  · exact cut (d:=1) (by omega) (by norm_num;omega)

private theorem monotone {x y t r : ℕ} (le : r≤t)
    (ok : 3^t*x < 2^t*y) : 3^r*x < 2^r*y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [pow_add,pow_add,Nat.mul_assoc,Nat.mul_assoc] at ok
  exact lt_of_mul_lt_mul_left' ((Nat.mul_le_mul_right (3^r*x)
    (Nat.pow_le_pow_left (by decide : 2≤3) k)).trans_lt ok)

private theorem threshold (i : Fin 6) (a : ℕ) (ne : i≠0) :
    let t := ceiling i
    let x := companion i a + 1
    let y := 4*(4*(shape i).start a+3)
    3^t*x < 2^t*y ∧ 2^(t+1)*y ≤ 3^(t+1)*x := by
  fin_cases i
  · exact False.elim (ne rfl)
  all_goals norm_num [ceiling,shape,Shape.start,companion];omega

theorem cheaper {i : Fin 6} {a n r : ℕ} (src : Source ((shape i).start a) n r) :
    companion i a<n ↔ r≤ceiling i := by
  by_cases zero : i=0
  · subst i
    exact Rewind.first_size src
  obtain ⟨pos,neg⟩ := threshold i a zero
  have eq : 3^r*(n+1)=2^r*(4*(4*(shape i).start a+3)) := by
    obtain ⟨_,u,raw,orig⟩ := src
    rw [orig,raw];ring
  have test : companion i a<n ↔ 3^r*(companion i a+1)<2^r*(4*(4*(shape i).start a+3)) := by
    rw [←eq,Nat.mul_lt_mul_left (by positivity)]
    omega
  rw [test]
  exact ⟨fun h => by_contra fun bad => (not_lt_of_ge neg) (monotone (by omega) h),
    fun h => monotone h pos⟩

theorem discharge {i : Fin 6} {a n r : ℕ} (src : Source ((shape i).start a) n r)
    (small : r≤ceiling i) : Settled n := by
  obtain ⟨unit,value,joined⟩ := link i a
  obtain ⟨l,b,_⟩ := entry i a
  apply via src _ _ ((cheaper src).mpr small) unit joined
  · exact ⟨_,0,l.trans value.symm⟩
  · exact ⟨_,0,b.trans (congrArg up value.symm)⟩

end CollatzMarks.Bridge
