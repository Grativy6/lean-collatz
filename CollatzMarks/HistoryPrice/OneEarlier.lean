import CollatzMarks.Cluster.Terminal

/-! Prices on the original left exit. A single incoming edge can improve
an eligible minimum only in classes the ternary tests already exclude. -/
namespace CollatzMarks.Receiver
open Cluster Wide Origin Roll

/-- Only these six residues are needed. They occur in the existing
two-, four- and six-odd reverse tests. -/
def Clear (n : ℕ) : Prop :=
  n%27≠13 ∧ n%27≠22 ∧ n%243≠10 ∧ n%243≠91 ∧
  n%2187≠1162 ∧ n%2187≠1891

theorem clear_of_screen {n : ℕ} (ok : n%27 ∈ Guards.ternary)
    (prev : TernaryPrice.extra n=false) : Clear n := by
  have prior := (Guards.ternary_iff n).mp ok
  have a : n%243 ∉ TernaryPrice.fresh 4 := by
    intro h
    simp [TernaryPrice.extra,h] at prev
  have b : n%2187 ∉ TernaryPrice.fresh 6 := by
    intro h
    simp [TernaryPrice.extra,h] at prev
  rw [TernaryPrice.at4] at a
  rw [TernaryPrice.at6] at b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a b
  unfold Clear
  omega

private theorem cap {x w k : ℕ} (eq : jump x=w) (raw : ¬ 3^(k+1) ∣ 4*w+1) :
    index x≤2*k := by
  have hi := bound (n:=x) ⟨eq,rfl⟩
  suffices rank w≤k by omega
  by_contra! more
  apply raw
  rw [(factors w).1]
  exact (pow_dvd_pow _ more).trans (dvd_mul_right _ _)

private theorem first {x a : ℕ} (ok : Clear (24*a+7)) (u : x%3≠0)
    (eq : jump x=36*a+11) : 24*a+7≤x := by
  obtain ⟨h1,h2,_⟩ := ok
  have hi := cap (k:=3) eq (by norm_num;omega)
  obtain ⟨z,p,h⟩ := (ticket ..).mp (And.intro eq rfl : jump x=36*a+11 ∧ index x=index x)
  generalize index x=t at hi p h
  interval_cases t <;> norm_num at p h <;> omega

private theorem fourth {x a : ℕ} (ok : Clear (108*a+55)) (u : x%3≠0)
    (eq : jump x=288*a+146) : 108*a+55≤x := by
  obtain ⟨h1,h2⟩ := ok.2.2.2.2
  have hi := cap (k:=5) eq (by norm_num;omega)
  obtain ⟨z,p,h⟩ := (ticket ..).mp (And.intro eq rfl : jump x=288*a+146 ∧ index x=index x)
  generalize index x=t at hi p h
  interval_cases t <;> norm_num at p h <;> omega

private theorem fifth {x a : ℕ} (ok : Clear (324*a+91)) (u : x%3≠0)
    (eq : jump x=648*a+182) : 324*a+91≤x := by
  obtain ⟨h1,h2,_⟩ := ok.2.2
  have hi := cap (k:=4) eq (by norm_num;omega)
  obtain ⟨z,p,h⟩ := (ticket ..).mp (And.intro eq rfl : jump x=648*a+182 ∧ index x=index x)
  generalize index x=t at hi p h
  interval_cases t <;> norm_num at p h <;> omega

theorem by_family (i : Fin 6) (a : ℕ) (ok : Clear ((shape i).old a)) :
    (shape i).old a ≤ priceAt 1 ((shape i).start a) := by
  have u := (rooted 1 ((shape i).start a)).1
  have eq : jump (priceAt 1 ((shape i).start a))=jump (right ((shape i).start a)) :=
    best_jump _
  fin_cases i <;> norm_num [shape,Shape.old,Shape.start] at ok u eq ⊢
  · have row : jump (right (16*a+4))=36*a+11 :=
      ((ticket _ _ 1).mpr ⟨48*a+15,by norm_num;omega,by unfold right;norm_num;omega⟩).1
    exact first ok u (eq.trans row)
  · unfold Clear at ok;omega
  · unfold Clear at ok;omega
  · have row : jump (right (128*a+64))=288*a+146 :=
      ((ticket _ _ 1).mpr ⟨384*a+195,by norm_num;omega,by unfold right;norm_num;omega⟩).1
    exact fourth ok u (eq.trans row)
  · have row : jump (right (128*a+35))=648*a+182 :=
      ((ticket _ _ 5).mpr ⟨96*a+27,by norm_num;omega,by unfold right;norm_num;omega⟩).1
    exact fifth ok u (eq.trans row)
  · unfold Clear at ok;omega

theorem one_minimum {q n r : ℕ} (src : Source q n r) (ok : Clear n) :
    read q 0 1=n := by
  have le := (stable src (Path.stop q) (k:=0) rfl (by decide : 0≤1)).1
  apply le.antisymm
  obtain ⟨j,hj,p,b,h,path,offer⟩ := (options ..).mp (available q 0 1)
  rw [←offer]
  cases path with
  | stop => rw [priceAt,if_pos (by decide),recovered src]
  | @step p b h w j u v z e tail =>
    have zero : j=0 := by omega
    subst j
    cases tail
    obtain ⟨i,a,s,rfl,_,_,lands⟩ := e
    have same := (inverse ..).mp lands
    rw [Origin.unique src] at same
    have tag := (Prod.mk.inj (Option.some.inj same)).1
    rw [tag] at ok ⊢
    exact by_family i a ok

theorem unchanged {q d : ℕ} (live : TernaryPrice.Ray.retain d q) :
    read q 0 1=Exit.start q :=
  one_minimum ((exact_source ..).mp (Exit.read_source live.1))
    (clear_of_screen live.1.2.2.2.1 live.2)

end CollatzMarks.Receiver
