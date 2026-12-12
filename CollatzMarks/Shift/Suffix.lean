import CollatzMarks.Shift.SecondTarget
import CollatzMarks.Shift.RisePrice

/-! The two cost-thirteen return constructors have different inverse
trees. The first twelve reversed odd moves are frozen by the ternary
residue. Remove them before testing a smaller start against the origin. -/
namespace CollatzMarks.ShiftPrice.Swap
open TernaryPrice Reverse SharpRise

inductive Kind where
  | a | b
deriving DecidableEq, Repr

def addend : Kind → ℕ
  | .a => 355313
  | .b => 401393

def root : Kind → ℕ
  | .a => 377821
  | .b => 380935

/-- p is the odd parent of the swapped right side. n is the original
start. Each allowed kind determines its own additive term. -/
structure Link (kind : Kind) (n p : ℕ) : Prop where
  big : 4478976<n
  odd : n%2=1
  ternary : n%27 ∈ Guards.ternary
  endOdd : p%2=1
  eq : 2^19*p=3^12*n+addend kind

theorem Link.high {kind n p} (link : Link kind n p) : n<p := by
  have := link.eq
  have := link.big
  norm_num at *
  omega

theorem Link.residue {kind n p} (link : Link kind n p) :
    p ≡ root kind [MOD 3^12] := by
  apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime (3^12) (2^19))
  rw [link.eq,Nat.add_comm]
  exact (show addend kind+3^12*n ≡ addend kind [MOD 3^12] from Nat.add_mul_mod_self_left _ _ _).trans
    (by cases kind <;> decide)

theorem Link.no_eleven {kind n p} (link : Link kind n p) : ¬ Direct p 11 := by
  have high := link.big.trans link.high
  have read := decide_direct link.endOdd high.le gap_small (by decide : 11≤7620)
  rw [accepts_congr (Nat.mod_modEq p _),accepts_congr (R:=11) link.residue] at read
  intro h
  have c := read.mpr h
  exact (by cases kind <;> decide +kernel : accepts (root kind) 11≠true) c

/-- The extra budget is at most six. In this range the logarithm of
3^(12+d) has integer part 19 plus the integer part for 3^d. -/
private theorem table (d : ℕ) (small : d≤6) :
    halves (d+12) ≤ d+22 ∧
    (19 < halves (d+12) → 2^(halves (d+12)-19)<3^d) := by
  interval_cases d <;> decide +kernel

private theorem split_visit {kind n p k} (link : Link kind n p) (cap : k≤6)
    (ok : Direct p (12+k)) :
    ∃ x y u v, x%3≠0 ∧ History 3 x u y ∧ u.length≤k ∧ History 3 y v p ∧
      v.length=12 ∧ v.sum≤22 ∧
      ∀ a, 0<a → v.sum=19+a → 2^(u.sum+a)<3^u.length := by
  obtain ⟨r,le,least⟩ := least_of_direct ok
  have many : 12≤r := by
    by_contra! low
    obtain ⟨x,lt,h,j,hit,cost⟩ := least.1
    exact link.no_eleven ⟨x,lt,h,j,hit,by omega⟩
  obtain ⟨x,lt,unit,w,h,len⟩ := least.path link.endOdd
  have cost := least.best (link.big.trans link.high).le gap_small (by omega) h lt unit len
  let u := w.take (r-12)
  let v := w.drop (r-12)
  have left : u.length+12=r := by unfold u;rw [List.length_take];omega
  have right : v.length=12 := by unfold v;rw [List.length_drop];omega
  have sum : u.sum+v.sum=halves (u.length+12) := by
    rw [left,←cost]
    exact w.sum_take_add_sum_drop _
  have joined : u++v=w := List.take_append_drop _ _
  obtain ⟨y,pre,post⟩ := history_append_iff.mp
    (show History 3 x (u++v) p from joined.symm ▸ h)
  have base := List.length_le_sum_of_one_le _ pre.cuts_positive
  obtain ⟨bound,rate⟩ := table u.length (by omega)
  refine ⟨x,y,u,v,unit,pre,by omega,post,right,by omega,?_⟩
  intro a pos total
  rw [show u.sum+a=halves (u.length+12)-19 by omega]
  exact rate (by omega)

private theorem tail_a {n p y : ℕ} {v : List ℕ} (link : Link .a n p)
    (h : History 3 y v p) (len : v.length=12) (small : v.sum≤22) :
    (v.sum=21 ∧ y=4*n-3) ∨ (v.sum=22 ∧ y=8*n-5) ∨ (v.sum=22 ∧ y=8*n+1) := by
  have mem := candidate_of_history h len (b:=10) small link.residue
  rw [show candidates 12 10 (root .a) =
    [[2,1,2,1,2,1,2,1,4,1,2,2],[1,3,2,1,2,1,2,1,4,1,2,2],[2,1,2,1,2,1,2,1,2,3,1,4]]
    by decide +kernel,List.mem_cons,List.mem_cons,List.mem_singleton] at mem
  have eq := link.eq
  norm_num [addend] at eq
  rcases mem with rfl|rfl|rfl <;> have f := h.affine <;>
    norm_num [numerator,offset] at f ⊢ <;> omega

private theorem tail_b {n p y : ℕ} {v : List ℕ} (link : Link .b n p)
    (h : History 3 y v p) (len : v.length=12) (small : v.sum≤22) :
    (v.sum=22 ∧ y=8*n+1) ∨ (v.sum=22 ∧ y=8*n+3) := by
  have mem := candidate_of_history h len (b:=10) small link.residue
  rw [show candidates 12 10 (root .b) =
    [[2,1,2,1,2,1,2,1,1,1,6,2],[1,2,1,2,1,2,1,2,2,1,3,4]]
    by decide +kernel,List.mem_cons,List.mem_singleton] at mem
  have eq := link.eq
  norm_num [addend] at eq
  rcases mem with rfl|rfl <;> have f := h.affine <;>
    norm_num [numerator,offset] at f ⊢ <;> omega

theorem prefix_a {n p k : ℕ} (link : Link .a n p) (cap : k≤6) (hit : Direct p (12+k)) :
    Reach n (4*n-3) k ∨ Reach n (8*n-5) k ∨ Reach n (8*n+1) k := by
  obtain ⟨x,y,u,v,unit,h,cost,post,len,small,rate⟩ := split_visit link cap hit
  have := link.big
  rcases tail_a link post len small with ⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · exact .inl (Saves.reach (a:=2) ⟨link.odd,h.end_odd,by omega,by norm_num;omega,by norm_num;omega⟩
      ⟨x,u,unit,h,cost,rate 2 (by decide) a⟩)
  · exact .inr (.inl (Saves.reach (a:=3) ⟨link.odd,h.end_odd,by omega,by norm_num;omega,by norm_num;omega⟩
      ⟨x,u,unit,h,cost,rate 3 (by decide) a⟩))
  · exact .inr (.inr (Saves.reach (a:=3) ⟨link.odd,h.end_odd,by omega,by norm_num;omega,by norm_num;omega⟩
      ⟨x,u,unit,h,cost,rate 3 (by decide) a⟩))

theorem impossible_b {n p : ℕ} (link : Link .b n p) : ¬Direct p 18 := by
  intro hit
  obtain ⟨x,y,u,v,unit,h,cost,post,len,small,rate⟩ :=
    split_visit (k:=6) link (by decide) hit
  have := link.big
  rcases tail_b link post len small with ⟨a,rfl⟩|⟨a,rfl⟩
  · have reach : Reach n (8*n+1) 6 := Saves.reach (a:=3)
      ⟨link.odd,h.end_odd,by omega,by norm_num;omega,by norm_num;omega⟩
      ⟨x,u,unit,h,cost,rate 3 (by decide) a⟩
    simpa using (plus_one link.odd link.big link.ternary 6 le_rfl).mp reach
  · have reach : Reach n (8*n+3) 6 := Saves.reach (a:=3)
      ⟨link.odd,h.end_odd,by omega,by norm_num;omega,by norm_num;omega⟩
      ⟨x,u,unit,h,cost,rate 3 (by decide) a⟩
    simpa using (plus_three link.odd link.big link.ternary 6 le_rfl).mp reach

end CollatzMarks.ShiftPrice.Swap
