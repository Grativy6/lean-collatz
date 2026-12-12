import CollatzMarks.Shift.Suffix

/-! The cheaper two comparison targets on the first return give
actual parents below n, with exact prices 16 or 18. -/
namespace CollatzMarks.ShiftPrice.Swap
open Reverse TernaryPrice

private theorem first_suffix {n p : ℕ} (link : Link .a n p) :
    History 3 (4*n-3) [2,1,2,1,2,1,2,1,4,1,2,2] p := by
  have eq := link.eq
  have high := link.big
  norm_num [addend] at eq
  apply history_of_affine (by decide) (by decide) link.endOdd
  norm_num [numerator,offset]
  omega

private theorem second_suffix {n p : ℕ} (link : Link .a n p) :
    History 3 (8*n-5) [1,3,2,1,2,1,2,1,4,1,2,2] p := by
  have eq := link.eq
  have high := link.big
  norm_num [addend] at eq
  apply history_of_affine (by decide) (by decide) link.endOdd
  norm_num [numerator,offset]
  omega

private theorem join {n p z k : ℕ} {w : List ℕ}
    (prefixHit : Reach n z k) (last : History 3 z w p) (length : w.length=12) :
    Reach n p (12+k) := by
  obtain ⟨x,lt,u,j,hit,c⟩ := prefixHit
  refine ⟨x,lt,u,j+(w.length+w.sum),?_,?_⟩
  · rw [Nat.add_comm,Function.iterate_add_apply,hit,last.ordinary]
  · rw [oddMoves_add,hit,history_cost last];omega

def options (n R : ℕ) : Prop :=
  (16≤R ∧ early4 n) ∨ (18≤R ∧ (early6 n ∨ late6 n))

instance (n R : ℕ) : Decidable (options n R) := by
  unfold options early4 early6 late6
  infer_instance

private theorem need {n p R : ℕ} (link : Link .a n p) (lim : R≤18) (h : Direct p R) :
    options n R := by
  have cap : R-12≤6 := by omega
  have larger : Direct p (12+(R-12)) := by
    obtain ⟨x,lt,u,j,hit,c⟩ := h
    exact ⟨x,lt,u,j,hit,by omega⟩
  rcases prefix_a link cap larger with x|x|x
  · rcases (early link.odd link.big link.ternary _ cap).mp x with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨by omega,b⟩
    · exact .inr ⟨by omega,.inl b⟩
  · rcases (late link.odd link.big link.ternary _ cap).mp x with ⟨_,impossible⟩|⟨a,b⟩
    · contradiction
    · exact .inr ⟨by omega,.inr b⟩
  · have := (plus_one link.odd link.big link.ternary _ cap).mp x
    simp at this

theorem sufficient {n p R : ℕ} (link : Link .a n p) (lim : R≤18)
    (h : options n R) : Reach n p R := by
  have le : R-12≤6 := by omega
  have yes : Reach n p (12+(R-12)) := by
    rcases h with ⟨enough,mem⟩|⟨enough,mem|mem⟩
    · exact join ((early link.odd link.big link.ternary _ le).mpr
        (.inl ⟨by omega,mem⟩)) (first_suffix link) rfl
    · exact join ((early link.odd link.big link.ternary _ le).mpr
        (.inr ⟨by omega,mem⟩)) (first_suffix link) rfl
    · exact join ((late link.odd link.big link.ternary _ le).mpr
        (.inr ⟨by omega,mem⟩)) (second_suffix link) rfl
  have ge : 12≤R := by unfold options at h;omega
  rwa [Nat.add_sub_of_le ge] at yes

theorem below {kind n p R} (link : Link kind n p)
    (h : Reach n p R) : Direct p R := by
  obtain ⟨x,lt,u,j,hit,c⟩ := h
  exact ⟨x,lt.trans link.high,u,j,hit,c⟩

/-- With the earlier ternary restriction, below p and below n give
exactly the same Boolean answers through price eighteen in family A. -/
theorem all_prices {n p R : ℕ} (link : Link .a n p) (lim : R≤18) :
    (Direct p R ↔ options n R) ∧ (Reach n p R ↔ options n R) :=
  ⟨⟨need link lim,fun h ↦ below link (sufficient link lim h)⟩,
    ⟨fun h ↦ need link lim (below link h),sufficient link lim⟩⟩

def Exact (n p r j : ℕ) :=
  (∃ x<n, x%3≠0 ∧ (collatzStep^[j]) x=p ∧ oddMoves x j=r) ∧
  ∀ x<p, x%3≠0 → ∀ t, (collatzStep^[t]) x=p → r≤oddMoves x t ∧ j≤t

private theorem clock {n p r : ℕ} (link : Link .a n p)
    (lim : r≤18) (positive : options n r) (cheaper : ∀ t<r, ¬options n t) :
    Exact n p r (time r) := by
  have least : Least p r := ⟨(all_prices link lim).1.mpr positive,
    fun b lt ok ↦ cheaper b lt (need link (by omega) ok)⟩
  have big := (link.big.trans link.high).le
  obtain ⟨x,lt,unit,t,hit,price⟩ := sufficient link lim positive
  obtain ⟨b,q,w,eq,good,path,cost,_⟩ := normalize link.endOdd unit hit
  have small := (Nat.le_mul_of_pos_left q (Nat.two_pow_pos b)).trans_lt (eq.symm.trans_lt lt)
  have prior := small.trans link.high
  have minPrice : w.length=r := by
    have := (least.halves_lower prior good path).1
    omega
  have minTime := least.best big gap_small (by omega) path prior good minPrice
  have atTime := path.ordinary
  have count := history_cost path
  rw [minTime,minPrice] at atTime count
  refine ⟨⟨q,small,good,atTime,count⟩,?_⟩
  intro z belowP u j tie
  obtain ⟨lower,steps,_⟩ :=
    (TernaryPrice.first_both link.endOdd big gap_small least (by omega)).2 z belowP u j tie
  exact ⟨lower,(Nat.add_le_add_right lower _).trans steps⟩

theorem at16 {n p : ℕ} (link : Link .a n p) (mem : early4 n) : Exact n p 16 41 := by
  have h := clock link (by decide : 16≤18) (.inl ⟨le_rfl,mem⟩)
    (by intro t lt;unfold options;omega)
  rwa [show time 16=41 by decide] at h

theorem at18 {n p : ℕ} (link : Link .a n p) (skip : ¬early4 n) (mem : early6 n ∨ late6 n) :
    Exact n p 18 46 := by
  have h := clock link (by decide : 18≤18) (.inr ⟨le_rfl,mem⟩)
    (by intro t lt; exact fun h ↦ lt.not_ge (h.resolve_left (fun k ↦ skip k.2)).1)
  rwa [show time 18=46 by decide] at h

end CollatzMarks.ShiftPrice.Swap
