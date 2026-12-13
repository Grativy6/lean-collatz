import CollatzMarks.FiveExit.Cost

/-! Inspect the compatible incoming words, sharing their final segments.
At remaining depth l the current point y satisfies

    3^a * (115 * 2^l * y) + e = 3^(a + earlier odds) * u + offset.

Undoing a halving leaves e alone. An odd predecessor adds one term
to e and must pass one more ternary congruence. -/
namespace CollatzMarks.FiveExit
open Thin
open private odds_next from CollatzMarks.Thin

structure Cut where
  width : ℕ
  turns : ℕ
  offset : ℕ
  credit : ℕ
  margin : ℕ
  base : ℕ

variable {t : Cut} {l p h j u a e b : ℕ}

def Good (t : Cut) (u p a h : ℕ) :=
  cost u p≠0 ∧ 144^a*cost u p≤t.credit*2^h*49^a

def Cut.tree (t : Cut) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,h,a,e =>
    let v := charge (e/3^a) (t.offset/3^a)
    decide ((v≠0 ∧ 144^a*v≤t.credit*2^h*49^a) ∨
      (a+1=t.turns ∧ e=t.offset+3^a*283))
  | l+1,h,a,e =>
    let b := e+3^a*(115*2^l)
    decide (2*3^a≤t.margin*2^h) && t.tree l (h+1) a e &&
      (b%3^(a+1) != t.offset%3^(a+1) || t.tree l (h+1) (a+1) b)

private theorem trit (eq : 3^a*p+b=3^(a+j)*u+t.offset) :
    b%3^a=t.offset%3^a := by
  rw [pow_add,Nat.mul_assoc] at eq
  have same := congrArg (· % 3^a) eq
  simpa only [Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod] using same

theorem Cut.follow (ok : t.tree l h a e=true) (le : j≤l)
    (eq : 3^a*(115*2^l*((shortcut^[j]) p))+e=3^(a+odds j p)*u+t.offset) :
    ∃ b, t.tree (l-j) (h+j) (a+odds j p) b=true ∧
      3^(a+odds j p)*(115*2^(l-j)*p)+b=3^(a+odds j p)*u+t.offset := by
  induction j generalizing l h a e with
  | zero =>
    exact ⟨e,ok,eq⟩
  | succ j ih =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l≠0)
    rw [Cut.tree] at ok
    simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at ok
    rw [odds_next,Function.iterate_succ_apply'] at eq
    rw [odds_next]
    let y := (shortcut^[j]) p
    by_cases even : y%2=0
    · have step : 2*shortcut y=y := by rw [shortcut,if_pos even];omega
      rw [oddUpdate,if_pos even,add_zero,pow_succ 2,←Nat.mul_assoc 115,Nat.mul_assoc (115*2^l),step] at eq
      rw [oddUpdate,if_pos even,add_zero,Nat.succ_sub_succ_eq_sub,←Nat.add_assoc,
        Nat.add_right_comm h j]
      exact ih ok.1.2 (by omega) eq
    have step : 2*shortcut y=3*y+1 := by rw [shortcut,if_neg even];omega
    let b := e+3^a*(115*2^l)
    have next : 3^(a+1)*(115*2^l*((shortcut^[j]) p))+b =
        3^(a+1+odds j p)*u+t.offset := by
      rw [oddUpdate,if_neg even,←Nat.add_assoc,Nat.add_right_comm a (odds j p)] at eq
      rw [←eq,pow_succ 2,←Nat.mul_assoc 115,Nat.mul_assoc (115*2^l),step]
      unfold b y
      rw [pow_succ]
      ring
    have take := ok.2.resolve_left (not_not.mpr (trit next))
    rw [oddUpdate,if_neg even,Nat.succ_sub_succ_eq_sub,←Nat.add_assoc h,
      Nat.add_right_comm h j,←Nat.add_assoc a,Nat.add_right_comm a (odds j p)]
    exact ih take (by omega) next

theorem entry (ok : t.tree t.width 0 0 0=true)
    (eq : 115*2^t.width*((shortcut^[t.width]) p)=3^(odds t.width p)*u+t.offset) :
    Good t u p (odds t.width p) t.width ∨
      (odds t.width p+1=t.turns ∧ u=115*p+283) := by
  obtain ⟨b,leaf,rel⟩ := Cut.follow ok (le_refl t.width) (p:=p) (u:=u) (by simpa using eq)
  simp only [Nat.sub_self,Nat.zero_add,pow_zero,mul_one,Cut.tree,decide_eq_true_eq] at leaf rel
  let a := odds t.width p
  have sum : 115*p+b/3^a=u+t.offset/3^a := by
    have h := congrArg (· / 3^a) rel
    rw [Nat.mul_add_div (by positivity : 0<3^a),Nat.mul_add_div (by positivity : 0<3^a)] at h
    exact h
  have same : cost u p=charge (b/3^a) (t.offset/3^a) := by
    unfold cost
    rw [←charge_shift u _ (t.offset/3^a),←charge_shift (b/3^a) (t.offset/3^a) (115*p),
      Nat.add_comm (b/_),Nat.add_comm (t.offset/_),sum]
  rcases leaf with yes|⟨old,back⟩
  · left;unfold Good;rw [same];exact yes
  right
  refine ⟨old,Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^a) ?_⟩
  rw [back] at rel
  rw [Nat.mul_add]
  unfold a
  omega

theorem short_rate (ok : t.tree t.width 0 0 0=true)
    (le : h<t.width) (eq : 115*2^t.width*((shortcut^[h]) p)=3^(odds h p)*u+t.offset) :
    2*3^(odds h p)≤t.margin*2^h := by
  obtain ⟨b,node,_⟩ := Cut.follow ok le.le (p:=p) (u:=u) (by simpa using eq)
  rw [show t.width-h=t.width-h-1+1 by omega,Cut.tree] at node
  simp only [Nat.zero_add,Bool.and_eq_true,decide_eq_true_eq] at node
  exact node.1.1

end CollatzMarks.FiveExit
