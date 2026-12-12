import CollatzMarks.Ternary.Admission

/-! Count only binary prefixes that extend safely and have not already
been covered by the other room's two paired families. -/
namespace CollatzMarks.TernaryPrice.Count
open Guards Mode Finset Thin PrefixCut
open private finish from_prefix totalFrom from CollatzMarks.Roll.JointCut
open private count_le from CollatzMarks.Window

private def weights (d : ℕ) := (List.range (d+1)).map finish

private theorem entry (n d : ℕ) :
    (if Guards.read 9 n d=free ∧ 43≤odds d n then 1 else 0) =
      evaluate 9 d n (weights d) := by
  have small : odds d n < d+1 := Nat.lt_succ_of_le (count_le _ _)
  rw [evaluate,lookup,weights,List.getElem?_map,List.getElem?_range small]
  cases Guards.read 9 n d <;> simp [Row.get,finish]

theorem strong_card (d : ℕ) : (strong d).card = total 9 d (weights d) := by
  rw [strong,card_filter,total_eq]
  exact sum_congr rfl (fun n _ ↦ entry n d)

private def fixed (r t : ℕ) := (range (2^t)).filter fun i ↦
  Guards.read 9 (child r i) (18+t)=free ∧ 43≤odds (18+t) (child r i)

private theorem fixed_card {r : ℕ} (hr : PrefixCut.seed r) (t : ℕ) :
    (fixed r t).card=totalFrom t (weights (18+t)) := by
  rw [fixed,card_filter,from_prefix hr]
  exact sum_congr rfl (fun i _ ↦ entry (child r i) (18+t))

/-- The overlap count is exact on this strong subset, so it can safely
be removed before the ternary lifting. -/
private theorem prefixed {r : ℕ} (hr : PrefixCut.seed r) (t : ℕ) :
    ((strong (18+t)).filter fun x ↦ x%2^18=r).card=totalFrom t (weights (18+t)) := by
  rw [←fixed_card hr]
  have small : r<2^18 := by unfold PrefixCut.seed at hr;omega
  symm
  apply card_bij (fun i _ ↦ child r i)
  · intro i hi
    obtain ⟨mem,ok⟩ := mem_filter.mp hi
    have size := Nat.mul_le_mul_left (2^18) (mem_range.mp mem)
    rw [Nat.mul_succ] at size
    have lt : child r i<2^(18+t) := by unfold child;rw [pow_add];omega
    have rem : child r i%2^18=r := by rw [child,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr lt,ok⟩,rem⟩
  · intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel eq)
  · intro n hn
    obtain ⟨prior,res⟩ := mem_filter.mp hn
    obtain ⟨mem,ok⟩ := mem_filter.mp prior
    have lt : n/2^18<2^t := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rw [Nat.mul_comm,←pow_add]
      exact mem_range.mp mem
    have eq : child r (n/2^18)=n := by rw [child,←res,Nat.mod_add_div]
    exact ⟨_,mem_filter.mpr ⟨mem_range.mpr lt,by rw [eq];exact ok⟩,eq⟩

private theorem paired_card (t : ℕ) :
    ((strong (18+t)).filter paired).card = 2*totalFrom t (weights (18+t)) := by
  let s := strong (18+t)
  let l := s.filter fun n ↦ n%2^18=183295
  let r := s.filter fun n ↦ n%2^18=236031
  have parts : s.filter paired=l ∪ r := by
    ext n
    simp only [l,r,mem_filter,mem_union,paired,PrefixCut.seed,and_or_left]
  have sep : Disjoint l r := disjoint_left.mpr fun _ hl hr ↦
    (by decide : (183295:ℕ) ≠ 236031) ((mem_filter.mp hl).2.symm.trans (mem_filter.mp hr).2)
  have cl : l.card=_ := prefixed (r:=183295) (.inl rfl) t
  have cr : r.card=_ := prefixed (r:=236031) (.inr rfl) t
  change (s.filter paired).card=_
  rw [parts,card_union_of_disjoint sep,cl,cr,Nat.two_mul]

theorem usable_card (t : ℕ) :
    (usable (18+t)).card=total 9 (18+t) (weights (18+t))-2*totalFrom t (weights (18+t)) := by
  have sum := card_filter_add_card_filter_not (s:=strong (18+t)) paired
  rw [paired_card,strong_card] at sum
  exact (Nat.sub_eq_of_eq_add' sum.symm).symm

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

theorem count62 : (usable 62).card=1342320811509719 := by
  rw [show 62=18+44 by decide,usable_card]
  decide +kernel

theorem count61 : (usable 61).card=455787272551043 := by
  rw [show 61=18+43 by decide,usable_card]
  decide +kernel

theorem count59 : (usable 59).card=45335943352414 := by
  rw [show 59=18+41 by decide,usable_card]
  decide +kernel

end CollatzMarks.TernaryPrice.Count
