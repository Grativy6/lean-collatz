import CollatzMarks.Sparse
import CollatzMarks.Mirror.Product

/-! Bound a finite path to four for the rule which subtracts one.
Reflect a whole height band to use the positive parity count. -/

namespace CollatzMarks.Mirror
open Finset Thin
open private profile_shift from CollatzMarks.Window

private def fast (a : ℕ) := if a%2=0 then a/2 else (3*a-1)/2

/-- An odd observation is never skipped when an odd update and the
immediately following halving are paired. -/
private theorem kept {a x t : ℕ} (go : (minusStep^[t]) a=x) (odd : x%2=1) :
    ∃ i, (fast^[i]) a=x := by
  induction t using Nat.strong_induction_on generalizing a with
  | h t ih =>
    cases t with
    | zero => exact ⟨0,go⟩
    | succ t =>
      rw [Function.iterate_succ_apply] at go
      by_cases e : a%2=0
      · obtain ⟨i,h⟩ := ih t (by omega) go
        exact ⟨i+1,by rw [Function.iterate_succ_apply,fast,if_pos e];simpa [minusStep,e] using h⟩
      have even : minusStep a%2=0 := by rw [minusStep,if_neg e];omega
      cases t with
      | zero => simp only [Function.iterate_zero_apply] at go;omega
      | succ t =>
        rw [Function.iterate_succ_apply] at go
        obtain ⟨i,h⟩ := ih t (by omega) go
        have step : fast a=minusStep (minusStep a) := by
          rw [fast,if_neg e,minusStep,if_pos even,minusStep,if_neg e]
        exact ⟨i+1,by rw [Function.iterate_succ_apply,step,h]⟩

private theorem away (d x : ℕ) : x ≤ 2^d*(fast^[d]) x := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    have h : x≤2*fast x := by unfold fast;split <;> omega
    rw [Function.iterate_succ_apply,pow_succ',Nat.mul_assoc]
    exact h.trans (Nat.mul_le_mul_left _ (ih _))

private theorem clock {a l : ℕ} (ends : (fast^[l]) a=1)
    {i j : ℕ} (same : (fast^[i]) a=(fast^[j]) a) (high : 1<(fast^[i]) a) : i=j := by
  have once {u v : ℕ} (uv : u<v) (e : (fast^[u]) a=(fast^[v]) a) :
      (fast^[u]) a=1 := by
    have cycle : (fast^[v-u]) ((fast^[u]) a)=(fast^[u]) a := by
      rw [←Function.iterate_add_apply,Nat.sub_add_cancel uv.le,←e]
    have again := Function.iterate_fixed cycle l
    rw [←Function.iterate_mul,←Function.iterate_add_apply] at again
    have enough : l ≤ (v-u)*l+u := (Nat.le_mul_of_pos_left _ (by omega)).trans
      (Nat.le_add_right ..)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le enough
    rw [←again,hj,Nat.add_comm,Function.iterate_add_apply,ends]
    exact Function.iterate_fixed (by decide : fast 1=1) _
  rcases lt_trichotomy i j with lt|eq|gt
  · exact False.elim (high.ne (once lt same).symm)
  · exact eq
  · exact False.elim (high.ne (same.trans (once gt same.symm)).symm)

/-- Two complementary inputs have the same parity for d shortcuts.
Their opposite signs on the constant term cancel at each step. -/
private theorem reflect {x y m d : ℕ} (sum : x+y=2^d*m) :
    (fast^[d]) x+(shortcut^[d]) y=3^odds d y*m := by
  induction d generalizing x y m with
  | zero => simpa [odds,shortcutProfile] using sum
  | succ d ih =>
    rw [pow_succ',Nat.mul_assoc] at sum
    have step : fast x+shortcut y=2^d*(3^oddUpdate y*m) := by
      rw [Nat.mul_left_comm]
      unfold fast shortcut oddUpdate
      split_ifs <;> simp only [pow_zero,pow_one,one_mul] <;> omega
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih step,
      show odds (d+1) y=odds d (shortcut y)+oddUpdate y by rfl,pow_add,Nat.mul_assoc]

private theorem blocks (d m : ℕ) :
    ∑ y ∈ range (m*2^d), 2^odds d y = m*3^d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,Nat.succ_mul _ (3^d),sum_range_add,ih,←Sparse.mass d]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    rw [Nat.mul_comm m,odds,profile_shift]
    rfl

/-- On a path ending at 4, shift every odd state in the band by 13r
shortcuts. None can have reached 1 at that time. Low scores land in
a short interval injectively and the parity sum bounds high scores. -/
theorem mirror_band {a t : ℕ} (hit : (minusStep^[t]) a=4) (s : Finset ℕ)
    (onPath : ∀ x∈s, 3≤x ∧ x%2=1 ∧ ∃ i<t, (minusStep^[i]) a=x)
    (r : ℕ) (lo : ∀ x∈s, 8192^r≤x) (hi : ∀ x∈s, x<8192^(r+1)) :
    s.card ≤ 2*6561^(r+1) := by
  obtain ⟨l,ends⟩ := kept (a:=a) (t:=2+t) (x:=1)
    (by rw [Function.iterate_add_apply,hit];decide) (by decide)
  let d := 13*r
  let B := 8192*2^d
  let y (x : ℕ) := B-x
  have top (x : ℕ) (h : x∈s) : x<B := by
    unfold B d
    rw [pow_mul]
    exact (hi x h).trans_eq (pow_succ' 8192 r)
  have after (x : ℕ) (hx : x∈s) : 1 < (fast^[d]) x := by
    have bottom : 2^d≤x := by unfold d; rw [pow_mul]; exact lo x hx
    have above : 2^d<x := by
      obtain ⟨h,e,_⟩ := onPath x hx
      by_cases zero : d=0
      · rw [zero];omega
      have := dvd_pow_self 2 zero
      omega
    exact Nat.lt_of_mul_lt_mul_left (by rw [Nat.mul_one];exact above.trans_le (away d x))
  let cheap (x : ℕ) := odds d (y x) ≤ 8*r
  let low := s.filter cheap
  let high := s.filter fun x => ¬cheap x
  have few : low.card ≤ 8192*6561^r := by
    have maps : Set.MapsTo (fast^[d]) ↑low ↑(range (8192*6561^r)) := by
      intro x hx
      obtain ⟨mem,score⟩ := mem_filter.mp hx
      have sum : x+y x=2^d*8192 := by rw [Nat.mul_comm];unfold y;have := top x mem;omega
      have pos : 0<(shortcut^[d]) (y x) := by
        have initial : 0<y x := Nat.sub_pos_of_lt (top x mem)
        generalize y x=z at *
        clear * - initial d
        induction d with
        | zero => exact initial
        | succ i ih => rw [Function.iterate_succ_apply',shortcut];split <;> omega
      have bound := Nat.mul_le_mul_right 8192 (Nat.pow_le_pow_right (by decide : 0<3)
        (show odds d (y x) ≤ 8*r from score))
      rw [pow_mul 3 8,Nat.mul_comm _ 8192,Nat.mul_comm _ 8192] at bound
      apply mem_range.mpr
      exact (Nat.lt_add_of_pos_right pos).trans_le ((reflect sum).le.trans
        (by rw [Nat.mul_comm];exact bound))
    have inj : Set.InjOn (fast^[d]) ↑low := by
      intro x hx z hz eq
      obtain ⟨_,ox,i,_,xi⟩ := onPath x (mem_filter.mp hx).1
      obtain ⟨_,oz,j,_,zj⟩ := onPath z (mem_filter.mp hz).1
      obtain ⟨u,hu⟩ := kept xi ox
      obtain ⟨v,hv⟩ := kept zj oz
      have same : d+u=d+v := clock ends (by rw [Function.iterate_add_apply,
        Function.iterate_add_apply,hu,hv,eq]) (by
          rw [Function.iterate_add_apply,hu];exact after x (mem_filter.mp hx).1)
      rw [←hu,←hv,Nat.add_left_cancel same]
    simpa only [card_range] using card_le_card_of_injOn _ maps inj
  have rare : high.card ≤ 4096*6561^r := by
    have sub : high.image y ⊆ range B := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have := (onPath x (mem_filter.mp hx).1).1
      have := top x (mem_filter.mp hx).1
      apply mem_range.mpr
      unfold y;omega
    have inj : Set.InjOn y ↑high := by
      intro x hx z hz eq
      have := top x (mem_filter.mp hx).1
      have := top z (mem_filter.mp hz).1
      unfold y at eq;omega
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (8*r+1))
    calc
      _ = ∑ _x ∈ high, 2^(8*r+1) := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
      _ ≤ ∑ x ∈ high, 2^odds d (y x) := by
        apply sum_le_sum
        intro x hx
        exact Nat.pow_le_pow_right (by decide) (lt_of_not_ge (mem_filter.mp hx).2)
      _ = ∑ z ∈ high.image y, 2^odds d z := (sum_image (f:=fun z => 2^odds d z) inj).symm
      _ ≤ ∑ z ∈ range B, 2^odds d z :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
      _ = 8192*3^(13*r) := blocks d 8192
      _ ≤ 8192*(2^(8*r)*6561^r) := by
        rw [pow_mul,pow_mul,←mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [pow_succ];ring
  have sum : low.card+high.card=s.card := card_filter_add_card_filter_not cheap
  rw [pow_succ]
  omega

end CollatzMarks.Mirror
