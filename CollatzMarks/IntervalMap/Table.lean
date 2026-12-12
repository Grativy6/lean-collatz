import CollatzMarks.IntervalMap.Deadline

/-! An exact finite test at ordinary deadline 18. The target positions
9, 14, 16 exclude slides to 1 through 9. The positions 27 and 31
exclude 15 through 26. In between, 14, 16 and 25 force one ratio. -/
namespace CollatzMarks.IntervalMap
open Reverse

def span (r L : ℕ) := (Finset.range L).image (fun k => r+k)

@[simp] theorem member {x r L : ℕ} : x∈span r L ↔ r≤x ∧ x<r+L := by
  simp only [span,Finset.mem_image,Finset.mem_range]
  exact ⟨fun ⟨k,l,v⟩ => by omega,fun _ => ⟨x-r,by omega,by omega⟩⟩

abbrev row (r : ℕ) := span r 17

namespace Trial
def codes (i j y : ℕ) : List ℤ :=
  (List.range 17).filterMap fun k =>
    let x := 27+k
    let a := oddMoves x i
    let b := oddMoves y j
    if (collatzStep^[i]) x=(collatzStep^[j]) y ∧ 2^(19-i)*6^a<2^(19-j)*6^b then
      some ((a:ℤ)-b)
    else none

def valid (i j : ℕ) : Prop :=
  (∀ c ∈ codes i j 9, c ∈ codes i j 14 → c ∉ codes i j 16) ∧
  (∀ c ∈ codes i j 27, c ∉ codes i j 31) ∧
  (∀ c ∈ codes i j 14, c ∈ codes i j 16 → c ∈ codes i j 25 → i=16 ∧ j=18 ∧ c= -1)

instance (i j : ℕ) : Decidable (valid i j) := by unfold valid;infer_instance

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem closed (i j : ℕ) (li : i≤18) (lj : j≤18) (limit : i=18 ∨ j=18) : valid i j := by
  have h : ∀ a : Fin 19, valid 18 a.val ∧ valid a.val 18 := by decide +kernel
  rcases limit with rfl|rfl
  · exact (h ⟨j,by omega⟩).1
  exact (h ⟨i,by omega⟩).2

theorem code_of_hit {A B i j a b s : ℕ} (ok : Transfer (row 27) (row s) A B 18)
    (drop : B<A) (li : i≤18) (lj : j≤18) (limit : i=18 ∨ j=18)
    (ref : RateEq A B 18 i j a b) (y : ℕ) (mem : y∈row s) :
    (a:ℤ)-b ∈ codes i j y := by
  obtain ⟨x,hx,edge⟩ := ok y mem
  obtain ⟨hit,odds⟩ := (at_limit (by omega) li lj limit ref).mp edge
  have rate := ref.replace odds
  rw [member] at hx
  refine List.mem_filterMap.mpr ⟨x-27,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [show 27+(x-27)=x by omega,if_pos ⟨hit,rate.drop drop⟩]
  congr 1;omega

theorem forced {A B s : ℕ} (ok : Transfer (row 27) (row s) A B 18)
    (drop : B<A) (lo : 0<s) (hi : s<27) : 10≤s ∧ s≤14 ∧ A*2=B*3 := by
  obtain ⟨_,_,edge⟩ := ok s (member.mpr (by omega))
  obtain ⟨i,li,j,lj,limit,_,ref⟩ := edge.boundary
  have test := closed i j li lj limit
  have get := code_of_hit ok drop li lj limit ref
  have low : 10≤s := by
    by_contra! no
    exact test.1 _ (get 9 (member.mpr (by omega))) (get 14 (member.mpr (by omega)))
      (get 16 (member.mpr (by omega)))
  have high : s≤14 := by
    by_contra! no
    exact test.2.1 _ (get 27 (member.mpr (by omega))) (get 31 (member.mpr (by omega)))
  obtain ⟨l,r,delta⟩ := test.2.2 _ (get 14 (member.mpr (by omega)))
    (get 16 (member.mpr (by omega))) (get 25 (member.mpr (by omega)))
  refine ⟨low,high,?_⟩
  have h : RateEq A B 18 i j 0 1 := ref.replace (by omega)
  rw [l,r] at h
  norm_num [RateEq] at h
  omega

end Trial
end CollatzMarks.IntervalMap
