import CollatzMarks.Across.Labels
import CollatzMarks.ClockGap.Survivors

/-! The direct search can be applied to every surviving binary
prefix. Higher binary information cannot sharpen its count. -/
namespace CollatzMarks.Across
open Finset LocalFloor Thin
variable {a d k t n : ℕ}

def score (a t d j : ℕ) :=
  wins (a%2187) (suffix (start a (t+2^d*j)))

theorem exact_hit (liveA : key a ∈ live) (t d j : ℕ) :
    score a t d j=true ↔ Direct (start a (t+2^d*j)) 12 := by
  have id := fixed a (t+2^d*j)
  have mem : key (start a (t+2^d*j)) ∈ live := by rw [id]; exact liveA
  have e : start a (t+2^d*j)%2187 = a%2187 := congrArg Prod.snd id
  rw [score,←e]; exact represents (marked mem)

def gone (a t d : ℕ) := (range 729).filter fun j => score a t d j=true

theorem uniform (a t d : ℕ) : (gone a t d).card = height (a%2187) := by
  rw [gone,card_filter,total]
  refine sum_bij (fun j _ => suffix (start a (t+2^d*j))) ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 729))
  · intro i hi j hj eq
    obtain ⟨u,_,unique⟩ := permute a t d (suffix (start a (t+2^d*j)))
      (Nat.mod_lt _ (by decide : 0 < 729))
    exact (unique i ⟨mem_range.mp hi,eq⟩).trans (unique j ⟨mem_range.mp hj,rfl⟩).symm
  · intro u hu
    obtain ⟨j,⟨low,eq⟩,_⟩ := permute a t d u (mem_range.mp hu)
    exact ⟨j,mem_range.mpr low,eq⟩
  · intro i _
    unfold score
    cases wins (a%2187) (suffix (start a (t+2^d*i))) <;> rfl

theorem left (liveA : key a ∈ live) (t d : ℕ) :
    138 ≤ ((range 729) \ gone a t d).card := by
  rw [card_sdiff_of_subset (show gone a t d ⊆ range 729 from filter_subset _ _),
    card_range,uniform]
  have cap : height (a%2187) ≤ 591 := (max_column liveA).1
  omega

theorem uncut (liveA : key a ∈ live) (t d : ℕ) :
    ∃ j < 729, label (start a (t+2^d*j)) ∈ remaining := by
  obtain ⟨j,h⟩ := card_pos.mp ((by decide : 0 < 138).trans_le (left liveA t d))
  obtain ⟨lo,out⟩ := mem_sdiff.mp h
  have missed : ¬score a t d j=true := fun yes => out (mem_filter.mpr ⟨lo,yes⟩)
  exact ⟨j,mem_range.mp lo,(keep _).mpr ⟨by rw [fixed];exact liveA,
    fun yes => missed ((exact_hit liveA t d j).mpr yes)⟩⟩

theorem every_parent (low : a < 4478976) (ok : key a ∈ live) (d : ℕ) :
    ∃ k < 729*2^d, label (start a k) ∈ remaining ∧
      start a (k%2^d) ∈ ClockGap.remainingCells d := by
  obtain ⟨t,small,pass⟩ := ClockGap.each_parent low ok d
  obtain ⟨j,range,leaves⟩ := uncut ok t d
  have high := Nat.mul_le_mul_left (2^d) (show j+1≤729 from range)
  rw [Nat.mul_succ,Nat.mul_comm (2^d) 729] at high
  exact ⟨_,by omega,leaves,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]; exact pass⟩

theorem return_of_direct (yes : Direct n 12) : LocalFloor.Return n := by
  obtain ⟨p,low,mark,j,hit,_⟩ := yes
  exact ⟨p,low,mark,0,j,hit.symm⟩

theorem least (bad : LeastFailingReturn n) : label n ∈ remaining := by
  refine (keep n).mpr ⟨keeps_minimum bad,fun hit => ?_⟩
  obtain ⟨p,low,mark,meet⟩ := return_of_direct hit
  exact bad.no_smaller_meeting low mark meet

theorem target : CollatzTarget ↔ ∀ n, label n ∈ remaining → Resolved n := by
  constructor
  · intro all n ok
    have := marked ((keep n).mp ok).1
    exact .inl (all n (by omega))
  intro done
  apply collatz_of_no_least_failing_return
  intro n bad
  rcases done n (least bad) with ⟨i,hit⟩|⟨p,low,mark,meet⟩
  · exact bad.avoids_one i hit
  exact bad.no_smaller_meeting low mark meet

end CollatzMarks.Across
