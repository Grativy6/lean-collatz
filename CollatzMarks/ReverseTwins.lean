import CollatzMarks.FirstMeeting
import CollatzMarks.DeepAncestors
import CollatzMarks.ReverseMinimum

/-! Direct ancestry on the home 236201 + 4478976k. No finite
remainder of the index determines whether a smaller checkpoint reaches
the start itself. A whole subprogression of positive cases can lie
in the same residue as the negative first example. -/

namespace CollatzMarks.Reverse

def home (k : ℕ) : ℕ := 236201 + 4478976*k

def HasAncestor (n : ℕ) : Prop := ∃ p < n, p%12=5 ∧ Visits p n

theorem no_ancestor_zero : ¬ HasAncestor (home 0) := by
  rintro ⟨p,hp,h5,j,hj⟩
  exact first_possible_meeting.1 0 (by decide) p hp h5 j hj.symm

/-- Every progression of quotient indices contains an infinite progression
of direct successes. The witnesses can depend on the index. -/
theorem inside_every_progression (a : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ k h : ℕ, ∀ t : ℕ, HasAncestor (home (a+m*(k+3^h*t))) := by
  have hA : home a % 12 = 5 := by
    rw [home,show 4478976*a=12*(373248*a) by ring,Nat.add_mul_mod_self_left]
  have hB : 12 ∣ 4478976*m := (by decide : 12 ∣ 4478976).trans (dvd_mul_right _ _)
  obtain ⟨k,h,hall⟩ := direct_subprogression hA hB (Nat.mul_pos (by decide) hm)
  refine ⟨k,h,fun t ↦ ?_⟩
  rw [show home (a+m*(k+3^h*t))=home a+4478976*m*(k+3^h*t) by unfold home;ring]
  exact hall t

/-- Room A's projection to five. The shadow could only be 1, whose orbit
does not contain 5. This needs no spare ternary digit. -/
theorem depth_above_five {n p r u j : ℕ} (hn : n%2=1) (he : n=5+3^r*u)
    (hp : p%12=5) (hl : p<n) (visit : (collatzStep^[j]) p=n) :
    r < oddMoves p j := by
  obtain ⟨w,h,len,_⟩ := history_of_visit (by omega) hn visit
  by_contra! cheap
  have fact : n=5+3^w.length*(3^(r-w.length)*u) := by
    rw [← Nat.mul_assoc,← pow_add,Nat.add_sub_of_le (by omega),he]
  obtain ⟨x,hx,h4,hist,_⟩ := project_four h hp hl (by decide : 5%2=1) fact
  have one : x=1 := by omega
  rw [one] at hist
  exact loop_avoids (by decide : 4<5) _ hist.ordinary

/-- Ternary proximity to any failed direct target forces expensive paths.
We use that the grid step contains exactly seven factors of three. -/
theorem expensive_near_failure {a k p j : ℕ} (fail : ¬HasAncestor (home a))
    (hp : p%12=5) (hl : p<home (a+k)) (visit : (collatzStep^[j]) p=home (a+k))
    {d : ℕ} (hd : 3^d ∣ k) : d+7 ≤ oddMoves p j := by
  have h5 (i : ℕ) : home i%12=5 := by
    rw [home,show 4478976*i=12*(373248*i) by ring,Nat.add_mul_mod_self_left]
  have hn := h5 (a+k)
  obtain ⟨w,hw,hcount,_⟩ := history_of_visit (by omega) (by omega) visit
  by_contra! low
  obtain ⟨u,hu⟩ := hd
  let v := 3^(d+7-w.length)*(2048*u)
  have hv : 3 ∣ v := (dvd_pow_self 3 (by omega : d+7-w.length ≠ 0)).trans (dvd_mul_right _ _)
  have he : home (a+k) = home a+3^w.length*v := by
    dsimp [v]
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega), hu, pow_add]
    unfold home
    ring
  obtain ⟨x,hx,hx5,hh⟩ := project_smaller hw hp hl (h5 a) he hv
  exact fail ⟨x,hx,hx5,_,hh.ordinary⟩

/-- An entire family indistinguishable from k=0 modulo a given m
has direct ancestors, and every successful reverse path there requires
at least d+7 odd updates. There is no bound on its even steps. -/
theorem hard_twins {m : ℕ} (hm : 0 < m) (d : ℕ) :
    ∃ b s : ℕ, 0 < s ∧ ∀ t : ℕ, let k := b + s*t
      k%m=0 ∧ HasAncestor (home k) ∧
        ∀ p < home k, p%12=5 → ∀ j : ℕ, (collatzStep^[j]) p = home k →
          d+7 ≤ oddMoves p j := by
  let M := m * 3^d
  have hM : 0 < M := Nat.mul_pos hm (Nat.pow_pos (by decide))
  obtain ⟨b,h,hall⟩ := inside_every_progression 0 hM
  refine ⟨M*b,M*3^h,Nat.mul_pos hM (Nat.pow_pos (by decide)),?_⟩
  intro t
  let k := M*b + M*3^h*t
  have hk : k=M*(b+3^h*t) := by dsimp [k];ring
  have hmod : m ∣ k := by rw [hk]; exact (dvd_mul_right _ (3^d)).trans (dvd_mul_right _ _)
  have hd : 3^d ∣ k := by rw [hk]; exact (dvd_mul_left _ m).trans (dvd_mul_right _ _)
  have good : HasAncestor (home k) := by rw [hk]; simpa only [Nat.zero_add] using hall t
  refine ⟨Nat.dvd_iff_mod_eq_zero.mp hmod,good,?_⟩
  intro p hl hp j hit
  exact expensive_near_failure no_ancestor_zero hp (by simpa using hl) (by simpa using hit) hd

/-- Even all digits modulo a chosen finite modulus cannot decide
direct ancestry throughout this home. -/
theorem no_residue_decider {m : ℕ} (hm : 0 < m) :
    ¬∃ f : ℕ → Prop, ∀ k, HasAncestor (home k) ↔ f (k%m) := by
  rintro ⟨f,hf⟩
  obtain ⟨b,s,_,allGood⟩ := hard_twins hm 0
  obtain ⟨he,hpos,_⟩ := allGood 0
  apply no_ancestor_zero
  apply (hf 0).mpr
  rw [Nat.zero_mod,← he]
  exact (hf _).mp hpos

end CollatzMarks.Reverse
