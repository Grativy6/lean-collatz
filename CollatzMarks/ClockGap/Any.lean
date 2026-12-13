import CollatzMarks.ClockGap.Window

/-! Compare a single numerical meeting with a meeting that remains
valid on an arithmetic subprogression. Inside the fall one scan answers
every such query for the selected family, with both clocks free. -/
namespace CollatzMarks.ClockGap
open Side
variable {r k s t i j : ℕ}

theorem not_before (pick : selected r k t) (hit : together (home t) (visitor t) i) :
    20+2*r < i := by
  by_contra! early
  have no := (delayed pick).1 _ (smaller t).1 (smaller t).2
  exact no ⟨_,early,_,hit.1,hit.2.trans_le (by omega)⟩

theorem along (pick : selected r k t) (long : 3≤r) (le : s<width r) :
    together (home t) (visitor t) (whenAt r s) ↔
      ∃ a, 0<a ∧ a≤s ∧ locate r=some (r+a) := by
  classical
  constructor
  · intro now
    have stop : ∃ i, together (home t) (visitor t) i := ⟨_,now⟩
    have yes := Nat.find_spec stop
    have hi := Nat.find_min' stop now
    have lo := not_before pick yes
    let a := Nat.find stop - (20+2*r)
    have start : fresh (home t) (visitor t) (Nat.find stop) :=
      ⟨yes,fun _ h => Nat.find_min stop h⟩
    have eq : whenAt r a=Nat.find stop := by unfold a whenAt;omega
    have bounds : 0<a ∧ a≤s := by unfold whenAt at hi;unfold a;omega
    refine ⟨a,bounds.1,bounds.2,(reports pick long bounds.1 (bounds.2.trans_lt le)).mpr ?_⟩
    rwa [eq]
  rintro ⟨a,pos,small,tag⟩
  exact forwards ((reports pick long pos (small.trans_lt le)).mp tag).1
    (by unfold whenAt;omega)

def common (r k i j : ℕ) :=
  ∀ t, selected r k t → matchAt t i j

theorem from_family (h : common r k i j) (pick : selected r k t) : persistent t i j :=
  ⟨2^(r+(width r+2))*3^k,by positivity,fun m => h _ (every_lift pick m)⟩

theorem decides (long : 3≤r) (le : s<width r) :
    common r k (whenAt r s) j ↔
    j=whenAt r s+15 ∧ ∃ a, 0<a ∧ a≤s ∧ locate r=some (r+a) := by
  constructor
  · intro h
    obtain ⟨t,pick⟩ := choose_both r k
    obtain ⟨eq,yes⟩ := (stable_iff ..).mp (from_family h pick)
    exact ⟨eq,(along pick long le).mp yes⟩
  rintro ⟨rfl,hit⟩ _ pick
  exact ((along pick long le).mpr hit).1.symm

theorem throughout (long : 3≤r) (le : s<width r) (pick : selected r k t) :
    persistent t (whenAt r s) j ↔ common r k (whenAt r s) j := by
  rw [stable_iff,decides long le,along pick long le]

end CollatzMarks.ClockGap
