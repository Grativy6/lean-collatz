import CollatzMarks.ReverseTwins

/-! Three real inputs with the same surviving address, read by the existing
CLEAN PEACHES receipt tool. The minimum-cost answers here are mathematical
facts about the actual ordinary paths, including all possible reverse times. -/
namespace CollatzMarks.Reverse.Sample

def meeting (n : ℕ) := ∃ p < n, p%12=5 ∧ Meet n p

def minimumCost (n d : ℕ) : Prop :=
  (∃ p < n, p%12=5 ∧ ∃ j, (collatzStep^[j]) p=n ∧ oddMoves p j=d) ∧
    ∀ p < n, p%12=5 → ∀ j, (collatzStep^[j]) p=n → d ≤ oddMoves p j

theorem same_address (k : ℕ) : home k % 4478976=236201 := by
  rw [home,Nat.add_mul_mod_self_left]

private theorem minimum_gives_direct {n d : ℕ} (h : minimumCost n d) : HasAncestor n := by
  obtain ⟨p,hp,h5,j,hj,_⟩ := h.1
  exact ⟨p,hp,h5,j,hj⟩

private theorem direct_gives_meeting {n : ℕ} (h : HasAncestor n) : meeting n := by
  obtain ⟨p,hp,h5,j,hj⟩ := h
  exact ⟨p,hp,h5,0,j,hj.symm⟩

theorem first : meeting (home 0) ∧ ¬ HasAncestor (home 0) := by
  obtain ⟨_,hx,hp,hl,h5⟩ := first_possible_meeting
  exact ⟨⟨8417,hl,h5,42,1,hx.trans hp.symm⟩,no_ancestor_zero⟩

theorem second : minimumCost (home 3160) 14 := by
  obtain ⟨hp,hl,he,hc⟩ := direct_family 0
  refine ⟨⟨_,hl,hp,36,he,hc⟩,?_⟩
  intro p hl hp j hj
  by_contra! small
  exact small.ne (direct_at_most_fourteen (k:=3160) hp hl hj small.le).1

theorem third : minimumCost (home 8992) 15 := by
  refine ⟨⟨23545540265,by decide,by decide,38,by decide +kernel,by decide +kernel⟩,?_⟩
  intro p hl hp j hj
  by_contra! small
  have bad := (direct_at_most_fourteen (k:=8992) hp hl hj (by omega)).2.2
  exact (by decide : 8992%6561 ≠ 3160) bad

theorem board :
    (meeting (home 0) ∧ ¬HasAncestor (home 0)) ∧
    (meeting (home 3160) ∧ HasAncestor (home 3160) ∧ minimumCost (home 3160) 14) ∧
    (meeting (home 8992) ∧ HasAncestor (home 8992) ∧ minimumCost (home 8992) 15) :=
  ⟨first, ⟨direct_gives_meeting (minimum_gives_direct second),minimum_gives_direct second,second⟩,
    ⟨direct_gives_meeting (minimum_gives_direct third),minimum_gives_direct third,third⟩⟩

#print axioms board

end CollatzMarks.Reverse.Sample
