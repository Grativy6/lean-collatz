import CollatzMarks.HistoryPrice.Cutoffs

/-! A two-swap improvement is decided from the original n.
No swap clock, target parameter or later trajectory is needed. -/
namespace CollatzMarks.Receiver
open Origin Wide Cluster Roll

/-- A row in the inverse table. i is the last letter of the
forward history and j is its first letter. -/
def Line (n : ℕ) (i j : Fin 6) (a b s : ℕ) :=
  n=(shape i).old a ∧ Source ((shape i).start a) ((shape j).old b) s

def wins (n : ℕ) := ∃ i j a b s, Line n i j a b s ∧
    probe ((shape j).start b) (cutoff i j-s)

private theorem arrive {q r a : ℕ} {i : Fin 6}
    (src : Source q ((shape i).old a) r) :
    ∃ b h, Edge ((shape i).start a) b h q := by
  have le : (shape i).shift≤r := by
    by_cases pos : r=0
    · subst r
      obtain ⟨_,u,raw,eq⟩ := src
      norm_num at raw
      fin_cases i <;> norm_num [shape,Shape.old] at eq ⊢ <;> omega
    · fin_cases i <;> norm_num [shape] <;> omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' le
  exact ⟨_,_,edge ((inverse ..).mpr (Origin.unique src))⟩

private theorem route {x p q b h u v n r : ℕ}
    (src : Source q n r) (first : Edge x b h p) (last : Edge p u v q) :
    ∃ i j a c s, Line n i j a c s ∧ (shape j).start c=x := by
  obtain ⟨i,a,d,rfl,_,_,toQ⟩ := last
  obtain ⟨j,c,t,rfl,_,_,toP⟩ := first
  have same := (inverse ..).mp toQ
  rw [Origin.unique src] at same
  exact ⟨i,j,a,c,_,⟨(Prod.mk.inj (Option.some.inj same)).1,
    (exact_source ..).mp ((inverse ..).mp toP)⟩,rfl⟩

theorem by_two {n q r : ℕ} (src : Source q n r) (ok : Clean n) :
    read q 0 2<n ↔ wins n := by
  constructor
  · intro gain
    obtain ⟨j,le,p,b,h,path,cost⟩ := (options ..).mp (available q 0 2)
    have two : j=2 := by
      by_contra ne
      have earlier : read q 0 2 ∈ offers q 0 1 :=
        (options ..).mpr ⟨j,by omega,p,b,h,path,cost⟩
      have test := cheapest_offer earlier
      rw [one_minimum src ok.1] at test
      omega
    subst j
    cases path with
    | step first tail =>
      cases tail with
      | step second done =>
        cases done
        obtain ⟨i,k,a,c,s,⟨en,mid⟩,pEq⟩ := route src first second
        subst n p
        refine ⟨_,_,_,_,_,⟨rfl,mid⟩,?_⟩
        apply (cheaper_iff (threshold ok mid)).mp
        rw [←cost] at gain
        exact gain
  · rintro ⟨i,j,a,b,s,⟨rfl,mid⟩,low⟩
    obtain ⟨x,y,final⟩ := arrive src
    obtain ⟨l,m,initial⟩ := arrive mid
    have cheap := (cheaper_iff (threshold ok mid)).mpr low
    have path : Path ((shape j).start b) 2 (l+(x+0)) (m+(y+0)) q := .step initial (.step final (.stop _))
    have offer : best (27*(shape j).start b+20) ∈ offers q 0 2 :=
      (options ..).mpr ⟨2,le_rfl,_,_,_,path,rfl⟩
    exact lt_of_le_of_lt (cheapest_offer offer) cheap

theorem screened_iff {q d : ℕ} (prior : TernaryPrice.Ray.retain d q) :
    read q 0 2=Exit.start q ↔ ¬wins (Exit.start q) := by
  have same := unchanged prior
  have lower := decreasing (by decide : 1≤2) q 0
  rw [same] at lower
  have eq := by_two ((exact_source ..).mp (Exit.read_source prior.1)) (clean prior)
  rw [←eq]
  omega

end CollatzMarks.Receiver
