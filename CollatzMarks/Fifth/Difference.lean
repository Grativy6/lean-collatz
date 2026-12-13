import CollatzMarks.Fifth.Cuts

/-! Enumerate only the branches where the new tree can accept
and the old tree can still reject. Digits arrive low trit first. -/
namespace CollatzMarks.Fifth
open Across MovingCut

def fresh : ℕ → Tree → Tree → List ℕ
  | 0,t,u => if t.read 0 && !u.read 0 then [0] else []
  | _+1,.none,_ => []
  | _+1,_,.all => []
  | d+1,t,u =>
    let part := fun j => (fresh d (t.next j) (u.next j)).map (fun k => j+3*k)
    part 0 ++ part 1 ++ part 2

private theorem extend (d r n : ℕ) (t u : Tree) (hr : r<3)
    (hyp : ∀ t u q, q ∈ fresh d t u ↔ q<3^d ∧ t.read q=true ∧ u.read q=false) :
    n ∈ (fresh d (t.next r) (u.next r)).map (fun k => r+3*k) ↔
      n%3=r ∧ n<3^(d+1) ∧ t.read n=true ∧ u.read n=false := by
  rw [List.mem_map,pow_succ']
  constructor
  · rintro ⟨k,h,rfl⟩
    rw [hyp,Tree.next_read _ hr,Tree.next_read _ hr] at h
    exact ⟨by omega,by omega,h.2⟩
  rintro ⟨same,small,ht,hu⟩
  have eq : r+3*(n/3)=n := by omega
  refine ⟨n/3,?_,eq⟩
  rw [hyp,Tree.next_read _ hr,Tree.next_read _ hr,eq]
  exact ⟨by omega,ht,hu⟩

theorem exact_difference (d : ℕ) (t u : Tree) (q : ℕ) :
    q ∈ fresh d t u ↔ q<3^d ∧ t.read q=true ∧ u.read q=false := by
  induction d generalizing t u q with
  | zero =>
    by_cases z : q=0
    · subst q; simp [fresh]
    simp [fresh,z,show ¬q<1 by omega]
  | succ d ih =>
    have all (v w : Tree) :
        (q ∈ (fresh d (v.next 0) (w.next 0)).map (fun k => 0+3*k) ++
          (fresh d (v.next 1) (w.next 1)).map (fun k => 1+3*k) ++
          (fresh d (v.next 2) (w.next 2)).map (fun k => 2+3*k)) ↔
        q<3^(d+1) ∧ v.read q=true ∧ w.read q=false := by
      rw [List.mem_append,List.mem_append,extend _ _ _ _ _ (by decide) ih,
        extend _ _ _ _ _ (by decide) ih,extend _ _ _ _ _ (by decide) ih]
      have digit : q%3=0 ∨ q%3=1 ∨ q%3=2 := by omega
      tauto
    cases t <;> cases u <;> first | exact all _ _ | simp [fresh,Tree.read]

def extra5 := (search 17 3 0 49).join ((search 15 5 0 197).join (search 14 6 0 397))
def extra6 := (search 15 5 0 193).join (search 13 7 0 773)

def fifthCodes : List ℕ := [113742,160398,383472,265374,501570,107910,285057,462204,
  521253,451269,243018,329202,209511,395178,5420]
def sixthCodes : List ℕ := [182913]

end CollatzMarks.Fifth
