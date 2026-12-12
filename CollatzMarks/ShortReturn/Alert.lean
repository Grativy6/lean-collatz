import CollatzMarks.ShortReturn.Patterns
import CollatzMarks.HistoryPrice.Joined
import CollatzMarks.APath.Frontier

/-! At an odd state, a short reverse test can use the penultimate
ordinary state, even when the grouped clock has yet to sample again. -/
namespace CollatzMarks.ShortReturn
open Reverse Cluster Cluster.Repeated RunPair

/-- The ordinary rule halves an even number first. The other
possible immediate predecessor of 2y is odd and equals (2y−1)/3. -/
theorem one_step {n y : ℕ} (hi : n≤y) :
    (∃ p<n, collatzStep p=2*y) ↔ y%3=2 ∧ 2*y<3*n+1 := by
  constructor
  · rintro ⟨p,lt,h⟩
    simp only [collatzStep,Nat.even_iff] at h
    split at h <;> omega
  · rintro ⟨res,lt⟩
    refine ⟨(2*y-1)/3,by omega,?_⟩
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
    omega

theorem eligible_step {n y : ℕ} (hi : n≤y) :
    (∃ p<n, p%3≠0 ∧ collatzStep p=2*y) ↔
      (y%9=2 ∨ y%9=8) ∧ 2*y<3*n+1 := by
  constructor
  · rintro ⟨p,lt,u,h⟩
    simp only [collatzStep,Nat.even_iff] at h
    split at h <;> omega
  · rintro ⟨res,lt⟩
    refine ⟨(2*y-1)/3,by omega,by omega,?_⟩
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
    omega

/-- The [2,1,1] return has a two-group expression. Its last
ordinary update reaches the shared value 2y, followed by one halving. -/
theorem three (a : ℕ) :
    let p := 48*a+41
    let y := 81*a+71
    p%12=5 ∧ (collatzStep^[6]) p=2*y ∧ (collatzStep^[7]) p=y ∧
      oddMoves p 6=3 ∧ jump (jump p)=jump y := by
  let p := 48*a+41
  let z := 54*a+47
  let y := 81*a+71
  have start : jump p=z ∧ index p=3 := by
    apply (ticket p z 3).mpr
    exact ⟨24*a+21,by norm_num [z];omega,by norm_num [p];omega⟩
  have first : (collatzStep^[5]) p=z := by
    have h := clock p
    rw [start.2,start.1] at h
    exact h
  have child : collatzStep z=2*y := by
    rw [collatzStep,if_neg (by rw [Nat.even_iff];unfold z;omega)]
    unfold z y
    omega
  have afterTwo : (collatzStep^[2]) z=y := by
    change collatzStep (collatzStep z)=_
    rw [child]
    simp [collatzStep]
  have six : (collatzStep^[6]) p=2*y := by rw [Function.iterate_succ_apply',first,child]
  have seven : (collatzStep^[7]) p=y := by rw [Function.iterate_succ_apply',six];simp [collatzStep]
  have last : jump (jump p)=jump y := by
    rw [start.1,(odd_start (by unfold z;omega : z%2=1)).1,afterTwo]
  refine ⟨by omega,six,seven,?_,last⟩
  have count5 : oddMoves p 5=2 := by
    have step : History 3 p [2,1] z := history_of_affine (by decide) (by simp)
      (by unfold z;omega) (by norm_num [numerator,offset,p,z];omega)
    exact history_cost step
  change oddMoves p 6=3
  rw [oddMoves,count5,first,oddUpdate,if_neg (by unfold z;omega)]

def signals (n y : ℕ) :=
  y%2=1 ∧ (y<n ∨ ((y%9=2 ∨ y%9=8) ∧ 2*y<3*n+1) ∨ optionTwo n y ∨ optionThree n y)

/-- The lower bound needed by a least failure applies at every
visited odd observation, including ones inside a grouped move. -/
theorem forbidden {n y i : ℕ} (fail : LeastUnitFailure n)
    (observe : (collatzStep^[i]) n=y) : ¬signals n y := by
  have yn : y%3≠0 := by
    rw [←observe]
    clear observe
    induction i with
    | zero => exact fail.unit
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      simp only [collatzStep,Nat.even_iff]
      split <;> omega
  have large : n≤y :=
    fail.at_most yn (fun h => fail.bad ((reachesOne_iterate_iff n i).mp (observe.symm ▸ h)))
  rintro ⟨odd,early|via|two⟩
  · omega
  · obtain ⟨p,lt,un,h⟩ := (eligible_step large).mpr via
    exact fail.no_meeting lt un ⟨i,2,by
      change _=collatzStep (collatzStep p)
      rw [observe,h];simp [collatzStep]⟩
  · obtain ⟨p,t,lt,mark,h,_⟩ := (available odd large).mpr two
    exact fail.no_meeting lt (by omega) ⟨i,t,observe.trans h.symm⟩

end CollatzMarks.ShortReturn
