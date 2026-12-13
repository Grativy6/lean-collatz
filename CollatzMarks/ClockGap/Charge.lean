import CollatzMarks.ClockGap.PriceRows

/-! The first entry costs nothing extra on the direct rows.
On the twelve-rise branch a different short visitor arrives
after seven steps and three odd updates. -/
namespace CollatzMarks.ClockGap
open Side
open Entrance (path)
variable {r k t d : ℕ}

theorem free12 (pick : selected 12 k t) : By t 0 51 := by
  obtain ⟨u,source⟩ := start_line (a:=718185430037) (by unfold selected;decide +kernel)
    (by decide) (forget pick)
  have pathN := path (s:=30) (x:=6433470609371657213) (a:=20) (y:=20891544376545640448)
    (by decide +kernel) (9172942848*u)
  have pathP := path (s:=4) (x:=6190087222680189761) (a:=2) (y:=3481924062757606741)
    (by decide +kernel) (592297667290202112*u)
  let p := 9476762676643233792*u+6190087222680189761
  have n : home t=2^30*(9172942848*u)+6433470609371657213 := by
    rw [source,line,Route.Line.value];unfold home;dsimp;ring
  rw [←n] at pathN
  rw [show 2^4*(592297667290202112*u)+6190087222680189761=p by unfold p;ring] at pathP
  change (collatzStep^[50]) _=_ ∧ Reverse.oddMoves _ 50=20 at pathN
  change (collatzStep^[6]) _=_ ∧ Reverse.oddMoves _ 6=2 at pathP
  have lt : p<home t := by unfold p;rw [n];omega
  have hit : (collatzStep^[7]) p=(collatzStep^[51]) (home t) := by
    rw [show 7=6+1 by decide,show 51=50+1 by decide,Function.iterate_succ_apply' _ 6,
      Function.iterate_succ_apply' _ 50,pathN.1,pathP.1]
    simp only [collatzStep,Nat.even_iff]
    split_ifs <;> omega
  refine ⟨p,lt,by unfold p;omega,51,le_rfl,7,hit,?_⟩
  conv_lhs => rw [show 7=6+1 by decide,Reverse.oddMoves,pathP.2]
  conv_rhs => rw [show 51=50+1 by decide,Reverse.oddMoves,pathN.2]
  unfold oddUpdate;split_ifs <;> omega

theorem free_direct (pick : selected r k t) (long : 3≤r) (le : r≤10) :
    By t 0 (whenAt r 5) := by
  rw [whenAt,show 5=upper r by unfold upper;omega]
  exact included pick long

theorem free_late (pick : selected r k t) (lo : 11≤r) (hi : r≤20) :
    By t 0 (whenAt r 11) := by
  rw [whenAt,show 11=upper r by unfold upper;omega]
  exact included pick (by omega)

end CollatzMarks.ClockGap
