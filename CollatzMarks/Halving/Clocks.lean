import CollatzMarks.Halving.Launch

/-! All clocks here count ordinary Collatz moves. This is a
meeting above the original start on the long branch. -/
namespace CollatzMarks.Halving
open IntervalMap PairArrival Second Entrance ExitBudget Reverse
variable {p n r s h d j : ℕ}

theorem Stage.finish (q : Stage n r s) (live : 2≤s) (both : Double n r s) :
    let x := 4*endValue (base n r) 1
    (collatzStep^[2*s]) x=peak n r s/2 ∧ oddMoves x (2*s)=s-1 := by
  let w := base n r
  let z := endValue w 1
  have two : (collatzStep^[2]) (4*z)=z ∧ oddMoves (4*z) 2=0 := by
    have e : collatzStep (4*z)=2*z := by
      rw [collatzStep,if_pos (by rw [Nat.even_iff];omega)];omega
    have a : collatzStep (2*z)=z := by simp [collatzStep]
    exact ⟨by change collatzStep (collatzStep (4*z))=_;rw [e,a],
      by simp [oddMoves,oddUpdate,e,show 4*z%2=0 by omega]⟩
  obtain ⟨_,v,_,_,_,_,_,b,_⟩ := q.param
  have run : 2^(s-1)∣w+1 := ⟨v,b⟩
  have run' := (pow_dvd_pow 2 (show 1≤s-1 by omega)).trans run
  have step : 2*(s-1)=2+2*(s-2) := by omega
  have suffix : (collatzStep^[2*(s-2)]) z=branch n r s := by
    unfold branch endValue
    rw [step,Nat.add_comm 2,Function.iterate_add_apply]
    rfl
  have ct := rise_count run
  rw [step,oddMoves_add,rise_count run'] at ct
  change 1+oddMoves z (2*(s-2))=_ at ct
  obtain ⟨odd,eq,origin⟩ := q.odd_parent both
  have last : (collatzStep^[2]) (branch n r s)=peak n r s/2 ∧
      oddMoves (branch n r s) 2=1 := by
    rw [origin,eq]
    refine ⟨?_,by simp [oddMoves,oddUpdate,collatzStep,odd]⟩
    change collatzStep (collatzStep (2*goal n r s))=_
    rw [show collatzStep (2*goal n r s)=goal n r s by simp [collatzStep]]
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  change (collatzStep^[2*s]) (4*z)=_ ∧ oddMoves (4*z) (2*s)=_
  rw [show 2*s=2+(2*(s-2)+2) by omega,oddMoves_add,two.1,two.2,zero_add,oddMoves_add,
    suffix,last.2,Nat.add_comm 2,Function.iterate_add_apply,two.1,
    Nat.add_comm (2*(s-2)),Function.iterate_add_apply,suffix,last.1]
  exact ⟨rfl,by omega⟩

theorem Stage.clocks (q : Stage n r s) (length : r=2*h+1) (live : 2≤s)
    (width : 2^d*2^(h+2)<3^d) (tag : 3^d∣seed n h+1) (both : Double n r s) :
    let p := visitor n h d
    let j := 2*d+5*h+6+2*s
    0<p ∧ p<n ∧ (collatzStep^[j]) p=(collatzStep^[time r s+1]) n ∧
    oddMoves p j=oddMoves n (time r s+1)+d := by
  obtain ⟨pos,lt,hit,bill⟩ := q.access length live width tag
  obtain ⟨tail,cost⟩ := q.finish live both
  obtain ⟨_,_,arrive,pay⟩ := q.height
  dsimp only
  rw [oddMoves_add,hit,bill,cost,pay,Nat.add_comm (2*d+5*h+6),
    Function.iterate_add_apply,hit,tail,arrive]
  exact ⟨pos,lt,rfl,by omega⟩

end CollatzMarks.Halving
