import CollatzMarks.Mirror.LastCut

/-! At price 52 the new unit enters at twice the first partner plus
one. Construct the two ordinary paths on the supplied original. -/
namespace CollatzMarks.Mirror.Seventeen
open Reverse
open private distinct from CollatzMarks.Mirror.Connect

private theorem lead52 {p j : ℕ} (eq : 81*(p+1)=16*(4*partner j+3)) :
    (collatzStep^[9]) p=2*partner j+1 ∧ oddMoves p 9=4 := by
  have div : 81∣4*partner j+3 := by omega
  obtain ⟨v,hv⟩ := div
  let x := 2*partner j+1
  let z := 54*v-1
  have init : p+1=2^3*(2*v) := by norm_num;omega
  have last : z+1=3^3*(2*v) := by unfold z;norm_num;omega
  obtain ⟨hit,bill⟩ := LongReturn.ones init last
  obtain ⟨endAt,paid⟩ := LongReturn.cut (a:=2) (p:=z) (x:=x) (by decide)
    (by unfold z x;norm_num;omega)
  constructor
  · rw [show 9=(1+2)+2*3 by decide,Function.iterate_add_apply,hit,endAt]
  rw [show 9=2*3+(1+2) by decide,oddMoves_add,hit,bill,paid]

/-- Mirror seed 545 enters one halving later than seed 273. -/
theorem second_tail (j : ℕ) :
    (collatzStep^[113]) (2*partner j+1)=target j ∧ oddMoves (2*partner j+1) 113=48 := by
  let x := 2*partner j+1
  let u := quotient j
  let v := 2*(9583670480+2^35*j)
  let z := 2^34*(4*u)-545
  let y := 3^17*u-1
  have a : x+1=2^31*v := by unfold x partner v;ring
  have b : z+1=3^31*v := by unfold z u v quotient;norm_num;omega
  obtain ⟨go,ct⟩ := LongReturn.ones a b
  have eq : y+1=3^17*u := by unfold y u quotient;norm_num;omega
  have bal : z+545=2^(51-17)*(4*u) := by unfold z u quotient;norm_num;omega
  obtain ⟨rest,counted⟩ := (opposite (x:=z) (t:=51) eq).mpr
    ⟨545,by decide,by decide +kernel,by decide +kernel,bal⟩
  have same : 4*y=target j := by unfold y target u quotient;norm_num;omega
  rw [same] at rest
  constructor
  · change (collatzStep^[51+2*31]) x=_
    rw [Function.iterate_add_apply,go,rest]
  change oddMoves x (2*31+51)=_
  rw [oddMoves_add,go,ct,counted]

theorem achieves52 {j p : ℕ} (eq : 81*(p+1)=16*(4*partner j+3)) (unit : p%3≠0) :
    UnitRoute j p 123 := by
  obtain ⟨go,ct⟩ := lead52 eq
  obtain ⟨last,price⟩ := second_tail j
  have small : p<source j := by
    have := (winner j).1
    clear * - eq this
    omega
  have endpoint : (collatzStep^[122]) p=target j := by
    rw [show 122=113+9 by decide,Function.iterate_add_apply,go,last]
  have done : (collatzStep^[123]) p=2*(collatzStep^[34]) (source j) := by
    rw [show 123=122+1 by decide,Function.iterate_succ_apply',endpoint,←target_eq,collatzStep,
      if_pos (by rw [Nat.even_iff];omega)]
    omega
  have budget : oddMoves p 123=52 := by
    rw [show 123=122+1 by decide,oddMoves,endpoint,←target_eq,oddUpdate,if_pos (by omega)]
    rw [show 122=9+113 by decide,oddMoves_add,go,ct,price]
  have run : 2^17∣source j+1 := ⟨quotient j,by rw [given,pow_zero,mul_one]⟩
  obtain ⟨odd,_,hit,_⟩ := branch (h:=16) run
  change ((collatzStep^[32]) (source j))%2=1 at odd
  have big : 4<2*(collatzStep^[34]) (source j) := by
    have h := target_eq j
    have targetBig : 8 < target j := by unfold target; norm_num; omega
    clear * - h targetBig
    omega
  refine ⟨small,unit,?_,budget.le⟩
  apply distinct (i:=32) (j:=122) hit done _ big (.inl (by decide))
  rw [endpoint,←target_eq];omega

end CollatzMarks.Mirror.Seventeen
