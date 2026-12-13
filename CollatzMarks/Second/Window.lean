import CollatzMarks.Second.Shapes

/-! Move the observer to the start of the second climb and keep
the original comparison p<n. Each added odd step has one unused
incoming edge. The extra halving after it adds no choices. -/
namespace CollatzMarks.Second
open Entrance IntervalMap PairArrival ExitBudget Reverse Mirror
open private raised from CollatzMarks.ExitBudget.Carry
variable {p n r s i d : ℕ}

theorem travel (turn : Turn n r) (i : ℕ) :
    Seen p n d (2*r+1+i) ↔ Seen p (halfway n r) (r+d) i := by
  obtain ⟨u,base,odd,_⟩ := turn
  obtain ⟨go,pay⟩ := after base odd
  change (collatzStep^[2*r+1]) n=halfway n r at go
  rw [at_last,at_last,oddMoves_add,pay,go,Nat.add_comm (2*r+1),Function.iterate_add_apply,go]
  rw [show r+oddMoves (halfway n r) i+d=oddMoves (halfway n r) i+(r+d) by omega]

theorem fork (h : Runs n r (s+1)) (small : p<n) :
    Seen p (halfway n r) (r+d) (2*(s+1)) ↔
      Seen p (halfway n r) (r+d) (2*s) ∨ Side p n r (s+1) d := by
  let x := halfway n r
  let y := peak n r (s+1)
  have left : n≤x := (sizes h.turn h.first).1
  have prior := (pow_dvd_pow 2 (Nat.le_succ s)).trans h.next
  have big := left.trans (raised prior)
  have top := (branch h.next)
  obtain ⟨odd,rel,atNext,_⟩ := top
  have price : oddMoves x (2*s+1)=s+1 := by
    rw [oddMoves,rise_count prior,oddUpdate,if_neg (by change ((collatzStep^[2*s]) x)%2=1 at odd;omega)]
  change (collatzStep^[2*s+1]) x=2*y at atNext
  change 3*(collatzStep^[2*s]) x+1=2*y at rel
  rw [last_even (small.trans_le left) h.next]
  constructor
  · intro yes
    by_contra! no
    have clear := no.1
    rw [at_last,rise_count prior] at clear
    rw [at_last,atNext,price] at yes
    have before := (blocks small).mpr clear
    have side : Stops n (r+(s+1)+d) (4*y) p := (blocks small).mpr no.2
    have avoid := before.join (d:=s+(r+d)) (by
      rw [rel,show 2*(2*y)=4*y by ring,show s+(r+d)+1=r+(s+1)+d by omega]
      exact side) big
    rw [rel,show s+(r+d)+1=s+1+(r+d) by omega] at avoid
    exact (blocks small).mp avoid yes
  rintro (old|new)
  · exact old.extend (by omega)
  rw [at_last,atNext,price]
  obtain ⟨j,hit,bill⟩ := new
  change (collatzStep^[j]) p=4*y at hit
  refine ⟨j+1,?_,?_⟩
  · rw [Function.iterate_succ_apply',hit]
    simp [collatzStep,Nat.even_iff];omega
  rw [oddMoves,hit,oddUpdate,if_pos (by omega)]
  omega

theorem into_rise (t : Turn n r) (long : 2≤r) (live : 1≤s)
    (run : 2^s∣halfway n r+1) (small : p<n) :
    Seen p n d (2*r+1+2*s) ↔
      Seen p n d (2*r+3) ∨ ∃ i, 2 ≤ i ∧ i≤s ∧ Side p n r i d := by
  induction s,live using Nat.le_induction with
  | base =>
    rw [show 2*r+1+2*1=2*r+3 by omega]
    exact (or_iff_left (fun ⟨_,a,b,_⟩ => by omega)).symm
  | succ s ok ih =>
    have prev := (pow_dvd_pow 2 (Nat.le_succ s)).trans run
    have next : Runs n r (s+1) := ⟨t,long,by omega,run⟩
    rw [travel t,fork next small,←travel t,ih prev]
    constructor
    · rintro ((a|⟨i,l,h,b⟩)|c)
      · exact .inl a
      · exact .inr ⟨i,l,by omega,b⟩
      exact .inr ⟨s+1,by omega,le_rfl,c⟩
    rintro (a|⟨i,l,h,b⟩)
    · exact .inl (.inl a)
    by_cases last : i=s+1
    · subst i;exact .inr b
    exact .inl (.inr ⟨i,l,by omega,b⟩)

theorem no_extension (t : Turn n r) (long : 2≤r) (live : 1≤s)
    (run : 2^s∣halfway n r+1) (small : p<n) (few : d≤r+1) :
    Seen p n d (2*r+1+2*s) ↔ Seen p n d (2*r+3) := by
  rw [into_rise t long live run small,or_iff_left]
  rintro ⟨i,l,h,hit⟩
  obtain ⟨_,_,_,_,_,shape,pay,_⟩ :=
    extract ⟨t,long,l,(pow_dvd_pow 2 h).trans run⟩ small hit
  have := shape.first_bound pay
  omega

end CollatzMarks.Second
