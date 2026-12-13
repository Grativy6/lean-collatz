import CollatzMarks.Halving.Launch

/-! The first seven-step rise has an aligned ternary class on
which the extra halving switches the answer at surplus nine. -/
namespace CollatzMarks.Halving
open IntervalMap PairArrival Second Entrance ExitBudget Reverse
variable {n m r s d : ℕ}

structure Aligned (n s : ℕ) : Prop where
  stage : Stage n 7 s
  live : 2≤s
  large : 2^13*3^9≤n
  tag : n%19683=12301

theorem Aligned.before (a : Aligned n s) : ¬Later n 7 9 := by
  have q := a.stage
  have miss : flags 9 15 n=false := by
    rw [flags,show 3^9=19683 by decide,a.tag]
    decide +kernel
  intro later
  have early : HasLater n 7 s 9 := by
    obtain ⟨p,pos,small,go⟩ := q.before.mp later
    refine ⟨p,pos,small,?_⟩
    change Seen p n 9 (time 7 s)
    rwa [at_last,q.height.1,q.height.2.1]
  have old := (nothing_before ⟨q.turn,q.long,a.live,q.run⟩ (by decide)).mp early
  have yes := (Entrance.classify (d:=9) (h:=15) q.turn q.long (by decide)
    a.large (by decide)).mp old
  rw [miss] at yes
  contradiction

theorem Aligned.div (a : Aligned n s) : 3^9∣seed n 3+1 := by
  have := a.tag
  unfold seed
  norm_num
  omega

theorem Aligned.switch (a : Aligned n s) : Extra n 7 s 9 ↔ Double n 7 s := by
  constructor
  · intro extra
    rcases a.stage.decision.mp extra with old|short|⟨both,_⟩
    · exact (a.before old).elim
    · omega
    exact both
  exact a.stage.rescue (h:=3) rfl a.live (by decide) a.div

theorem Aligned.reader (a : Aligned n s) :
    Extra n 7 s 9 ↔ (3^s*((3^7*((n+1)/128)+1)/2^(s+1)))%4=1 := by
  obtain ⟨u,v,init,_,scale,_,_,_,peak,_⟩ := a.stage.param
  rw [a.switch,init,show 2^7=128 by decide,Nat.mul_div_cancel_left _ (by decide),
    ←scale,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),←peak,Double]
  omega

end CollatzMarks.Halving
