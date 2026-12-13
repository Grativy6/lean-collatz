import CollatzMarks.Second.Control

/-! Both outcomes occur at arbitrarily large starts, even fixing
the exact two run lengths, the surplus and a positive component. -/
namespace CollatzMarks.Second
open IntervalMap PairArrival Entrance

theorem both {z r s : ℕ} (pos : 0<z) (long : 2≤r) (live : 2≤s) (B : ℕ) :
    ∃ x>B, ∃ y>B, Runs x r s ∧ Runs y r s ∧
      ¬2^(s+1)∣halfway x r+1 ∧ ¬2^(s+1)∣halfway y r+1 ∧
      Meet x z ∧ Meet y z ∧ Later x r (6*(r+s)) ∧ ¬Later y r (6*(r+s)) := by
  obtain ⟨x,big,a,stop,link,p,hp,lt,hit⟩ := realize pos long live (supply r live) B
  obtain ⟨y,high,b,no,connect,miss⟩ := unresolved pos long live (6*(r+s)) B
  refine ⟨x,big,y,high,a,b,stop,no,link,connect,?_,miss⟩
  have bound : 1≤s := by omega
  exact ⟨s,bound,a.next,p,hp,lt,(into_rise a.turn long bound a.next lt).mpr
    (.inr ⟨s,live,le_rfl,hit⟩)⟩

/-- No rule which chooses a finite allowance from just the two
lengths settles all starts. The missed part still represents
every positive orbit component. -/
theorem remaining {r s : ℕ} (long : 2≤r) (live : 2≤s) (cost : ℕ → ℕ → ℕ) (B : ℕ) :
    CollatzTarget ↔ ∀ n>B, Runs n r s → ¬2^(s+1)∣halfway n r+1 →
      ¬Later n r (cost r s) → ReachesOne n := by
  constructor
  · exact fun all _ big _ _ _ => all _ (by omega)
  intro test z pos
  obtain ⟨n,big,runs,stop,meet,miss⟩ := unresolved pos long live (cost r s) B
  exact meet.reachesOne_iff.mp (test n big runs stop miss)

theorem next_halving {n r s : ℕ} (turn : Turn n r) (long : 2≤r)
    (live : 1≤s) (div : 2^s∣halfway n r+1) (short : r≤3)
    (exit : peak n r s%4=0) :
    ∃ p>0, p<n ∧ (collatzStep^[2*r+1+(2*s+1)]) n=(collatzStep^[2*s]) p := by
  obtain ⟨size,par,left,_⟩ := sizes turn long
  obtain ⟨u,base,odd,side⟩ := turn
  have first := (ExitBudget.after base odd).1
  change (collatzStep^[2*r+1]) n=halfway n r at first
  have hi : 2≤r := long
  have large : 3≤n := by
    have := (pow_dvd_pow 2 hi).trans (show 2^r∣n+1 from ⟨u,base⟩)
    norm_num at this;omega
  have below : halfway n r/2<n := by
    have endpt := ExitBudget.end_eq base
    interval_cases r <;> norm_num at base endpt <;> omega
  let w := halfway n r
  let p := w/2
  have eq : w=2*p+1 := by unfold p w;omega
  have run := div
  change 2^s∣w+1 at run
  change ExitBudget.endValue w s%4=0 at exit
  refine ⟨p,by unfold p w;omega,below,?_⟩
  rw [Nat.add_comm,Function.iterate_add_apply,first]
  change (collatzStep^[2*s+1]) w=_
  rw [eq] at run exit ⊢
  obtain ⟨j,rfl⟩ : ∃ j, s=j+1 := ⟨s-1,by omega⟩
  have ratio := AfterTurn.adjacent run
  conv_lhs => rw [Function.iterate_succ_apply']
  conv_rhs => rw [Nat.mul_succ,Function.iterate_succ_apply' collatzStep (2*j+1),
    Function.iterate_succ_apply' collatzStep (2*j)]
  change collatzStep (ExitBudget.endValue (2*p+1) (j+1))=
    collatzStep (collatzStep (ExitBudget.endValue p j))
  simp only [collatzStep,Nat.even_iff]
  split_ifs <;> omega

end CollatzMarks.Second
