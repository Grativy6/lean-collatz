import CollatzMarks.ExitBudget.Silence
import CollatzMarks.ExitBudget.Contact

/-! Propagate the step-33 decision to the end of a rise of arbitrary
length. Only the original index is fixed, never a common time bound. -/
namespace CollatzMarks.ExitBudget
open Reverse Mirror Mirror.Seventeen

variable {w n y k j r b : ℕ}

private theorem carry (zero : y%2=1 ∨ y%3=2) (big : n≤y) :
    Reach n y k ↔ Reach n (2*y) k := by
  constructor
  · rintro ⟨p,t,small,unit,go,ct⟩
    obtain _|t := t
    · rw [Function.iterate_zero_apply] at go;omega
    rw [Function.iterate_succ_apply',collatzStep] at go
    rw [oddMoves] at ct
    split at go
    · rename_i e
      rw [Nat.even_iff] at e
      exact ⟨p,t,small,unit,by omega,by omega⟩
    rename_i ne
    rw [Nat.even_iff] at ne;omega
  rintro ⟨p,t,small,unit,go,ct⟩
  refine ⟨p,t+1,small,unit,?_,?_⟩
  · rw [Function.iterate_succ_apply',go];simp [collatzStep]
  rw [oddMoves,go,oddUpdate,if_pos (by omega),add_zero]
  exact ct

theorem rise_count (run : 2^r∣n+1) : oddMoves n (2*r)=r := by
  have eq := row run
  obtain ⟨u,hu⟩ := run
  have last : (collatzStep^[2*r]) n+1=3^r*u := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r)
    rw [eq,hu,Nat.mul_left_comm]
  exact (LongReturn.ones hu last).2

private theorem raised (run : 2^r∣n+1) :
    n≤(collatzStep^[2*r]) n := by
  have h := Nat.mul_le_mul_right (n+1) (Nat.pow_le_pow_left (by decide : 2≤3) r)
  rw [←row run] at h
  have := Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos _)
  omega

/-- The observation just after the forced halving has no new parent. -/
theorem pair_end (run : 2^(r+1)∣n+1) (b : ℕ) :
    Touch n (2*(r+1)) b ↔ Touch n (2*r+1) b := by
  refine ⟨?_,fun prior => prior.advance (by omega)⟩
  intro hit
  obtain ⟨_,_,atEven,rem⟩ := branch run
  unfold Touch at *
  rw [atEven]
  have same : oddMoves n (2*(r+1))=oddMoves n (2*r+1) := by
    rw [show 2*(r+1)=2*r+1+1 by omega,oddMoves,atEven,oddUpdate,if_pos (by omega),add_zero]
  rw [same] at hit
  exact (carry (.inr rem) (raised run)).mp hit

theorem step33 (j : ℕ) : Touch (source j) 33 36 ↔ j%729∈At53.units := by
  rw [←show Contact false j ↔ j%729∈At53.units from contact_iff false j]
  constructor
  · rintro ⟨p,t,small,unit,hit,ct⟩
    exact ⟨p,33,t,small,unit,by simp,le_rfl,hit.symm,ct⟩
  rintro ⟨p,i,t,small,unit,_,le,hit,ct⟩
  exact Touch.advance (i:=i) ⟨p,t,small,unit,hit.symm,ct⟩ le

/-- The additional odd operation fits no new unit on the whole line. -/
theorem step33_more (j : ℕ) : Touch (source j) 33 37 ↔ Touch (source j) 33 36 := by
  have observe : (collatzStep^[33]) (source j)=3*z j+1 := by
    rw [show 33=32+1 by decide,Function.iterate_succ_apply',(shape j).1,
      collatzStep,if_neg (by rw [Nat.even_iff];have := (shape j).2.2;omega)]
  unfold Touch
  rw [odd33,observe]
  apply plateau (cut:=126) (k:=53) (by decide)
  · rw [line];norm_num [z,z0];omega
  rw [line];norm_num [z,z0];omega

/-- Once the first a odd updates have been made, any subsequent pair
inside the rise can only forward an old contact. The allowed partner
size n is held fixed, even if w is a larger auxiliary start. -/
theorem one_pair {a : ℕ} (starts : a=17 ∨ a=18) (base : w+1=2^a*quotient j)
    (lim : n≤w) (late : a≤r) (run : 2^(r+1)∣w+1) (cheap : b≤37) :
    Reach n ((collatzStep^[2*(r+1)]) w) (r+1+b) ↔
      Reach n ((collatzStep^[2*r]) w) (r+b) := by
  obtain ⟨odd,prev,atEven,rem⟩ := branch run
  rw [carry (.inr rem) (lim.trans (raised run)),←atEven]
  constructor
  · rintro ⟨p,t,small,unit,hit,ct⟩
    rw [atEven] at hit
    obtain _|t := t
    · rw [Function.iterate_zero_apply] at hit
      have := raised run
      omega
    rw [Function.iterate_succ_apply',collatzStep] at hit
    rw [oddMoves] at ct
    split at hit
    · rename_i e
      rw [Nat.even_iff] at e
      have no := no_side starts base (by omega : a<r+1) run (small.trans_le lim)
        (by omega : (collatzStep^[t]) p=4*(collatzStep^[2*(r+1)]) w)
      omega
    rename_i ne
    rw [Nat.even_iff] at ne
    rw [oddUpdate,if_neg ne] at ct
    exact ⟨p,t,small,unit,by omega,by omega⟩
  rintro ⟨p,t,small,unit,hit,ct⟩
  refine ⟨p,t+1,small,unit,?_,?_⟩
  · rw [Function.iterate_succ_apply',hit,Function.iterate_succ_apply' collatzStep (2*r)]
  rw [oddMoves,hit,oddUpdate,if_neg (by omega)]
  omega

theorem forward_iff {a : ℕ} (starts : a=17 ∨ a=18) (base : w+1=2^a*quotient j)
    (lim : n≤w) (late : a≤r) (run : 2^r∣w+1) (cheap : b≤37) :
    Reach n ((collatzStep^[2*r]) w) (r+b) ↔
      Reach n ((collatzStep^[2*a]) w) (a+b) := by
  induction r,late using Nat.le_induction with
  | base => rfl
  | succ r le ih =>
    rw [one_pair starts base lim le run cheap]
    exact ih ((pow_dvd_pow 2 (Nat.le_succ r)).trans run)

/-- For either allowance, all observations from 33 through the full
rise give exactly the same set of admissible original indices. -/
theorem flat (late : 17≤r) (run : 2^r∣source j+1) (allow : 36≤b) (cap : b≤37) :
    Touch (source j) (2*r) b ↔ j%729∈At53.units := by
  have base : source j+1=2^17*quotient j := by rw [given,pow_zero,mul_one]
  have first : 2^17∣source j+1 := ⟨_,base⟩
  have step : Reach (source j) ((collatzStep^[2*17]) (source j)) (17+b) ↔
      Touch (source j) 33 b := by
    have q := pair_end (r:=16) first b
    unfold Touch at q
    rw [rise_count first] at q
    exact q
  unfold Touch
  rw [rise_count run,forward_iff (Or.inl rfl) base le_rfl late run cap,step]
  rcases show b=36 ∨ b=37 by omega with rfl|rfl
  · exact step33 _
  exact (step33_more _).trans (step33 _)

theorem anywhere {i : ℕ} (lo : 33 ≤ i) (hi : i≤2*r)
    (run : 2^r∣source j+1) (allow : 36≤b) (cap : b≤37) :
    Touch (source j) i b ↔ j%729∈At53.units := by
  refine ⟨fun hit => (flat (by omega) run allow cap).mp (hit.advance hi),?_⟩
  intro ok
  have at33 := (step33 j).mpr ok
  exact Touch.advance (i:=33) (b:=b) (Reach.mono at33 (by omega)) lo

end CollatzMarks.ExitBudget
