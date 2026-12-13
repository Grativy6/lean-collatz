import CollatzMarks.Beyond.Open

/-! A word lists successive exact climbs. Each ends with one
additional halving to the next odd base. A visitor keeps its
own clock and the same original height bound throughout. -/
namespace CollatzMarks.Beyond
open IntervalMap PairArrival ExitBudget Reverse Entrance
variable {n k r s d x y z : ℕ} {rs : List ℕ}

def ticks (rs : List ℕ) := 2*rs.sum+rs.length
def bits (rs : List ℕ) := rs.sum+rs.length+1

inductive Chain : ℕ → List ℕ → ℕ → Prop
  | nil {x : ℕ} (odd : x%2=1) : Chain x [] x
  | step {r x : ℕ} {rs : List ℕ} {z : ℕ} (live : 0<r) (turn : Turn x r) (tail : Chain (halfway x r) rs z) :
      Chain x (r::rs) z

theorem Chain.head (chain : Chain x rs z) : x%2=1 := by
  cases chain with
  | nil odd => exact odd
  | step live turn _ =>
    obtain ⟨u,src,_,_⟩ := turn
    have := dvd_mul_of_dvd_left (dvd_pow_self 2 live.ne') u
    omega

theorem Chain.run (chain : Chain x rs z) :
    (collatzStep^[ticks rs]) x=z ∧ oddMoves x (ticks rs)=rs.sum := by
  induction chain with
  | nil odd => exact ⟨rfl,rfl⟩
  | @step r x rs z live turn rest ih =>
    obtain ⟨u,src,odd,_⟩ := turn
    obtain ⟨go,cost⟩ := after src odd
    change (collatzStep^[2*r+1]) x=halfway x r at go
    rw [show ticks (r::rs)=2*r+1+ticks rs by simp [ticks];omega,
      oddMoves_add,go,cost,ih.2,Nat.add_comm (2*r+1),Function.iterate_add_apply,go]
    exact ⟨ih.1,by simp⟩

/-- These blocks pay for their own continuation. -/
inductive Paid : List ℕ → Prop
  | nil : Paid []
  | tall {r : ℕ} {rs : List ℕ} (high : 3≤r) (tail : Paid rs) : Paid (r::rs)
  | pair {r s : ℕ} {rs : List ℕ} (high : 4≤r) (live : 0<s) (tail : Paid rs) : Paid (r::s::rs)
  | low {s : ℕ} {rs : List ℕ} (high : 4≤s) (tail : Paid rs) : Paid (2::s::rs)

theorem second_high (t : Turn x r) (u : Turn (halfway x r) s)
    (high : 4≤r) (live : 0<s) : x≤halfway (halfway x r) s := by
  have one := (exit_facts t (by omega)).1
  have two := (exit_facts u live).1
  obtain ⟨v,src,_,_⟩ := t
  obtain ⟨w,mid,_,_⟩ := u
  have left := size src (grown (by decide : 2^4*4≤3^4*1) high)
  have right := size mid (grown (by decide : 2^1*1≤3^1*1) live)
  rw [←end_eq src] at left
  rw [←end_eq mid] at right
  omega

theorem Paid.carry (word : Paid rs) (chain : Chain k rs z) (ok : Band n k d 8 8) :
    Band n z (d+rs.sum) 8 8 := by
  induction word generalizing k d with
  | nil => cases chain;exact ok
  | tall high _ ih =>
    cases chain with
    | step _ turn tail =>
      rw [List.sum_cons,←Nat.add_assoc]
      exact ih tail (ok.reset turn high)
  | pair high live _ ih =>
    cases chain with
    | step _ t rest =>
      cases rest with
      | step _ u tail =>
        have first := ok.cross t (by omega) (by decide : 16<4*8)
          (grown (by decide : 2^4*(8+2*16)≤3^4*8) high)
        have next := first.single u live (ok.high.trans (second_high t u high live))
          (by decide : 8<4*8) (grown (by decide : 2^1*(8+2*8)≤3^1*16) live)
        rw [List.sum_cons,List.sum_cons,←Nat.add_assoc,←Nat.add_assoc]
        exact ih tail next
  | low high _ ih =>
    cases chain with
    | step _ t rest =>
      cases rest with
      | step _ u tail =>
        have first := ok.cross t le_rfl (by decide : 5<4*8) (by decide)
        have next := first.cross u (by omega) (by decide : 8<4*8)
          (grown (by decide : 2^4*(8+2*8)≤3^4*5) high)
        rw [List.sum_cons,List.sum_cons,←Nat.add_assoc,←Nat.add_assoc]
        exact ih tail next

theorem guarded (word : Paid rs) (chain : Chain n rs z) (tag : n%3^d≤1) :
    Clear n d (ticks rs) :=
  (word.carry chain (initial chain.head tag (by decide))).clear chain.run.1 chain.run.2

end CollatzMarks.Beyond
