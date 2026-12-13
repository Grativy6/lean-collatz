import CollatzMarks.FourGuests.Roster

/-! Three additional visits disappear at repeat counts 12, 16
and 18. They have clocks 2, 4 and 1, respectively. -/
namespace CollatzMarks.FourGuests
open Reverse
variable {n k u v d p t a : ℕ}

def side (v : ℕ) := (4*v-1)/3

theorem Row.side_eq (c : Row n k u v) : 3*side v+1=4*v := by
  have := c.lines.2.2
  unfold side;omega

private theorem threshold {b m y r : ℕ} (c : Row n k u v)
    (cases : (b=4 ∧ m=12) ∨ (b=6 ∧ m=16) ∨ (b=8 ∧ m=18))
    (size : r≤5*b) (point : b*y+r=9^k*u) : y<n ↔ k<m := by
  have src := c.source
  rw [pow_mul,show 2^3=8 by decide] at src
  have hi := c.big
  have unit : 0<u := by by_contra! no;rw [show u=0 by omega,Nat.mul_zero] at src;omega
  constructor
  · intro early
    by_contra! late
    have le : b*8^k≤9^k := by
      clear * - late cases
      induction k,late using Nat.le_induction with
      | base => rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
      | succ k _ ih =>
        rw [pow_succ 8,pow_succ 9,←Nat.mul_assoc];exact Nat.mul_le_mul ih (by decide)
    have h := Nat.mul_le_mul_right u le
    rw [Nat.mul_assoc,←src,←point,Nat.mul_add] at h
    rcases cases with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  intro early
  have le : 9^k+5*b<b*8^k := by
    clear * - early cases hi
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> interval_cases k <;> decide +kernel
  have h := Nat.mul_lt_mul_of_pos_right le unit
  rw [Nat.add_mul,Nat.mul_assoc b,←src,←point,Nat.mul_add] at h
  rcases cases with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

theorem Row.levels (c : Row n k u v) :
    (v<n ↔ k<18) ∧ (2*v<n ↔ k<12) ∧ (side v<n ↔ k<16) := by
  have line := c.phase
  rw [pow_mul,show 3^2=9 by decide] at line
  have := c.side_eq
  exact ⟨threshold c (.inr (.inr ⟨rfl,rfl⟩)) (by decide) line,
    threshold (b:=4) (r:=7) c (.inl ⟨rfl,rfl⟩) (by decide) (by omega),
    threshold (b:=6) (r:=9) c (.inr (.inl ⟨rfl,rfl⟩)) (by decide) (by omega)⟩

def quick (k v : ℕ) : List (ℕ × ℕ × ℕ) :=
  (if k<18 then [(v,1,1)] else []) ++
  (if k<12 then [(2*v,2,1)] else []) ++
  (if k<16 then [(side v,4,2)] else [])

def allVisits (n k v d : ℕ) := roster n k d ++ quick k v

theorem Row.all (c : Row n k u v) (lim : d≤1) (tag : n%3^d≤1) :
    Visit n k d p t a ↔ (p,t,a)∈allVisits n k v d := by
  rw [c.exact lim tag,allVisits,List.mem_append]
  apply or_congr Iff.rfl
  obtain ⟨one,two,three⟩ := c.levels
  have eq := c.side_eq
  unfold Short quick
  split_ifs <;> simp [Prod.mk.injEq] <;> omega

theorem length (n k v d : ℕ) :
    (allVisits n k v d).length=(if d=1 ∧ n%3=1 then 5 else 4)+
      (if k<12 then 3 else if k<16 then 2 else if k<18 then 1 else 0) := by
  rw [allVisits,List.length_append,count,quick]
  congr 1
  split_ifs <;> first | rfl | omega

end CollatzMarks.FourGuests
