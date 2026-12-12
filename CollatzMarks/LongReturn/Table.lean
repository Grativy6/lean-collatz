import CollatzMarks.ReverseMinimum

/-! Read ternary digits only until the cost of the current word
lets the search restart. Every true answer is checked in Lean. -/
namespace CollatzMarks.LongReturn

def enough (m i a b : ℕ) :=
  0 < i ∧ ((i=m ∧ 2*a≤5*i+3) ∨ (i<m ∧ 2*a≤5*i ∧ b%3≠0))

instance (m i a b : ℕ) : Decidable (enough m i a b) := by unfold enough;infer_instance

def trial (m : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,b,i,a => decide (enough m i a b)
  | d+1,b,i,a =>
    decide (enough m i a b) ||
    (decide (i<m ∧ b%3≠0 ∧ 2*a≤5*i+3*(d+1)+(if i+(d+1)≥m then 3 else 0)) &&
    (let send := fun e => trial m d (2^e*b/3) (i+1) (a+e)
     if b%3=1 then send 2 || send 4 || send 6 else send 1 || send 3 || send 5))

/-- If the current digits do not suffice, refine by exactly one trit. -/
def cover (m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,d,b => trial m d b 0 0
  | k+1,d,b => trial m d b 0 0 ||
      (cover m k (d+1) b && cover m k (d+1) (b+3^(d+1)) &&
       cover m k (d+1) (b+2*3^(d+1)))

def works (m : ℕ) := cover m 10 0 1 && cover m 10 0 2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem long_table : works 11=true := by decide +kernel

end CollatzMarks.LongReturn
