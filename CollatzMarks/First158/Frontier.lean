import CollatzMarks.First158.Envelope

/-! A reverse even step keeps the numerator. A reverse odd step
uses the next power of two and divides by three. Bound the remaining
square before taking either step. The proof splits after 14 levels
to keep individual kernel reductions small. -/
namespace CollatzMarks.First158

def check : ℕ → ℕ → ℕ → Bool
  | 0,c,b => c%3==0 || decide (c*c+10≤b)
  | d+1,c,b =>
    c%3==0 || decide (c*c+10*8^(d+1)≤b) ||
      (decide (4^d≤b) && check d c b &&
        ((c+2^d)%3!=0 || check d ((c+2^d)/3) (b/8)))

abbrev Node := ℕ × ℕ × ℕ

def frontier : ℕ → ℕ → ℕ → ℕ → List Node
  | 0,d,c,b => [(d,c,b)]
  | _+1,0,c,b => [(0,c,b)]
  | k+1,d+1,c,b =>
    if c%3=0 then [] else if 4^d≤b then
      frontier k d c b ++
        if (c+2^d)%3=0 then frontier k d ((c+2^d)/3) (b/8) else []
    else [(d+1,c,b)]

def testNode (p : Node) := check p.1 p.2.1 p.2.2

theorem combine {k d c b : ℕ} (row : ∀ v∈frontier k d c b, testNode v=true) :
    check d c b=true := by
  induction k generalizing d c b with
  | zero => exact row _ (by rw [frontier];exact List.mem_singleton_self _)
  | succ k ih =>
    cases d with
    | zero => exact row _ (by rw [frontier];exact List.mem_singleton_self _)
    | succ d =>
      rw [frontier] at row
      split at row
      · next tri => simp [check,tri]
      split at row
      · next ok =>
        have left := ih (d:=d) (c:=c) (b:=b) fun v h => row v (List.mem_append_left _ h)
        rw [check,Bool.or_eq_true]
        right
        simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne]
        refine ⟨⟨ok,left⟩,?_⟩
        by_cases yes : (c+2^d)%3=0
        · rw [if_pos yes] at row
          exact .inr (ih fun v h => row v (List.mem_append_right _ h))
        exact .inl yes
      exact row _ (List.mem_singleton_self _)

def cut := frontier 14 78 1 (4^78)
theorem cut_count : cut.length=72 := by decide +kernel

end CollatzMarks.First158
