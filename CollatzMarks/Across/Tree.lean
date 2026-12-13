import CollatzMarks.Across.Lift

/-! A ternary union. Read one low digit only at a split.
A full subtree represents all its extensions, counted once. -/
namespace CollatzMarks.Across

inductive Tree where
  | none
  | all
  | node (a b c : Tree)

namespace Tree
def join : Tree → Tree → Tree
  | .none, x => x
  | .all, _ => .all
  | x, .none => x
  | _, .all => .all
  | .node a b c, .node x y z => .node (join a x) (join b y) (join c z)

def digit (a b c : Tree) (r : ℕ) :=
  if r=0 then a else if r=1 then b else c

def read : Tree → ℕ → Bool
  | .none, _ => false
  | .all, _ => true
  | .node a b c, n => if n%3=0 then read a (n/3) else
      if n%3=1 then read b (n/3) else read c (n/3)

theorem split (a b c : Tree) (n : ℕ) :
    (node a b c).read n=(digit a b c (n%3)).read (n/3) := by
  rw [read,digit]; split_ifs <;> rfl

theorem both (p q : Tree) (n : ℕ) : (join p q).read n = (p.read n || q.read n) := by
  induction p generalizing q n with
  | none => simp [join,read]
  | all => simp [join,read]
  | node a b c ha hb hc =>
    cases q with
    | none | all => simp [join,read]
    | node x y z =>
      rw [join,read,read,read]
      split_ifs <;> first | exact ha .. | exact hb .. | exact hc ..

end Tree

def branch (s y r : ℕ) := (2*(y+12*2^s*r)-1)/3

/-- The current value on the inverse path is y + 12·2^s·q.
Even inversion doubles it. Odd inversion consumes one trit of q. -/
def search : ℕ → ℕ → ℕ → ℕ → Tree
  | 0, _, _, _ => .none
  | f+1, s, h, y =>
    if y%3=0 then .none
    else if y%12=5 ∧ 2^s < 3^h then .all
    else if h=12 ∨ h+7<s then .none
    else
      let left := search f (s+1) h (2*y)
      if y%3=2 then
        let child := fun r => search f (s+1) (h+1) (branch s y r)
        left.join (.node (child 0) (child 1) (child 2))
      else left

def root : Tree := search 20 0 0 5

end CollatzMarks.Across
