import CollatzMarks.Across.Tree

/-! Count suffixes and pack the 729 six-trit prefixes into
ten-bit fields. The least significant trit is read first. -/
namespace CollatzMarks.Across.Tree

def count : ℕ → Tree → ℕ
  | 0, t => if t.read 0 then 1 else 0
  | _d+1, .none => 0
  | d+1, .all => 3^(d+1)
  | d+1, .node a b c => count d a + count d b + count d c

def next (t : Tree) (r : ℕ) :=
  match t with
  | .node a b c => digit a b c r
  | _ => t

def radix (k : ℕ) := 1024^(3^k)

def pack : ℕ → Tree → ℕ
  | 0,t => count 6 t
  | k+1,t => pack k (next t 0) + radix k * (pack k (next t 1) + radix k * pack k (next t 2))

def index : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => n%3*3^k + index k (n/3)

def slot (z j : ℕ) := z/1024^j%1024

end CollatzMarks.Across.Tree
