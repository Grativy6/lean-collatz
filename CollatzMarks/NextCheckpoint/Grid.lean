import CollatzMarks.NextCheckpoint.Gain
import CollatzMarks.AfterTurn.Cells

/-! The first two ordinary observations share one exact ternary test.
The clock on the incoming path is unrestricted. The number of odd
operations, over and above those of the original, is bounded by d. -/
namespace CollatzMarks.Incoming
open IntervalMap AfterTurn Finset Thin
open private envelope from CollatzMarks.Window

variable {d h n : ℕ}

def lifted (d r : ℕ) := r+3^d*(1-r%2)
def found (d h r : ℕ) := IntervalMap.smaller (shortcut (lifted d r)) (d+1) 3 2 h
def keptTrits (d h : ℕ) := (List.range (3^d)).filter fun r => !found d h r

private theorem lift (odd : n%2=1) (d : ℕ) :
    ∃ a, shortcut n=shortcut (lifted d (n%3^d))+3^(d+1)*a := by
  let r := n%3^d
  let q := n/3^d
  have rem : r+3^d*q=n := Nat.mod_add_div _ _
  have one : 3^d%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  have flag : (r%2+q%2)%2=1 := by
    have a := congrArg (·%2) rem
    rw [Nat.add_mod,Nat.mul_mod,one,one_mul,Nat.mod_mod,odd] at a
    exact a
  have eq : n=lifted d r+3^d*(2*(q/2)) := by
    rw [←rem]
    conv_lhs => arg 2;arg 2;rw [show q=1-r%2+2*(q/2) by omega]
    unfold lifted;ring
  have e : n=lifted d r+2*(3^d*(q/2)) := by rw [Nat.mul_left_comm 2,←eq]
  have par : lifted d r%2=1 := by omega
  have high := (turn par).1
  have orig := (turn odd).1
  refine ⟨q/2,?_⟩
  change shortcut n=shortcut (lifted d r)+3^(d+1)*(q/2)
  rw [pow_succ',Nat.mul_assoc]
  omega

theorem exact_test (odd : n%2=1) (floor : 2^(d+4)*3^d≤n) (cap : 3^d<2^h) :
    found d h (n%3^d)=true ↔ Contact n d := by
  obtain ⟨a,eq⟩ := lift odd d
  rw [found,semantics (by have := (turn odd).2.1;omega : 0<shortcut n) eq,
    exact_gain odd floor cap]

/-- The necessary test itself works at every depth and fuel. The extra
hypotheses above are only needed for the converse. -/
theorem retained (bad : Minimum n) (d h : ℕ) : n%3^d∈keptTrits d h := by
  rw [keptTrits,List.mem_filter,List.mem_range]
  refine ⟨Nat.mod_lt _ (by positivity : 0<3^d),?_⟩
  have odd : n%2=1 := by have := bad.mod_four;omega
  obtain ⟨a,eq⟩ := lift odd d
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hit
  rw [found,semantics (by have := (turn odd).2.1;omega : 0<shortcut n) eq] at hit
  obtain ⟨p,pos,s,_,go,_,gain⟩ := hit
  have paid := (envelope s p).1
  rw [go] at paid
  have le : n≤p := bad.floor pos ⟨_,_,(ordinary_shortcut n).trans
    (go.symm.trans (profile_bill s p).2.symm)⟩
  have impossible : 2*3^(odds s p)*(n+1)≤3*2^s*(n+1) := by
    have double := (turn odd).1
    calc
      _ ≤ 2*(3^(odds s p)*(p+1)) := by
        rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ le))
      _ ≤ 2*(2^s*(shortcut n+1)) := Nat.mul_le_mul_left 2 paid
      _ = _ := by
        rw [Nat.mul_left_comm 2,show 2*(shortcut n+1)=3*(n+1) by omega];ring
  exact gain.not_ge (Nat.le_of_mul_le_mul_right impossible (by omega))

def allowed (b d h n : ℕ) :=
  n%2=0 ∧ n/2%2^b ∈ kept b ∧ n/2%3^d ∈ keptTrits d h

instance (b d h n : ℕ) : Decidable (allowed b d h n) := by unfold allowed;infer_instance

def cells (b d h : ℕ) := (range (period b d)).filter (allowed b d h)

theorem count (b d h : ℕ) : (cells b d h).card≤(kept b).length*(keptTrits d h).length := by
  apply cap_two
  intro n hn
  obtain ⟨le,ok⟩ := mem_filter.mp hn
  exact ⟨mem_range.mp le,ok⟩

theorem reduction (b d h : ℕ) : CollatzTarget ↔
    ∀ n>8957952, allowed b d h n → Good n := by
  refine ⟨fun all n pos _ => .inl (all _ (by omega)),?_⟩
  intro rule
  apply first_iff.mpr
  intro n least
  obtain ⟨k,bad,rfl⟩ := first_minimum.mp least
  have high := bad.large
  refine least.bad (rule _ (by omega) ?_)
  rw [allowed,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  exact ⟨by omega,survives bad b,retained bad d h⟩

end CollatzMarks.Incoming
