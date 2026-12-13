import CollatzMarks.Side.Modulus

/-! Extend the first-meeting table at allowance six.
Each row carries a smaller partner on a whole progression and
a checked reverse exclusion through the previous original tick. -/
namespace CollatzMarks.Side.Table
open Entrance Reverse Route

structure Row where
  rises : ℕ
  seed : ℕ
  clock : ℕ
  visitor : Line
  ticks : ℕ
  spent : ℕ

namespace Row

def target (c : Row) : Line :=
  ⟨8957952*2^(3*c.rises+4),home c.seed⟩
def amount (c : Row) := 8+c.rises
def depth (c : Row) := c.clock - 1 - c.amount
def short (c : Row) := c.ticks-c.spent

def image (l : Line) (time odd : ℕ) : Line :=
  ⟨3^odd*(l.stride/2^time),(shortcutProfile time l.start).2⟩

def goal (c : Row) := image c.target c.depth c.amount
def old (c : Row) := image c.visitor c.short (c.spent-1)

def OK (c : Row) :=
  selected c.rises 0 c.seed ∧ c.seed<2^(3*c.rises+4) ∧
  c.depth+c.amount+1=c.clock ∧
  c.short+(c.spent-1)+1=c.ticks ∧
  1≤c.spent ∧ c.spent≤c.amount+6 ∧
  c.visitor.stride≤c.target.stride ∧ c.visitor.start<c.target.start ∧
  c.visitor.stride%12=0 ∧ c.visitor.start%12=5 ∧
  2^c.depth∣c.target.stride ∧ 2^c.short∣c.visitor.stride ∧
  (shortcutProfile c.depth c.target.start).1=c.amount ∧
  (shortcutProfile c.short c.visitor.start).1=c.spent-1 ∧
  c.old.stride%2=0 ∧ c.old.start%2=1 ∧
  c.goal.stride=6*c.old.stride ∧ c.goal.start=6*c.old.start+2 ∧
  priceTree c.target 96 (c.amount+6) c.goal=true

instance (c : Row) : Decidable c.OK := by unfold OK;infer_instance

theorem line {l : Line} {time odd : ℕ} (dv : 2^time∣l.stride)
    (h : (shortcutProfile time l.start).1=odd) (i : ℕ) :
    (collatzStep^[time+odd]) (l.value i)=(image l time odd).value i ∧
    oddMoves (l.value i) (time+odd)=odd := by
  have p := path (Prod.ext h (rfl : (shortcutProfile time l.start).2=_))
    (l.stride/2^time*i)
  rw [←Nat.mul_assoc,Nat.mul_div_cancel' dv,←Nat.mul_assoc] at p
  exact p

theorem row {c : Row} (ok : c.OK) (i h : ℕ) :
    (∃ p<c.target.value i, p%12=5 ∧ Seen p (c.target.value i) 6 h) ↔ c.clock≤h := by
  obtain ⟨_,_,len,len',pos,rate,s,b,period,tag,a,v,f,g,ev,od,r,z,tree⟩ := ok
  obtain ⟨origin,fee⟩ := line a f i
  obtain ⟨guest,paid⟩ := line v g i
  change (collatzStep^[c.depth+c.amount]) _=c.goal.value i at origin
  change (collatzStep^[c.short+(c.spent-1)]) _=c.old.value i at guest
  have odd : c.old.value i%2=1 := (FirstCheckpoint.flag ev i).trans od
  have join : c.goal.value i=6*c.old.value i+2 := by
    rw [Line.value,r,z,Line.value];ring
  constructor
  · rintro ⟨p,lt,m,yes⟩
    by_contra! no
    have last := yes.extend (show h≤c.depth+c.amount by omega)
    rw [at_last,origin,fee] at last
    exact priceTree_ok tree lt m last
  intro room
  have lt : c.visitor.value i<c.target.value i :=
    Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ s) b
  have mark : c.visitor.value i%12=5 := (FirstCheckpoint.flag period i).trans tag
  rw [←len] at room
  refine ⟨_,lt,mark,_,room,c.short+(c.spent-1)+1,?_,?_⟩
  · rw [Function.iterate_succ_apply',Function.iterate_succ_apply',origin,guest,join,
      collatzStep,if_neg (by rw [Nat.even_iff];omega),collatzStep,if_pos (by rw [Nat.even_iff];omega)]
    omega
  conv_lhs => rw [oddMoves,guest,paid]
  conv_rhs => rw [oddMoves,origin,fee,join]
  unfold oddUpdate
  split_ifs <;> omega

theorem first {c : Row} (ok : c.OK) {t h : ℕ} (s : selected c.rises 0 t) :
    By t 6 h ↔ c.clock≤h := by
  have eq := (select_iff ok.1).mp s
  have low : c.seed < 2^(3*c.rises+4) := ok.2.1
  rw [width,show c.rises+(2*c.rises+2+2)=3*c.rises+4 by omega,pow_zero,Nat.mul_one] at eq
  have rep : t%2^(3*c.rises+4)=c.seed := by unfold Nat.ModEq at eq; rwa [Nat.mod_eq_of_lt low] at eq
  let i := t/2^(3*c.rises+4)
  have same : home t=c.target.value i := by
    have he : c.seed+2^(3*c.rises+4)*i=t := by rw [←rep]; exact Nat.mod_add_div ..
    rw [Line.value,target];dsimp
    conv_lhs => rw [←he]
    unfold home;ring
  unfold By
  rw [same]
  exact row ok i h

end Row
end CollatzMarks.Side.Table
