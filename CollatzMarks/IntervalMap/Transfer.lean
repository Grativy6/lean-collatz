import CollatzMarks.IntervalMap.Shape

/-! What one large sample can certify about every lift. We need every
target covered, but there is no injectivity requirement on the witnesses. -/
namespace CollatzMarks.IntervalMap
open PairMap Reverse

def Transfer (F G : Finset ℕ) (A B h : ℕ) := ∀ y ∈ G, ∃ x ∈ F, Edge A B h x y

def Sample (F G : Finset ℕ) (A B h q : ℕ) :=
  ∀ y ∈ G, ∃ x ∈ F, Box (x+A*q) (y+B*q) h

def Live (F : Finset ℕ) (t : ℕ) := ∃ y ∈ F, ReachesOne (y+t)

variable {F G : Finset ℕ} {A B h q d x y b : ℕ}

theorem Edge.lift (go : Edge A B h x y) (q : ℕ) :
    Box (x+A*(2^(h+1)*q)) (y+B*(2^(h+1)*q)) h := by
  obtain ⟨i,li,j,lj,hit,rateEq⟩ := go
  have eq : rate A x i h=rate B y j h := rateEq
  exact ⟨i,li,j,lj,by rw [translate li,translate lj,hit,eq]⟩

theorem Transfer.lift (ok : Transfer F G A B h) (q : ℕ) :
    Sample F G A B h (2^(h+1)*q) := by
  intro y hy
  obtain ⟨x,hx,e⟩ := ok y hy
  exact ⟨x,hx,e.lift q⟩

theorem Sample.back (ok : Sample F G A B h q) (live : Live G (B*q)) : Live F (A*q) := by
  obtain ⟨y,hy,one⟩ := live
  obtain ⟨x,hx,i,_,j,_,hit⟩ := ok y hy
  have meet : Meet (x+A*q) (y+B*q) := ⟨i,j,hit⟩
  exact ⟨x,hx,meet.reachesOne_iff.mpr one⟩

/-- The sample can choose its senders and both clocks independently.
Beyond this conservative threshold none of those hits can be accidental. -/
theorem sample_iff (A B : ℕ) (big : 4^h*(F.sup id+G.sup id)<q) :
    Sample F G A B h (2^(h+1)*q) ↔ Transfer F G A B h := by
  refine ⟨fun ok y hy => ?_,fun ok => ok.lift q⟩
  obtain ⟨x,hx,i,li,j,lj,hit⟩ := ok y hy
  have large : 4^h*(x+y)<q := (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Finset.le_sup (f:=id) hx) (Finset.le_sup (f:=id) hy))).trans_lt big
  exact ⟨x,hx,i,li,j,lj,recover li lj large hit⟩

theorem uniform_iff (F G : Finset ℕ) (A B h : ℕ) :
    (∃ m>0, ∀ t, Sample F G A B h (m*t)) ↔ Transfer F G A B h := by
  refine ⟨?_,fun ok => ⟨_,Nat.two_pow_pos (h+1),ok.lift⟩⟩
  rintro ⟨m,pos,all⟩
  let n := 4^h*(F.sup id+G.sup id)+1
  have big : 4^h*(F.sup id+G.sup id)<m*n :=
    (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left n pos)
  apply (sample_iff A B big).mp
  rw [Nat.mul_left_comm]
  exact all _

/-- There is a single exact deadline at which to compare all positions,
even if some of the supplied pairs met much earlier. -/
theorem edge_iff (pos : 0<A) (scale : Ratio A B d) (len : h=b+3*d) :
    Edge A B h x y ↔ (collatzStep^[h]) x=(collatzStep^[b]) y ∧
      oddMoves x h=oddMoves y b+d := by
  constructor
  · intro e
    have result := (e.last pos scale).2
    rwa [show h-3*d=b by omega] at result
  rintro ⟨same,moves⟩
  exact ⟨h,le_rfl,b,by omega,same,(power_rate le_rfl len moves).mpr scale⟩

theorem own (scale : Ratio A B d) (len : h=b+3*d) (done : Loop ((collatzStep^[b]) x)) :
    Edge A B h x x := by
  obtain ⟨one,count⟩ := done.laps d
  have loop : (collatzStep^[h]) x=(collatzStep^[b]) x := by
    rw [len,Nat.add_comm,Function.iterate_add_apply,one]
  have moves : oddMoves x h=oddMoves x b+d := by rw [len,oddMoves_add,count]
  exact ⟨h,le_rfl,b,by omega,loop,(power_rate le_rfl len moves).mpr scale⟩

/-- Reassigning the offsets cannot buy even one step on a fixed window. -/
theorem same_window (natural : ∀ x ∈ F, 0<x) (pos : 0<A) (jump : 0<d)
    (scale : Ratio A B d) (len : h=b+3*d) :
    Transfer F F A B h ↔ ∀ y ∈ F, Loop ((collatzStep^[b]) y) := by
  constructor
  · intro ok y hy
    have result := (Cover.stopped ok pos natural jump scale y hy).2
    rwa [show h-3*d=b by omega] at result
  exact fun yes y hy => ⟨y,hy,own scale len (yes y hy)⟩

/-- A known convergent offset fixes the possibilities for *any* common
strict shrink. Both the stride ratio and the deadline are necessary. -/
theorem classify (natural : ∀ x ∈ F, 0<x) (anchor : ∃ y ∈ F, ReachesOne y) (strict : B<A) :
    Transfer F F A B h ↔ ∃ d>0, Ratio A B d ∧ 3*d≤h ∧
      ∀ y ∈ F, Loop ((collatzStep^[h-3*d]) y) := by
  constructor
  · intro ok
    obtain ⟨d,positive,ratio⟩ := Cover.ratio ok strict anchor
    obtain ⟨y,hy,_⟩ := anchor
    have all := Cover.stopped ok (by omega) natural positive ratio
    exact ⟨d,positive,ratio,(all y hy).1,fun x hx => (all x hx).2⟩
  rintro ⟨d,_,scale,le,done⟩
  exact fun y hy => ⟨y,hy,own scale (by omega : h=h-3*d+3*d) (done y hy)⟩

end CollatzMarks.IntervalMap
