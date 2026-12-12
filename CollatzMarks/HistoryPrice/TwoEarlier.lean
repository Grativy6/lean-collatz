import CollatzMarks.HistoryPrice.OneEarlier
import CollatzMarks.HistoryPrice.Joined

/-! An exit retained by the previous screen has a direct smaller ancestor.
Read two earlier swaps even when the exit itself has no outgoing swap. -/
namespace CollatzMarks.TwoEarlier
open Roll Wide Cluster Cluster.Repeated Origin

def start (t : ℕ) := 47634175167728743+2^12*3^24*t
def exitQ (t : ℕ) := 4465703921974569+2^7*3^25*t
def middle (t : ℕ) := 31756116778485828+2^13*3^23*t
def older (t : ℕ) := 150547516579488372+2^20*3^20*t
def small (t : ℕ) := 1086574869610495+2^43*3*t

theorem source (t : ℕ) : Source (exitQ t) (start t) 1 := by
  refine ⟨.inl ?_,5954271895966093+2^9*3^24*t,?_,?_⟩ <;>
    norm_num [start,exitQ] <;> omega

theorem prior (t : ℕ) : Source (older t) (small t) 19 := by
  refine ⟨.inl ?_,518119273+2^22*3*t,?_,?_⟩ <;>
    norm_num [older,small] <;> omega

theorem edges (t : ℕ) :
    Edge (older t) 7 3 (middle t) ∧ Edge (middle t) 6 2 (exitQ t) := by
  have first : Edge 150547516579488372 7 3 31756116778485828 :=
    edge (i:=0) (a:=9409219786218023) (s:=1) (w:=31756116778485828)
      (by unfold Shape.Lands;decide +kernel)
  have last : Edge 31756116778485828 6 2 4465703921974569 :=
    edge (i:=0) (a:=1984757298655364) (s:=0) (w:=4465703921974569)
      (by unfold Shape.Lands;decide +kernel)
  constructor
  · convert first.lift (2^13*3^20*t) using 1
    · unfold older;ring
    · unfold middle;ring
  · convert last.lift (2^7*3^23*t) using 1
    · unfold middle;ring
    · unfold exitQ;ring

open private clock from CollatzMarks.WideCollision

theorem direct (t : ℕ) :
    small t < start t ∧ (small t)%3≠0 ∧
    (collatzStep^[54]) (small t)=start t := by
  have init := clock (prior t)
  have next := (edges t).1.swap.1
  refine ⟨by norm_num [small,start];omega,by norm_num [small];omega,?_⟩
  rw [show 54=1+(10+(2*19+5)) by decide,Function.iterate_add_apply,
    Function.iterate_add_apply collatzStep 10,init]
  change collatzStep (atLeft (older t) (7+3))=_
  rw [next,show right (middle t)=2*start t by unfold right middle start;ring]
  simp [collatzStep]

theorem cheaper (t : ℕ) : Receiver.read (exitQ t) 0 2 < start t := by
  obtain ⟨a,b⟩ := edges t
  have chain : Path (older t) 2 (7+(6+0)) (3+(2+0)) (exitQ t) := .step a (.step b (.stop _))
  exact (Receiver.stable (prior t) chain (k:=0) (by decide) le_rfl).1.trans_lt (direct t).1

theorem impossible (t : ℕ) : ¬LeastUnitFailure (start t) := by
  obtain ⟨a,b,c⟩ := direct t
  exact fun h => h.no_meeting a b ⟨0,54,c.symm⟩

theorem previous (t : ℕ) (d : ℕ)
    (live : Guards.read 8 (start t) d ≠ Guards.Mode.out) :
    Cluster.retained d (exitQ t) ∧ ¬entered (exitQ t) := by
  have orig := Origin.unique (source t)
  have st : Exit.start (exitQ t)=start t := by simp [Exit.start,orig]
  have ex : Exit.excess (exitQ t)=1 := by simp [Exit.excess,orig]
  have buf : exitQ t%128=41 := by norm_num [exitQ];omega
  have far : ¬entered (exitQ t) := by unfold entered;omega
  have ac : PairGate.active (exitQ t) := by
    rw [PairGate.active_period,show exitQ t%10368=8361 by norm_num [exitQ];omega];decide
  have tr : start t%6561=4735 := by norm_num [start];omega
  have ok : Exit.Pass d (exitQ t) := by
    rw [Exit.Pass,st,ex]
    refine ⟨ac,by unfold start;omega,?_,?_,live⟩
    · unfold Trade.hold;omega
    · rw [show start t%27=10 by omega];decide
  have blocked : ¬LateSwap.Scheduled (exitQ t) := by
    rintro ⟨k,u,_,eq⟩
    have div : 2 ∣ 55*exitQ t+36 := eq.symm ▸
      (show 2 ∣ 2^(6*k+5)*u from dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    omega
  refine ⟨⟨⟨⟨⟨ok,?_⟩,?_,?_,blocked⟩,?_,?_⟩,⟨ac,fun h => (far h).elim⟩,?_⟩,far⟩
  · rw [st,←TernaryPrice.extra_mod,tr];decide +kernel
  · unfold Rewind.unresolved;omega
  · unfold Front.test;omega
  · rw [st,←ShiftPrice.cut_mod,tr];unfold ShiftPrice.cut ShiftPrice.mirror4 ShiftPrice.mirror6;decide
  · omega
  · unfold Cluster.enough;omega

end CollatzMarks.TwoEarlier
