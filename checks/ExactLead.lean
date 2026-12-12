import CollatzMarks.AfterTurn.Realize

/-! Prescribe the exact gap from the first contact with a smaller
partner in a given reverse budget to the first direct drop.
The initial adjacent pair still meets at ordinary step nine. -/
namespace ExactLead
open CollatzMarks CollatzMarks.AfterTurn CollatzMarks.PairMap CollatzMarks.Cluster

def Fits (d L : ℕ) :=
  32*2^d*2^L≤81*3^d ∧ 81*3^d<32*2^d*2^(L+1)

/-- Multiplication by 3/2 cannot skip a factor-of-two band.
One or two additional odd updates reach the next band. -/
theorem fit (L : ℕ) (large : 3≤L) : ∃ d≥3, Fits d L := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le large
  clear large
  induction l with
  | zero => exact ⟨3,le_rfl,by unfold Fits;decide⟩
  | succ l ih =>
    obtain ⟨d,hd,lo,hi⟩ := ih
    rw [←Nat.add_assoc]
    have step : 32*2^(d+1)*2^(3+l+1)=4*(32*2^d*2^(3+l)) := by
      rw [pow_succ,pow_succ 2 (3+l)];ring
    have twice : 32*2^(d+2)*2^(3+l+1)=8*(32*2^d*2^(3+l)) := by
      rw [pow_succ,pow_succ 2 d,pow_succ 2 (3+l)];ring
    have upper : 32*2^d*2^(3+l+1)=2*(32*2^d*2^(3+l)) := by rw [pow_succ 2 (3+l)];ring
    rw [upper] at hi
    by_cases high : 4*(32*2^d*2^(3+l))≤3*(81*3^d)
    · refine ⟨d+1,by omega,?_⟩
      rw [Fits,pow_succ 2 (3+l+1),←Nat.mul_assoc _ _ 2,step,pow_succ 3 d]
      omega
    refine ⟨d+2,by omega,?_⟩
    rw [Fits,pow_succ 2 (3+l+1),←Nat.mul_assoc _ _ 2,twice,
      pow_succ 3 (d+1),pow_succ 3 d]
    omega

variable {d L v J : ℕ}

theorem peak_bounds (window : Fits d L) (large : 21*3^d<v)
    (high : 2^d∣exitValue v+1) :
    2^L*start v≤peak v d ∧ peak v d<2^(L+1)*start v := by
  obtain ⟨lo,hi⟩ := window
  have eq : 2^d*(peak v d+1)=3^d*(81*v+20+1) := Mirror.row high
  have rise := Nat.pow_le_pow_left (by decide : 2≤3) d
  have small : 7*(2^d*2^L)≤20*3^d := by rw [Nat.mul_assoc] at lo;omega
  have lb := Nat.mul_le_mul_right v lo
  have ub := Nat.mul_le_mul_right v (show 81*3^d+1≤32*2^d*2^(L+1) from hi)
  unfold start
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    ring_nf at eq lb small ⊢
    omega
  apply lt_of_mul_lt_mul_left' (a:=2^d)
  ring_nf at eq ub large ⊢
  omega

/-- Select an arbitrarily distant start with the prescribed final
halvings, in any specified positive orbit component. -/
theorem plant {z : ℕ} (pos : 0<z) (d L J floor : ℕ) :
    ∃ v>floor, 21*3^d<v ∧ Meet (start v) z ∧ 3^((J+1)/2)∣v ∧
      2^d∣exitValue v+1 ∧ 2^(L+1)∣peak v d := by
  let c := ((by decide : Nat.Coprime 2 3).pow_left (L+1)).pow_right d
  let t := Nat.chineseRemainder c 1 0
  have div : 3^d∣t.val := Nat.modEq_zero_iff_dvd.mp t.property.2
  obtain ⟨u,base⟩ := div
  obtain ⟨v,big,tri,eq,hit⟩ :=
    prescribe pos 7 20 5 4 (d+(L+1)) ((J+1)/2) (2^d*u) (floor+21*3^d)
  change exitValue v+1 ≡ 2^d*u [MOD 2^(d+(L+1))] at eq
  have high : 2^d∣exitValue v+1 := Nat.modEq_zero_iff_dvd.mp
    ((eq.of_dvd (pow_dvd_pow 2 (by omega : d≤d+(L+1)))).trans (dvd_mul_right ..).modEq_zero_nat)
  refine ⟨v,by omega,by omega,hit,tri,high,?_⟩
  obtain ⟨w,ew⟩ := high
  rw [ew,pow_add] at eq
  have mod : w ≡ u [MOD 2^(L+1)] := Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos d).ne' eq
  have one : 3^d*u ≡ 1 [MOD 2^(L+1)] := base ▸ t.property.1
  have pulse : peak v d+1=3^d*w := ExitBudget.end_eq ew
  have same : peak v d+1 ≡ 0+1 [MOD 2^(L+1)] := by
    rw [pulse];exact (mod.mul_left _).trans one
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 same)

/-- The extra allowance on the other path is selected before the start.
The time to a smaller partner is exact for that budget. The first drop
has no budget or partner restriction. -/
def Lead (k p d L J : ℕ) : Prop :=
  rightTime d≤J ∧ 0<p ∧ p<k ∧ p%3=0 ∧
  (∀ h, Box (2*k) (2*k+1) h ↔ 9≤h) ∧
  Clear k (leftTime d-1) J ∧
  (collatzStep^[leftTime d]) k=(collatzStep^[rightTime d]) p ∧
  (∀ x<k, ∀ i≤leftTime d, ∀ j≤J, (collatzStep^[i]) k=(collatzStep^[j]) x →
    i=leftTime d ∧ rightTime d≤j ∧ x=p) ∧
  FirstDrop k (leftTime d+L)

/-- Every specified lead L of at least three ordinary steps occurs
arbitrarily far out. It can be realized in each positive component. -/
theorem every_gap (L : ℕ) (large : 3≤L) :
    ∃ d≥3, Fits d L ∧ ∀ z>0, ∀ J≥rightTime d, ∀ floor : ℕ,
      ∃ v>floor, Meet (start v) z ∧ Lead (start v) (offer v) d L J := by
  obtain ⟨d,long,good⟩ := fit L large
  refine ⟨d,long,good,?_⟩
  intro z pos J budget floor
  obtain ⟨v,big,margin,meet,trits,high,div⟩ := plant pos d L J floor
  have side : peak v d%4=0 := Nat.mod_eq_zero_of_dvd
    ((pow_dvd_pow 2 (by omega : 2≤L+1)).trans div)
  have early : Clear (start v) (9+2*d) J := seven.clear (entry v) (by omega : 0<d)
    high (pay_trits (J:=J) trits 4)
  have ready := hit high side

  refine ⟨v,big,meet,budget,(AfterTurn.smaller v).1,(AfterTurn.smaller v).2,by unfold offer;omega,
    (pair v).clocks (by decide),early,ready,?_,?_⟩
  · intro x small i li j lj see
    exact (AfterTurn.only long high trits small li lj see).2
  obtain ⟨y,eq⟩ := div
  obtain ⟨lo,hi⟩ := peak_bounds good margin high
  have cut : y<start v := lt_of_mul_lt_mul_left' (eq ▸ hi)
  have penultimate : start v≤2*y := by
    rw [eq,pow_succ,Nat.mul_assoc] at lo
    exact Nat.le_of_mul_le_mul_left lo (Nat.two_pow_pos L)
  rw [show leftTime d+L=9+2*d+(L+1) by unfold leftTime;omega]
  exact dip early.no_drop ((before v d).trans eq) cut penultimate

/-- Even after choosing the lead and allowing extra reverse steps,
convergence of all the corresponding examples is equivalent to Collatz. -/
theorem sufficient (L floor extra : ℕ) (large : 3≤L) : CollatzTarget ↔
    ∀ d≥3, ∀ v>floor, Lead (start v) (offer v) d L (rightTime d+extra) → ReachesOne (start v) := by
  constructor
  · intro all d _ v _ _
    exact all _ (by unfold start;omega)
  intro settle z pos
  obtain ⟨d,long,_,construct⟩ := every_gap L large
  obtain ⟨v,big,same,proof⟩ := construct z pos _ (Nat.le_add_right _ extra) floor
  exact same.reachesOne_iff.mp (settle d long v big proof)

#print axioms every_gap
#print axioms sufficient
open private count_le from CollatzMarks.Window

/-- Ignore the identity of slower senders. The cap J still applies to
all of them. The displayed witness includes the precise first price. -/
def Ahead (k H J L : ℕ) := 0<H ∧ Clear k (H-1) J ∧
    (∃ p<k, ∃ j≤min H J, (collatzStep^[H]) k=(collatzStep^[j]) p) ∧ FirstDrop k (H+L)

theorem short {z : ℕ} (pos : 0<z) (d L : ℕ) (cases : d=1 ∧ L=1 ∨ d=2 ∧ L=2)
    (J floor : ℕ) (budget : 1≤J) :
    ∃ k>floor, Meet k z ∧ (∀ h, PairMap.Box (2*k) (2*k+1) h ↔ 9≤h) ∧
      Ahead k (leftTime d) J L := by
  obtain ⟨v,big,margin,meet,trits,high,div⟩ := plant pos d L J floor
  have good : Fits d L := by
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Fits <;> decide
  have early : Clear (start v) (9+2*d) J := seven.clear (entry v) (by omega : 0<d)
    high (pay_trits (J:=J) trits 4)
  obtain ⟨lo,hi⟩ := peak_bounds good margin high
  obtain ⟨y,eq⟩ := div
  have cut : y<start v := lt_of_mul_lt_mul_left' (eq ▸ hi)
  have penultimate : start v≤2*y := by
    rw [eq,pow_succ,Nat.mul_assoc] at lo
    exact Nat.le_of_mul_le_mul_left lo (Nat.two_pow_pos L)
  have side : peak v d%4=0 := Nat.mod_eq_zero_of_dvd
    ((pow_dvd_pow 2 (by omega : 2≤L+1)).trans (show 2^(L+1)∣peak v d from ⟨_,eq⟩))
  have relation := compare high
  have low : base v d/2<start v := by
    have rise := rise_at high
    have bound : 2^d*(base v d+1)=3^d*(offer v+1) := Mirror.row rise
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [offer,start] at bound ⊢ <;> omega
  refine ⟨start v,by unfold start;omega,meet,(pair v).clocks (by decide),
    by unfold leftTime;omega,early,⟨_,low,1,by unfold leftTime;omega,?_⟩,?_⟩
  · rw [after_step,Function.iterate_one]
    simp only [collatzStep,Nat.even_iff]
    split_ifs <;> omega
  rw [show leftTime d+L=9+2*d+(L+1) by unfold leftTime;omega]
  exact dip early.no_drop ((before v d).trans eq) cut penultimate

/-- A different base gives equality of the two times. Its adjacent
pair has first square seven. -/
theorem tie {z : ℕ} (pos : 0<z) (J floor : ℕ) :
    ∃ k>floor, Meet k z ∧ (∀ h, PairMap.Box (2*k) (2*k+1) h ↔ 7≤h) ∧ Ahead k 8 J 0 := by
  obtain ⟨v,big,digits,side,meet⟩ := prescribe pos 27 47 4 3 1 ((J+1)/2) 1 floor
  let k := 16*v+27
  have even : (27*v+47)%2=0 := by norm_num [Nat.ModEq] at side;omega
  have early : Clear k 7 J := by
    intro p small i le j cap same
    let c := 7-i
    have hit : (collatzStep^[j+c]) p=27*v+47 := by
      rw [Nat.add_comm j c,Function.iterate_add_apply,←same,←Function.iterate_add_apply,
        show c+i=7 by unfold c;omega]
      exact other_entry v
    obtain ⟨s,len,arrive⟩ := finish (by omega : (27*v+47)%3≠1) hit
    have clock := count_le s p
    have trits := pay_trits (J:=J) digits 3
    have enough : 3^((shortcutProfile s p).1-0)∣27*v :=
      (pow_dvd_pow 3 (by unfold c at len;omega :
        (shortcutProfile s p).1-0≤(J+(2*3+1))/2)).trans trits
    exact small.not_ge (twenty_seven.no_short (by simp : 2^0∣27*v+47+1) enough arrive.symm)
  have cut : (collatzStep^[8]) k<k := by
    rw [show 8=7+1 by decide,Function.iterate_succ_apply']
    unfold k
    rw [other_entry,collatzStep,if_pos (Nat.even_iff.mpr even)];omega
  exact ⟨k,by unfold k;omega,meet,(other_pair _).clocks le_rfl,by decide,early,
    ⟨_,cut,0,Nat.zero_le _,rfl⟩,cut,fun _ lt => early.no_drop _ (by omega)⟩

/-- The witnessing reverse time fits the same square as the first
contact on the original clock. Extra budget cannot move that first
contact earlier. -/
theorem square {k H J L : ℕ} (ok : Ahead k H J L) (enough : H≤J) (h : ℕ) :
    (∃ p<k, PairMap.Box k p h) ↔ H≤h := by
  obtain ⟨pos,miss,⟨p,lt,j,cap,hit⟩,_⟩ := ok
  constructor
  · rintro ⟨x,small,i,li,t,le,go⟩
    by_contra! early
    exact miss x small i (by omega) t (by omega) go
  exact fun le => ⟨p,lt,H,le,j,by omega,hit⟩

/-- Choose the gap first. The resulting square deadline H works
for arbitrary larger reverse budgets, components and floors. The
witness k can depend on all of them. -/
theorem all_leads (L : ℕ) : ∃ H>0, ∀ J≥H, ∀ z>0, ∀ floor : ℕ,
    ∃ k>floor, Meet k z ∧ Ahead k H J L := by
  by_cases zero : L=0
  · subst L
    refine ⟨8,by decide,?_⟩
    intro J _ z pos floor
    obtain ⟨k,gt,same,_,proof⟩ := tie pos J floor
    exact ⟨k,gt,same,proof⟩
  by_cases small : L<3
  · refine ⟨leftTime L,by unfold leftTime;omega,?_⟩
    intro J le z pos floor
    obtain ⟨k,gt,same,_,proof⟩ := short pos L L (by omega) J floor
      (by unfold leftTime at le;omega)
    exact ⟨k,gt,same,proof⟩
  obtain ⟨d,_,_,make⟩ := every_gap L (by omega)
  refine ⟨leftTime d,by unfold leftTime;omega,?_⟩
  intro J le z pos floor
  obtain ⟨v,gt,same,ok⟩ := make z pos J
    (by unfold leftTime at le;unfold rightTime;omega) floor
  obtain ⟨budget,_,lt,_,_,early,witness,_,done⟩ := ok
  exact ⟨start v,by unfold start;omega,same,
    by unfold leftTime;omega,early,⟨_,lt,rightTime d,
      le_min (by unfold leftTime rightTime;omega) budget,witness⟩,done⟩

#print axioms square
#print axioms short
#print axioms tie
#print axioms all_leads

end ExactLead
