import CollatzMarks.First158.Scales
import CollatzMarks.First158.Table
import CollatzMarks.First158.First

/-! The larger terminal bound keeps track of the remaining prefix.
Only four affine entrance values can occur after that prefix. -/
namespace CollatzMarks.First158
open Thin ClockGap
open private count_le from CollatzMarks.Window
variable {p t c j y E x : ℕ}

def Portal (p x b h : ℕ) :=
  ∃ i a v, chosen a v ∧ odds i p≤14 ∧ b=i+v+80 ∧ h=odds i p+158 ∧
    (shortcut^[i]) p+a=2^(v-158)*(x+1)

private theorem scale {w a v : ℕ}
    (key : 3^(158-j)*(w+a) = 2^v*(x+c))
    (h : 3^j*(x+c)=2^80*y+1)
    (bal : 2^158*(2^80*y+1)=3^158*(t+1)) (hi : 158≤v) (cap : j≤158) :
    w+a=2^(v-158)*(t+1) := by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^158)
  calc
    _ = 3^j*(3^(158-j)*(w+a)) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le cap]
    _ = 2^v*(2^80*y+1) := by rw [key,Nat.mul_left_comm,h]
    _ = 2^(v-158)*(2^158*(2^80*y+1)) := by
      rw [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel hi]
    _ = _ := by rw [bal,Nat.mul_left_comm]

theorem narrow80 (unit : p%3≠0) (live : 2≤c) (jcost : odds 80 ((shortcut^[t]) p)=j)
    (reach : 3^j*((shortcut^[t]) p+c)=2^80*y+1)
    (small : c<2^80) (div : 3^159∣2^80*y+1)
    (hit : (shortcut^[80]) ((shortcut^[t]) p)=y)
    (cost : odds t p+j+E=t+80) (cap : E≤87)
    (many : 0<odds t p) (fee : odds t p+j≤172)
    (low : odds t p+j≤158 → 158+2*E<odds t p+j+160)
    (bal : 2^158*(2^80*y+1)=3^158*(x+1)) : Portal p x (t+80) (odds t p+j) := by
  have bound : j≤80 := jcost ▸ (show odds 80 ((shortcut^[t]) p)≤80 from count_le ..)
  have lo : odds t p≤t := count_le ..
  have extra : 3^(158-j+1)∣(shortcut^[t]) p+c :=
    drop reach div (by clear * - bound;omega)
  let k := min (odds t p) (158-j)
  have dv := (pow_dvd_pow 3 (Nat.succ_le_succ (show k≤158-j from min_le_right ..))).trans extra
  obtain ⟨a,w,_,le,state,pay,origin,i,split,span,link⟩ := lift unit live dv (min_le_left ..)
  have pos : 0<k := by clear * - many bound k;unfold k;omega
  obtain ⟨_,above,odd,free⟩ := origin.resolve_left (fun h => pos.ne' h.1)
  have localDiv : 3^(odds 80 ((shortcut^[t]) p)+1)∣2^80*((shortcut^[80]) ((shortcut^[t]) p))+1 := by
    rw [hit,jcost];exact (pow_dvd_pow _ (by clear * - bound;omega)).trans div
  have atEnd := (cost80 (SievePath.prime unit t) le_rfl localDiv).2 rfl c
  rw [hit,jcost] at atEnd
  have total := bill pay (atEnd reach)
  have len : k+w+80≤k+j+E := by clear * - lo le cost;omega
  obtain ⟨necessary,limits⟩ := range80 above len total
  have high : 158≤odds t p+j := by clear * - necessary low k;unfold k at necessary;omega
  have eq : k=158-j := by unfold k;clear * - high;omega
  obtain ⟨before,after,sz⟩ := limits (by rw [eq];clear * - bound;omega) cap
  have index := four_cases (by rw [←eq];exact state : mirror (k+w) a=(158-j,c))
    reach jcost live small bound before after sz odd free
  have long : 158≤k+w := by clear * - index;unfold chosen at index;omega
  have budget : odds i p≤14 := by clear * - split eq fee bound;omega
  exact ⟨i,a,k+w,index,budget,by rw [span],
    by clear * - split eq bound;omega,scale (by rw [←eq];exact link) reach bal long
    (by clear * - bound;omega)⟩

end CollatzMarks.First158
