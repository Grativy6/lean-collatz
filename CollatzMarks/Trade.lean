import CollatzMarks.Origin
import CollatzMarks.Roll.PairBridge

/-! Compare a returned pair with the *original* eligible start.
The two odd runs may both have unbounded length. -/
namespace CollatzMarks.Trade
open Origin Roll

/-- h is the contribution from the entry, r is the initial excess
over two odds, and s counts the odds traversed in the offset. -/
structure Trace (n q r s h c w : ℕ) : Prop where
  source : Source q n r
  entry : (h=3 ∧ c=63) ∨ (h=4 ∧ c=129)
  link : 2^(s+h+3)*(4*right w+1) = 3^s*(3^h*(4*q+3)+c)

def cost (r s h : ℕ) := r+s+h

private theorem high {k : ℕ} (hi : 12≤k) : 2^(k+7) < 3^k := by
  induction k,hi using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [show k+1+7=k+7+1 by omega,pow_succ 2,pow_succ 3]
    omega

private theorem low {k : ℕ} (lo : k≤11) :
    1129*3^k + 3*2^(k+5) < 1000*2^(k+7) := by
  interval_cases k <;> decide

private theorem compare {k u e : ℕ} (pos : 0<e)
    (bound : k≤11 → 1000≤u ∧ e≤129*3^k+3*2^(k+5)) :
    3^k*u+e < 2^(k+7)*u ↔ k≤11 := by
  constructor
  · intro smaller
    by_contra! big
    have := Nat.mul_le_mul_right u (high (by omega : 12≤k)).le
    omega
  · intro small
    obtain ⟨large,limit⟩ := bound small
    have gap := low small
    have diff : 3^k ≤ 2^(k+7) := by omega
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le large
    rw [hz,Nat.mul_add,Nat.mul_add]
    have := Nat.mul_le_mul_right z diff
    omega

/-- x can be the swapped right side itself (j=0), its odd parent (j=1)
or a further odd parent (j=2). Each such step subtracts exactly one
from the relevant cost. -/
theorem below {n q r s h c w j x : ℕ} (tr : Trace n q r s h c w) (big : 4478976<n)
    (few : j≤2) (back : 2^j*(right w+1)=3^j*(x+1)) :
    x<n ↔ cost r s h ≤ 11+j := by
  obtain ⟨⟨_,u,a,b⟩,entry,link⟩ := tr
  have h3 : 3≤h := by omega
  have cmax : c≤129 := by omega
  let k := r+s+h-j
  let d := s+h+5
  let E := 3^s*c + 3*2^(s+h+3)
  have kj : r+s+h=k+j := by unfold k;omega
  have left : 2^d*(right w+1) = 3^(k+j)*u+E := by
    rw [←kj]
    have t : 3^s*(3^h*(4*q+3)+c) = 3^(r+s+h)*u+3^s*c := by
      rw [a,pow_add,pow_add];ring
    rw [t] at link
    have e : 2^d=2^(s+h+3)*4 := by
      unfold d
      rw [show s+h+5=s+h+3+2 by omega,pow_add]
      rfl
    rw [e]
    unfold E
    rw [←Nat.add_assoc,←link]
    ring
  have orig : 2^d*(n+1)=2^(k+j+7)*u := by
    rw [b,←Nat.mul_assoc,←pow_add,←kj]
    unfold d
    rw [show s+h+5+(r+2)=r+s+h+7 by omega]
  have scale : 2^j*(2^d*(right w+1))=3^j*(2^d*(x+1)) := by
    rw [Nat.mul_left_comm,back,Nat.mul_left_comm]
  rw [left] at scale
  have factor : 2^(k+j+7)=2^j*2^(k+7) := by rw [←pow_add];congr 1;omega
  have unit : 0<u := by
    by_contra! hz
    rw [show u=0 by omega,Nat.mul_zero] at a
    omega
  have size (le : k≤11) : 1000≤u ∧ E ≤ 129*3^k+3*2^(k+5) := by
    have p := Nat.pow_le_pow_right (by decide : 0<2) (by omega : r+2≤12)
    have := Nat.mul_le_mul_right u p
    norm_num at this
    have c' := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) (by omega : s≤k)) cmax
    have e' := Nat.pow_le_pow_right (by decide : 0<2) (by omega : s+h+3≤k+5)
    unfold E
    rw [Nat.mul_comm (3^k)] at c'
    omega
  have pos : 0<E := by unfold E;positivity
  have coeff : 3^j*(2^d*(x+1)) = 2^j*(3^j*(3^k*u)+E) := by
    rw [←scale,pow_add,Nat.mul_comm (3^k),Nat.mul_assoc]
  rw [show cost r s h ≤ 11+j ↔ k≤11 by unfold cost;omega]
  show x<n ↔ k≤11
  rw [←Nat.add_lt_add_iff_right (k:=1)]
  rw [←Nat.mul_lt_mul_left (Nat.two_pow_pos d),←Nat.mul_lt_mul_left (show 0<3^j by positivity)]
  rw [coeff,orig,factor]
  have eq : 3^j*(2^j*2^(k+7)*u)=2^j*(3^j*(2^(k+7)*u)) := by ring
  rw [eq,Nat.mul_lt_mul_left (Nat.two_pow_pos j)]
  constructor
  · intro strict
    have less : 3^k*u<2^(k+7)*u := Nat.lt_of_mul_lt_mul_left
      ((Nat.le_add_right _ E).trans_lt strict)
    have diff := Nat.lt_of_mul_lt_mul_right less
    by_contra! large
    exact (high (by omega : 12≤k)).asymm diff
  · intro small
    have h := (compare pos size).mpr small
    have save := Nat.mul_lt_mul_of_pos_left h (show 0<3^j by positivity)
    rw [Nat.mul_add] at save
    have := Nat.le_mul_of_pos_left E (show 0<3^j by positivity)
    omega

theorem original_side {n q r s h c w : ℕ} (tr : Trace n q r s h c w)
    (big : 4478976<n) : right w<n ↔ cost r s h≤11 :=
  below tr big (j:=0) (by decide) (by simp)

theorem one_parent {n q r s h c w : ℕ} (tr : Trace n q r s h c w)
    (big : 4478976<n) : 2*w+1<n ↔ cost r s h≤12 :=
  below tr big (j:=1) (by decide) (by unfold right;omega)

theorem parent_unit {n q r s h c w : ℕ} (tr : Trace n q r s h c w) :
    (2*w+1)%3≠0 := by
  obtain ⟨_,entry,link⟩ := tr
  unfold right at link
  have lower : 3≤h := by omega
  by_cases long : 0<s
  · have test : 9 ∣ 2^(s+h+3)*(4*(3*w+2)+1) := by
      rw [link]
      have ds : 3 ∣ 3^s := dvd_pow_self _ long.ne'
      have dc : 3 ∣ c := by omega
      exact Nat.mul_dvd_mul ds (dvd_add (dvd_mul_of_dvd_left
        (dvd_pow_self _ (by omega : h≠0)) _) dc)
    have co : Nat.Coprime 9 (2^(s+h+3)) := (by decide : Nat.Coprime 9 2).pow_right _
    have := co.dvd_of_dvd_mul_left test
    omega
  · obtain rfl : s=0 := by omega
    rcases entry with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at link <;> omega

theorem parent_hit (w : ℕ) : (collatzStep^[2]) (2*w+1)=right w := by
  change collatzStep (collatzStep (2*w+1))=_
  simp only [collatzStep,Nat.even_iff,right]
  split_ifs <;> omega

theorem first_trace {q n r a s u w : ℕ} (src : Source q n r) (family : q=16*a+4)
    (rise : 27*a+8+1=2^s*u) (exit : 3^s*u=12*w+9) :
    Trace n q r s 3 63 w := by
  refine ⟨src,Or.inl ⟨rfl,rfl⟩,?_⟩
  have eq : 3^3*(4*q+3)+63=64*(27*a+8+1) := by omega
  rw [eq,rise,show 4*right w+1=3^s*u by unfold right;omega,Nat.add_assoc s,pow_add 2 s]
  ring

theorem second_trace {q n r a s u w : ℕ} (src : Source q n r) (family : q=32*a+19)
    (rise : 81*a+50+1=2^s*u) (exit : 3^s*u=12*w+9) :
    Trace n q r s 4 129 w := by
  refine ⟨src,Or.inr ⟨rfl,rfl⟩,?_⟩
  have eq : 3^4*(4*q+3)+129=128*(81*a+50+1) := by omega
  rw [eq,rise,show 4*right w+1=3^s*u by unfold right;omega,Nat.add_assoc s,pow_add 2 s]
  ring

open private reachable from CollatzMarks.Thin

/-- Meet a smaller unit by starting one odd input before the
swapped right hand value. The comparison uses the original n. -/
theorem rescue {n q r s h c w d : ℕ} (tr : Trace n q r s h c w)
    (big : 4478976<n) (swap : Swap q d w) (enough : cost r s h ≤ 12) :
    RunPair.Settled n := by
  have start := (Origin.replay (unique tr.source)).2.2.2.1
  obtain ⟨i,hi⟩ := reachable n (r+3)
  refine Or.inr ⟨2*w+1,(one_parent tr big).mpr enough,parent_unit tr,d+i,2,?_⟩
  rw [Function.iterate_add_apply,hi,start,parent_hit]
  exact swap.1

/-- The first entry has its own smaller unit preimage, regardless
of how many further odd inputs are observed. -/
theorem first_start {n q r a : ℕ} (src : Source q n r) (family : q=16*a+4)
    (few : r≤6) : RunPair.Settled n := by
  have st := (Origin.replay (unique src)).2.2.2.1
  obtain ⟨i,hi⟩ := reachable n (r+3)
  have small : 18*a+5<n := by
    obtain ⟨_,u,e,f⟩ := src
    interval_cases r <;> norm_num at e f <;> omega
  have step : (collatzStep^[2]) (18*a+5)=27*a+8 := by
    change collatzStep (collatzStep (18*a+5))=_
    simp only [collatzStep,Nat.even_iff]
    split_ifs <;> omega
  refine Or.inr ⟨18*a+5,small,by omega,6+i,2,?_⟩
  rw [Function.iterate_add_apply,hi,st,family,step]
  exact (first_entry a).1

theorem second_start {n q r a : ℕ} (src : Source q n r) (family : q=32*a+19)
    (few : r≤4) : RunPair.Settled n := by
  have st := (Origin.replay (unique src)).2.2.2.1
  obtain ⟨i,hi⟩ := reachable n (r+3)
  have small : 81*a+50<n := by
    obtain ⟨_,u,e,f⟩ := src
    interval_cases r <;> norm_num at e f <;> omega
  refine Or.inr ⟨81*a+50,small,by omega,8+i,0,?_⟩
  rw [Function.iterate_add_apply,hi,st,family]
  exact (second_entry a).1

def twos (x : ℕ) : ℕ × ℕ :=
  if h : x%2=0 ∧ 0<x then
    let p := twos (x/2)
    (p.1+1,p.2)
  else (0,x)
termination_by x
decreasing_by omega

private theorem twos_pow {u : ℕ} (hu : Odd u) (r : ℕ) :
    twos (2^r*u)=(r,u) := by
  have unit := Nat.odd_iff.mp hu
  induction r with
  | zero => simp only [pow_zero,one_mul];rw [twos,dif_neg (by omega)]
  | succ r ih =>
    have pos := Nat.mul_pos (Nat.two_pow_pos r) (by omega : 0<u)
    rw [pow_succ',Nat.mul_assoc,twos,dif_pos (by omega)]
    simp only [Nat.mul_div_cancel_left _ (by decide : 0<2),ih]

def long (r h v : ℕ) : Prop :=
  let z := twos (v+1)
  (3^z.1*z.2)%4=1 ∧ 12 < cost r z.1 h
instance (r h v : ℕ) : Decidable (long r h v) := by unfold long;dsimp only;infer_instance

/-- Both tests inspect the actual offset exit, including a run
longer than any preselected binary window. -/
def hold (q r : ℕ) : Prop :=
  (q%16=4 → 7≤r ∧ long r 3 (27*(q/16)+8)) ∧
  (q%32=19 → 5≤r ∧ long r 4 (81*(q/32)+50))
instance (q r : ℕ) : Decidable (hold q r) := by unfold hold;infer_instance

private theorem unsettled {n : ℕ} (fail : LeastUnitFailure n) : ¬ RunPair.Settled n := by
  rintro (done|⟨y,small,yu,m⟩)
  · exact fail.bad done
  · exact fail.no_meeting small yu m

private theorem needed {n q r v h c d : ℕ} (fail : LeastUnitFailure n)
    (src : Source q n r) (off : Offset q d v)
    (trace : ∀ s u w, v+1=2^s*u → 3^s*u=12*w+9 → Trace n q r s h c w) :
    long r h v := by
  obtain ⟨_,_,_,leftPath,rightPath⟩ := Origin.replay (unique src)
  obtain ⟨s,u,e,odd,hit|⟨w,exit,swap⟩⟩ := off.exit
  · exact (unsettled fail (after_single fail.mod_four leftPath rightPath hit.2)).elim
  · unfold long
    rw [e,twos_pow odd]
    dsimp only
    exact ⟨by omega,lt_of_not_ge (fun small => unsettled fail (rescue
      (trace _ _ _ e exit) (fail.above CollatzMarks.Cycle.checked_floor) swap small))⟩

theorem necessary {n q r : ℕ} (fail : LeastUnitFailure n) (src : Source q n r) :
    hold q r := by
  constructor
  · intro rem
    obtain ⟨a,rfl⟩ : ∃ a, q=16*a+4 := ⟨q/16,by omega⟩
    rw [show (16*a+4)/16=a by omega]
    exact ⟨lt_of_not_ge (fun small => unsettled fail (first_start src rfl small)),
      needed (c:=63) fail src (first_entry a) (fun _ _ _ => first_trace src rfl)⟩
  · intro rem
    obtain ⟨a,rfl⟩ : ∃ a, q=32*a+19 := ⟨q/32,by omega⟩
    rw [show (32*a+19)/32=a by omega]
    exact ⟨lt_of_not_ge (fun small => unsettled fail (second_start src rfl small)),
      needed (c:=129) fail src (second_entry a) (fun _ _ _ => second_trace src rfl)⟩

end CollatzMarks.Trade
