import CollatzMarks.Rewind

/-! A finite stopping-time implication. The clock here is the
shortcut clock of the returned parent, not the original path. -/
namespace CollatzMarks.Near
open Thin Origin RunPair Roll
open private envelope count_le from CollatzMarks.Window
open private reachable from CollatzMarks.Thin

/-- One odd shortcut multiplies by at most 3073/2048 above 1024. -/
private theorem upper {p t : ℕ} (h : ∀ i<t, 1024≤(shortcut^[i]) p) :
    2^t*1024^(odds t p)*(shortcut^[t]) p ≤ 3073^(odds t p)*p := by
  induction t generalizing p with
  | zero => simp [odds,shortcutProfile]
  | succ t ih =>
    have st : 2*1024^(oddUpdate p)*shortcut p ≤ 3073^(oddUpdate p)*p := by
      have high : 1024≤p := h 0 (by omega)
      by_cases e : p%2=0 <;> simp [shortcut,oddUpdate,e] <;> omega
    have tail := ih (p:=shortcut p) (fun i lt => by
      rw [←Function.iterate_succ_apply];exact h _ (by omega))
    let u := odds t (shortcut p)
    change 2^(t+1)*1024^(u+oddUpdate p)*(shortcut^[t+1]) p ≤ 3073^(u+oddUpdate p)*p
    rw [pow_succ,pow_add,pow_add,Function.iterate_succ_apply]
    calc
      _ = 2*1024^(oddUpdate p)*(2^t*1024^u*(shortcut^[t]) (shortcut p)) := by ring
      _ ≤ 2*1024^(oddUpdate p)*(3073^u*shortcut p) := Nat.mul_le_mul_left _ tail
      _ = 3073^u*(2*1024^(oddUpdate p)*shortcut p) := by ring
      _ ≤ 3073^u*(3073^(oddUpdate p)*p) := Nat.mul_le_mul_left _ st
      _ = _ := by ring

def margin (d u : ℕ) :=
  decide (3^u < 2^d → 73*3073^u < 72*(2^d*1024^u))

set_option maxHeartbeats 1400000 in
private theorem table : (List.range 65).all (fun d =>
    (List.range (d+1)).all (margin d))=true := by decide +kernel

theorem margin_through {u d : ℕ} (e : u≤d) (bound : d≤64) :
    3^u < 2^d → 73*3073^u < 72*(2^d*1024^u) := by
  have row := List.all_eq_true.mp table d (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp row u (List.mem_range.mpr (by omega)))

/-- If the comparison number is within 73/72 of n, its own first
drop through step 64 crosses n too, possibly after an earlier crossing. -/
theorem transfer {n p d : ℕ} (floor : 1024≤n) (close : 72*p≤73*n) (limit : d≤64)
    (drop : (shortcut^[d]) p<p) : ∃ i≤d, (shortcut^[i]) p<n := by
  by_contra! none
  have base : 0<n := by omega
  have high := none d le_rfl
  let u := odds d p
  let y := (shortcut^[d]) p
  have low : 3^u*(p+1)≤2^d*(y+1) := (envelope d p).1
  have less : 3^u<2^d := Nat.lt_of_mul_lt_mul_right
    (low.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ drop) (Nat.two_pow_pos _)))
  have price := margin_through (u:=u) (count_le d p) limit less
  have top : 2^d*1024^u*y≤3073^u*p := upper (fun i hi => floor.trans (none i hi.le))
  have imposs : 72*(2^d*1024^u*n) < 72*(2^d*1024^u*n) := calc
    _ ≤ 72*(2^d*1024^u*y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ high)
    _ ≤ 72*(3073^u*p) := Nat.mul_le_mul_left _ top
    _ = 3073^u*(72*p) := by ring
    _ ≤ 3073^u*(73*n) := Nat.mul_le_mul_left _ close
    _ = 73*3073^u*n := by ring
    _ < 72*(2^d*1024^u)*n := Nat.mul_lt_mul_of_pos_right price base
    _ = _ := by ring
  exact irrefl _ imposs

theorem settled {n p d : ℕ} (floor : 1024≤n) (close : 72*p≤73*n)
    (unit : p%3≠0) (meet : Meet n p) (limit : d≤64) (drop : (shortcut^[d]) p<p) :
    Settled n := by
  obtain ⟨i,_,small⟩ := transfer floor close limit drop
  have keeps (t : ℕ) : (shortcut^[t]) p%3≠0 := by
    induction t with
    | zero => exact unit
    | succ t ih =>
      rw [Function.iterate_succ_apply',shortcut]
      split <;> omega
  obtain ⟨j,hj⟩ := reachable p i
  exact Or.inr ⟨_,small,keeps i,meet.trans ⟨j,0,hj⟩⟩

/-- Every cost-thirteen swap has a two-step parent on the safe
side of the ratio bound. No restriction on which entry was used. -/
theorem price_thirteen {n q r s h c w : ℕ} (tr : Trade.Trace n q r s h c w)
    (big : 4478976<n) (price : Trade.cost r s h=13) : 72*(2*w+1) ≤ 73*n := by
  unfold Trade.cost at price
  obtain ⟨⟨_,u,eq,orig⟩,entry,link⟩ := tr
  let D := 2^(s+h+3)
  have small : s≤10 := by omega
  have margin : 3^s ≤ 58*2^s := by interval_cases s <;> decide
  have coefficient : 3^s*c≤117*D := by
    have e := Nat.mul_le_mul margin (by omega : c≤129)
    have factor : 2^s*64≤D := by
      have hlt := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega : s+6≤s+h+3)
      rw [pow_add] at hlt
      exact hlt
    omega
  have left : D*(6*(2*w+1)+3) = 3^13*u + 3^s*c := by
    rw [show 6*(2*w+1)+3=4*right w+1 by unfold right;omega]
    unfold D
    rw [link,eq,Nat.mul_add,Nat.mul_left_comm (3^h),
      ←Nat.mul_assoc (3^r),←Nat.mul_assoc (3^s),←pow_add,←pow_add]
    rw [show s+(r+h)=13 by omega]
  have start : D*(n+1)=2^18*u := by
    unfold D
    rw [orig,←Nat.mul_assoc,←pow_add,show s+h+3+(r+2)=18 by omega]
  rw [Nat.mul_add D,Nat.mul_left_comm D 6] at left
  rw [Nat.mul_add D,Nat.mul_one] at start
  have high := Nat.mul_le_mul_left D big.le
  apply Nat.le_of_mul_le_mul_left _ (show 0<D by unfold D;positivity)
  rw [Nat.mul_left_comm D 72,Nat.mul_left_comm D 73]
  omega

theorem parent_meeting {n q r w d : ℕ} (src : Source q n r) (swap : Swap q d w) :
    Meet n (2*w+1) := by
  obtain ⟨i,hi⟩ := reachable n (r+3)
  have start := (Origin.replay (unique src)).2.2.2.1
  refine ⟨d+i,2,?_⟩
  rw [Function.iterate_add_apply,hi,start,Trade.parent_hit]
  exact swap.1

theorem rescue {n q r s h c w d j : ℕ} (tr : Trade.Trace n q r s h c w)
    (swap : Swap q d w) (big : 4478976<n) (price : Trade.cost r s h=13)
    (lim : j≤64) (dip : (shortcut^[j]) (2*w+1)<2*w+1) : Settled n :=
  settled (by omega) (price_thirteen tr big price) (Trade.parent_unit tr)
    (parent_meeting tr.source swap) lim dip

end CollatzMarks.Near
