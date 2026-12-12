import CollatzMarks.Exit

/-! Honest swaps in the 81-divisible case. The original start,
the offset pair and the two independent meeting clocks are kept apart. -/
namespace CollatzMarks.LateSwap

open Roll Origin
open private shift_multiple from CollatzMarks.DeepAncestors
open private all_odd from CollatzMarks.Guards.Mass
open private twos_pow from CollatzMarks.Trade
open private reachable from CollatzMarks.Thin

/-- Exact two-adic certificate for a finite meeting. -/
def Scheduled (q : ℕ) : Prop :=
  ∃ k u : ℕ, Odd u ∧ 55*q+36=2^(6*k+5)*u

theorem scheduled_iff (q : ℕ) :
    Scheduled q ↔ (Trade.twos (55*q+36)).1%6=5 := by
  constructor
  · rintro ⟨k,u,odd,eq⟩
    rw [eq,twos_pow odd]
    dsimp only
    omega
  · obtain ⟨e,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : 55*q+36 ≠ 0)
    rw [eq,twos_pow odd]
    intro rem
    change e%6=5 at rem
    exact ⟨e/6,u,odd,by rw [show 6*(e/6)+5=e by omega];exact eq⟩

def run (d : ℕ) := 6*(d+4)+1
def base (d : ℕ) := 3^(run d)/4
def ray (d j : ℕ) := base d + 3^(run d+2)*j

private theorem phase2 (t : ℕ) : 2^(6*t+3) ≡ 8 [MOD 9] := by
  have e := (show 2^6 ≡ 1 [MOD 9] by decide).pow t
  rw [←pow_mul,one_pow] at e
  rw [pow_add,show (2:ℕ)^3=8 by decide]
  have m := e.mul_right 8
  rw [one_mul] at m
  exact m

private theorem phase3 (d : ℕ) : 3^(run d)%4=3 := by
  have e := (show 3^6 ≡ 1 [MOD 4] by decide).pow (d+4)
  rw [←pow_mul,one_pow] at e
  unfold run
  rw [pow_succ]
  exact e.mul_right 3

private theorem ray_form (d j : ℕ) :
    4*ray d j+3=3^(run d)*(1+36*j) := by
  have h := Nat.mod_add_div (3^(run d)) 4
  rw [phase3] at h
  rw [ray,base,Nat.mul_add,Nat.add_right_comm,show 4*(3^(run d)/4)+3=3^(run d) by omega,
    pow_add 3]
  ring

private theorem data (d j : ℕ) :
    let q := ray d j
    let r := run d
    ∃ n, Source q n r ∧ 4478976<n ∧ n%9=7 ∧ q%81=60 := by
  let r := run d
  let u := 1+36*j
  let n := 2^(r+2)*u-1
  have low : 25≤r := by unfold r run;omega
  have high : 2^27 ≤ 2^(r+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have large := high.trans (Nat.le_mul_of_pos_right _ (show 0<u by unfold u;omega))
  have n1 : n+1=2^(r+2)*u := Nat.sub_add_cancel (by omega)
  have ternary : n%9=7 := by
    have e : 2^(r+2)*u ≡ 8*1 [MOD 9] := (phase2 (d+4)).mul (show u ≡ 1 [MOD 9] by
      unfold u Nat.ModEq
      omega)
    rw [←n1,Nat.ModEq] at e
    omega
  have mod4 : n%4=3 := by
    rw [pow_add 2 r,Nat.mul_comm (2^r),Nat.mul_assoc] at n1
    norm_num at n1
    omega
  have dv : 81 ∣ 4*ray d j+3 := by
    rw [ray_form]
    exact (show 3^4 ∣ 3^(run d) from pow_dvd_pow _ (by omega : 4≤r)).trans (dvd_mul_right _ _)
  exact ⟨n,⟨Or.inl (by omega),u,ray_form _ _,n1⟩,by omega,ternary,by omega⟩

/-- The initial run passes any d observed parities. Unlike the earlier
all-odd witness for the original start, the decoded exit really swaps. -/
theorem retained {d j : ℕ} (bits : ray d j%64=4) :
    (∀ i≤d, Exit.Pass i (ray d j)) ∧ ray d j%1296=708 := by
  let q := ray d j
  obtain ⟨n,src,big,mod9,mod81⟩ := data d j
  have dec := unique src
  have rise := (Origin.replay dec).2.1
  have qr : q%16=4 := by unfold q;omega
  have a : PairGate.active q := by
    rw [PairGate.active,if_pos mod81]
    exact ⟨Or.inl (by unfold q;omega),by unfold q;omega,by unfold q;omega⟩
  have h : Trade.hold q (run d) := by
    refine ⟨fun _ => ⟨by unfold run;omega,?_⟩,fun e => False.elim (by omega)⟩
    let v := 27*(q/16)+8
    have even : v%4=0 := by unfold v q;omega
    have odd : Odd (v+1) := Nat.odd_iff.mpr (by omega)
    have val : Trade.twos (v+1)=(0,v+1) := by
      simpa only [pow_zero,one_mul] using twos_pow odd 0
    change (3^(Trade.twos (v+1)).1*(Trade.twos (v+1)).2)%4=1 ∧
      12 < Trade.cost (run d) (Trade.twos (v+1)).1 3
    rw [val]
    simp only [Trade.cost,pow_zero,one_mul,run]
    omega
  refine ⟨fun i hi => ?_,by omega⟩
  unfold Exit.Pass
  rw [show Exit.start (ray d j)=n by simp [Exit.start,dec],
    show Exit.excess (ray d j)=run d by simp [Exit.excess,dec]]
  exact ⟨a,big,h,(Guards.ternary_iff n).mpr (by omega),
    all_odd (fun l hl => rise l (by unfold run;omega))⟩

/-- A swap to a smaller parameter is real. Even the immediate parent
of its new right side need not lie below the original start. -/
theorem genuine {d j : ℕ} (bits : ray d j%64=4) :
    let q := ray d j
    ∃ w < q, Swap q 8 w ∧ Exit.start q < right w ∧ Exit.start q < 2*w+1 := by
  let q := ray d j
  obtain ⟨n,src,_,_,_⟩ := data d j
  have dec := unique src
  obtain ⟨_,u,scale,start⟩ := src
  have growth (r : ℕ) (lo : 12≤r) : 32*2^(r+2) ≤ 3^r := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [show 12+m+2=14+m by omega,pow_add,pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have large : 32*(n+1) ≤ 4*q+3 := by
    rw [start,←Nat.mul_assoc,show 4*q+3=3^(run d)*u from scale]
    exact Nat.mul_le_mul_right _ (growth _ (by unfold run;omega))
  have form : q=64*(q/64)+4 := by unfold q;omega
  have hit : Swap q 8 (9*(q/64)) := by
    have h := swap_eight (q/64)
    rwa [←form] at h
  have origin : Exit.start q=n := by unfold q Exit.start;rw [dec];rfl
  refine ⟨9*(q/64),by change _ < q;omega,hit,?_⟩
  change Exit.start q < right (9*(q/64)) ∧ Exit.start q < 2*(9*(q/64))+1
  rw [origin,right]
  omega

/-- Prescribe the exact number of eight-step blocks. All higher
digits preserve both the schedule and the initial swap. -/
theorem align (d k : ℕ) :
    ∃ a, ∀ z : ℕ,
      let q := ray d (a+2^(6*(k+1)+6)*z)
      q%64=4 ∧ Scheduled q ∧ First q (8*(k+2)) := by
  let l := 6*(k+1)+5
  let c := 55*3^(run d+2)
  let v := 55*base d+36
  have cop : c.Coprime (2^(l+1)) :=
    ((by decide : Nat.Coprime 55 2).mul_left
      ((by decide : Nat.Coprime 3 2).pow_left _)).pow_right _
  obtain ⟨a,ha⟩ := shift_multiple cop (Nat.two_pow_pos _) (v+2^l)
  refine ⟨a,fun z => ?_⟩
  let q := ray d (a+2^(l+1)*z)
  have dv : 2^(l+1) ∣ (55*q+36)+2^l := by
    rw [show 55*q+36+2^l=v+2^l+c*a+2^(l+1)*(c*z) by unfold q ray v c;ring]
    exact dvd_add ha (dvd_mul_right _ _)
  obtain ⟨b,hb⟩ := dv
  rw [pow_succ 2 l,mul_assoc] at hb
  have pos : 0<b := by
    by_contra! lo
    rw [show b=0 by omega,Nat.mul_zero,Nat.mul_zero] at hb
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le pos
  have fact : 55*q+36=2^l*(2*m+1) := by
    rw [show 2^l*(2*(1+m))=2^l*(2*m+1)+2^l by ring] at hb
    omega
  have small : 64 ∣ 55*q+36 := by
    rw [fact]
    exact (pow_dvd_pow 2 (by unfold l;omega : 6≤l)).trans (dvd_mul_right _ _)
  change q%64=4 ∧ Scheduled q ∧ First q (8*((k+1)+1))
  exact ⟨by omega,⟨k+1,_,⟨m,rfl⟩,fact⟩,scheduled (u:=2*m+1) ⟨_,rfl⟩ fact⟩

private theorem square {q D : ℕ} (h : First q D) (size : 2*12^D≤right q) :
    ∀ i ≤ D, ∀ j ≤ D, atLeft q i=atRight q j ↔ i=D ∧ j=D := by
  intro i hi j hj
  constructor
  · intro e
    have same := clocks_equal size hi hj e
    subst j
    have ht := le_antisymm hi (le_of_not_gt fun lt => h.2 i lt e)
    exact ⟨ht,ht⟩
  · rintro ⟨rfl,rfl⟩
    exact h.1

/-- A chosen future component, arbitrary size, all finite guard tests
through depth d, and a prescribed exact meeting deadline on both clocks. -/
theorem simultaneous (d k B : ℕ) {x : ℕ} (pos : 0<x) :
    let D := 8*(k+2)
    ∃ q ≥ B, q%1296=708 ∧
      (∀ i≤d, Exit.Pass i q) ∧ Scheduled q ∧
      (∃ w<q, Swap q 8 w ∧ Exit.start q < right w ∧ Exit.start q < 2*w+1) ∧
      (∀ i ≤ D, ∀ j ≤ D, atLeft q i=atRight q j ↔ i=D ∧ j=D) ∧
      Meet (left q) x ∧ Meet (right q) x := by
  let D := 8*(k+2)
  let L := 6*(k+1)+6
  obtain ⟨a,ha⟩ := align d k
  obtain ⟨z,hz,_,meet⟩ := Progression.meets_every_address pos L (run d+3)
    (right (ray d a)) (B+2*12^D)
  let j := a+2^L*z
  let q := ray d j
  have eq : right q = right (ray d a)+2^L*3^(run d+3)*z := by
    unfold right q ray j
    rw [show run d+3=run d+2+1 by omega,pow_succ 3 (run d+2)]
    ring
  rw [←eq] at meet
  have high : B+2*12^D ≤ q := by
    have jz : z≤j := (Nat.le_mul_of_pos_left z (Nat.two_pow_pos L)).trans (Nat.le_add_left _ _)
    have jq : j≤q := (Nat.le_mul_of_pos_left j
      (Nat.pow_pos (by decide : 0<3) : 0<3^(run d+2))).trans (Nat.le_add_left _ _)
    exact hz.trans (jz.trans jq)
  have bits : ray d j%64=4 := (ha z).1
  have first : First q D := (ha z).2.2
  obtain ⟨keep,rem⟩ := retained bits
  have size : 2*12^D ≤ right q := by unfold right;omega
  exact ⟨q,by omega,rem,keep,(ha z).2.1,genuine bits,square first size,first.meet.trans meet,meet⟩

/-- The right-side premise can be true on actual retained examples
without a meeting within any proposed fixed pair of clock budgets. -/
theorem delayed (d H B : ℕ) :
    ∃ q ≥ B, q%1296=708 ∧ (∀ i ≤ d, Exit.Pass i q) ∧ Scheduled q ∧
      ReachesOne (right q) ∧ ReachesOne (left q) ∧
      (∀ i ≤ H, ∀ j ≤ H, atLeft q i ≠ atRight q j) ∧
      (∃ D, ∀ t ≥ D, ¬ Exit.Pass t q) := by
  obtain ⟨q,high,rem,ok,sched,_,only,meetL,meetR⟩ := simultaneous d H B (by decide : 0<1)
  have yes : ReachesOne 1 := ⟨0,rfl⟩
  have done := meetL.reachesOne_iff.mpr yes
  refine ⟨q,high,rem,ok,sched,meetR.reachesOne_iff.mpr yes,done,?_,Exit.leaves done⟩
  intro i hi j hj same
  have both := (only i (by omega) j (by omega)).mp same
  omega

/-- Delete all these certified meetings without reversing the original implication. -/
theorem cleared {q : ℕ} (s : Scheduled q) : Meet (left q) (right q) := by
  obtain ⟨_,_,odd,eq⟩ := s
  exact (scheduled odd eq).meet

theorem reduced (depth : ℕ → ℕ) :
    CollatzTarget ↔ ∀ q, Exit.Pass (depth q) q → ¬Scheduled q →
      ReachesOne (right q) → ReachesOne (left q) := by
  rw [Exit.transfer depth]
  constructor
  · exact fun tests q ok _ yes => tests q ok yes
  · intro tests q ok yes
    by_cases s : Scheduled q
    · exact (cleared s).reachesOne_iff.mpr yes
    · exact tests q ok s yes

/-- A small worked example. Both start above the reconstructed minimum
candidate after the swap, even allowing one extra parent. -/
def sample := 30075707652

theorem sample_verified :
    Exit.start sample=2472574975 ∧ Exit.excess sample=13 ∧ Exit.Pass 15 sample ∧
    Swap sample 8 4229396388 ∧ 2472574975<2*4229396388+1 ∧
    atLeft sample 16=10705659610 ∧ atRight sample 16=10705659610 ∧
    atRight sample 189=1 ∧ Scheduled sample ∧
    (∀ i j : Fin 17, atLeft sample i.val = atRight sample j.val ↔ i.val=16 ∧ j.val=16) := by
  have swap : Swap sample 8 4229396388 := swap_eight 469932932
  have clock : Scheduled sample := (scheduled_iff _).mpr (by decide +kernel)
  refine ⟨?_,?_,?_,swap,by decide,?_,?_,?_,clock,?_⟩ <;> decide +kernel


end CollatzMarks.LateSwap
