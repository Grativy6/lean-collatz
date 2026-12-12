import CollatzMarks.Turns
import CollatzMarks.Carry
namespace CollatzMarks.Cycle

def sweep := (4*2^71)/3
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem sweep_cover : Blocks.Pass sweep (3*(10000*sweep)+7223) (10000*sweep) 72 := by
  unfold Blocks.Pass
  decide +kernel

theorem low_rate :
    PowerCheck.test (3*(10000*sweep)+7223) (10000*sweep) 72057431991 114208327604 false = true := by
  decide +kernel


open Thin
open private odds_next reachable from CollatzMarks.Thin

/-- A period below the reference bound must enter the first third
of the interval above the finite input. -/
theorem must_enter {n p : ℕ} (hn : 2<n) (hp : 0<p) (cycle : (shortcut^[p]) n=n)
    (short : p<217976794617) : ∃ t, (shortcut^[t]) n ≤ sweep := by
  by_contra! high
  have hb : 0<10000*sweep := by decide
  have aboveBound := upper (by decide) hb sweep_cover (by omega) high cycle
  have pos : 0 < odds p n := by
    by_contra! h
    rw [show odds p n=0 by omega,pow_zero,pow_zero,Nat.mul_one] at aboveBound
    exact (Nat.pow_lt_pow_right (by decide : 1<2) hp).not_ge (by simpa using aboveBound)
  have target := (period_pair (a:=103768467013) (b:=65470613321)
    (by decide) hb pos (lower hp cycle) aboveBound (by decide +kernel) low_rate).1
  exact short.not_ge target

private theorem no_threes {x p : ℕ} (pos : 0<x) (hp : 0<p)
    (cycle : (shortcut^[p]) x=x) : x%3≠0 := by
  have strip (t y : ℕ) (h : (shortcut^[t]) y%3=0) :
      y%3=0 ∧ y=2^t*(shortcut^[t]) y := by
    induction t generalizing y with
    | zero => exact ⟨h,by simp⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply] at h ⊢
      obtain ⟨unit,eq⟩ := ih _ h
      by_cases even : y%2=0
      · have step : shortcut y = y/2 := by simp [shortcut,even]
        rw [pow_succ',Nat.mul_assoc,←eq,step]
        omega
      · simp [shortcut,even] at unit
        omega
  intro bad
  have drop := (strip p x (by rw [cycle];exact bad)).2
  rw [cycle] at drop
  have bigger := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right
    (by decide : 1<2) hp) pos
  simp only [pow_zero,one_mul] at bigger
  exact bigger.ne drop

private theorem unit_one {x p : ℕ} (floor : Floor (2^71)) (hp : 0<p)
    (cycle : (shortcut^[p]) x=x) (large : 2^71<x) (small : x≤sweep) : x%3=1 := by
  have xu := no_threes (by omega) hp cycle
  by_contra wrong
  let z := (2*x-1)/3
  have odd : z%2≠0 := by dsimp [z];omega
  have hit : shortcut z=x := by simp [shortcut,odd,z];omega
  obtain ⟨i,hi⟩ := visits_shortcut z
  have hz : ReachesOne z := floor z (by dsimp [z];omega) (by
    unfold sweep at small
    dsimp [z]
    omega)
  rw [← reachesOne_iterate_iff z i,hi,hit] at hz
  exact never_one (by omega) hp cycle hz

private theorem local_growth {n t F : ℕ} (high : ∀ i, F < (shortcut^[i]) n) :
    2^t*F^(odds t n)*(shortcut^[t]) n ≤ (3*F+1)^(odds t n)*n := by
  induction t with
  | zero => simp [odds,shortcutProfile]
  | succ t ih =>
    let x := (shortcut^[t]) n
    have h : 2*F^(oddUpdate x)*shortcut x ≤ (3*F+1)^(oddUpdate x)*x := by
      by_cases e : x%2=0
      · simp [oddUpdate,shortcut,e];omega
      have hx : F<x := high t
      have eq : 2*shortcut x=3*x+1 := by simp [shortcut,e];omega
      rw [show oddUpdate x=1 by simp [oddUpdate,e],pow_one,pow_one,
        Nat.mul_comm 2,Nat.mul_assoc,eq,Nat.mul_succ, Nat.add_mul,one_mul,
        ← Nat.mul_assoc F 3, Nat.mul_comm F 3]
      omega
    rw [Function.iterate_succ_apply',odds_next,pow_succ,pow_add,pow_add]
    calc
      _ = (2^t*F^(odds t n))*(2*F^(oddUpdate x)*shortcut x) := by dsimp [x];ring
      _ ≤ (2^t*F^(odds t n))*((3*F+1)^(oddUpdate x)*x) := Nat.mul_le_mul_left _ h
      _ = (3*F+1)^(oddUpdate x)*(2^t*F^(odds t n)*x) := by ring
      _ ≤ (3*F+1)^(oddUpdate x)*((3*F+1)^(odds t n)*n) := Nat.mul_le_mul_left _ ih
      _ = _ := by dsimp [x];ring

/-- Necessary odd-count inequality at every prefix starting at a
minimum. The rational bound is checked by integer arithmetic. -/
theorem high_prefix {n : ℕ} (high : ∀ i, 2^71<(shortcut^[i]) n)
    (least : ∀ i, n≤(shortcut^[i]) n) {t : ℕ} (ht : 0<t) :
    6586818670*t < 10439860591*odds t n := by
  let F := 2^71
  let s := odds t n
  have hm : 2^71<n := high 0
  have upper : 2^t*F^s ≤ (3*F+1)^s :=
    Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left _ (least t)).trans (local_growth high)) (by omega : 0<n)
  have sp : 0<s := by
    by_contra! h
    rw [show s=0 by omega,pow_zero,pow_zero,Nat.mul_one] at upper
    exact (Nat.pow_lt_pow_right (by decide : 1<2) ht).not_ge (by simpa using upper)
  exact ratio_upper (by decide : 0<F) sp upper (by decide +kernel)

/-- Finite gate at the smallest point of any remaining cycle. -/
def Candidate (x : ℕ) : Prop :=
  2^71 < x ∧ x ≤ sweep ∧ x%12=7 ∧
    ∀ i, 0 < i → i ≤ 68 → 6586818670*i < 10439860591*odds i x

/-- It suffices to find a drop anywhere on the future path of each
integer admitted by the finite gate. -/
def Clear := ∀ x, Candidate x → ∃ i, (shortcut^[i]) x < x

private theorem fixed_at {n p : ℕ} (cycle : (shortcut^[p]) n=n) (t : ℕ) :
    (shortcut^[p]) ((shortcut^[t]) n)=(shortcut^[t]) n := by
  rw [←Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,cycle]

theorem locate_minimum (floor : Floor (2^71)) {n p : ℕ}
    (hn : 2<n) (hp : 0<p) (cycle : (shortcut^[p]) n=n)
    (short : p<217976794617) :
    ∃ t, let x := (shortcut^[t]) n
         Candidate x ∧ (∀ j, x ≤ (shortcut^[j]) x) ∧
         (shortcut^[p]) x=x ∧ 13012221340 ≤ minima x p := by
  classical
  have exists_point : ∃ y : ℕ, ∃ t, (shortcut^[t]) n=y := ⟨n,0,rfl⟩
  let x := Nat.find exists_point
  obtain ⟨t,ht⟩ : ∃ t, (shortcut^[t]) n=x := Nat.find_spec exists_point
  have min (j : ℕ) : x ≤ (shortcut^[j]) n := Nat.find_min' exists_point ⟨j,rfl⟩
  have least (j : ℕ) : x ≤ (shortcut^[j]) x := by
    conv_rhs => rw [←ht,←Function.iterate_add_apply]
    exact min _
  have ret := fixed_at cycle t
  rw [ht] at ret
  obtain ⟨i,hi⟩ := must_enter hn hp cycle short
  have high := above floor (show 0<n by omega) (never_one hn hp cycle) t
  rw [ht] at high
  have upper := (min i).trans hi
  have phase := unit_one floor hp ret high upper
  have odd : x%2≠0 := by
    intro even
    have le := least 1
    simp [shortcut,even] at le
    omega
  have seven : x%12=7 := by
    by_contra fail
    have even : ((3*x+1)/2)%2=0 := by omega
    have le := least 2
    change x≤shortcut (shortcut x) at le
    rw [show shortcut x=(3*x+1)/2 by simp [shortcut,odd]] at le
    simp only [shortcut,even,if_true] at le
    omega
  have highAll (j : ℕ) := high.trans_le (least j)
  refine ⟨t,?_⟩
  dsimp only
  rw [ht]
  exact ⟨⟨high,upper,seven,fun _ h _ => high_prefix highAll least h⟩,
    least,ret,(sole_exception floor (by omega) hp ret short).2.2⟩

theorem period_of_clear (floor : Floor (2^71)) (clear : Clear) {n p : ℕ}
    (hn : 2<n) (hp : 0<p) (cycle : (shortcut^[p]) n=n) : 217976794617 ≤ p := by
  by_contra! short
  obtain ⟨t,h,least,_⟩ := locate_minimum floor hn hp cycle short
  obtain ⟨j,drop⟩ := clear _ h
  exact (least j).not_gt drop

end CollatzMarks.Cycle
