import CollatzMarks.Guards.Long

/-!
All-depth control. Reading each successive parity puts each lift in exactly
one branch. Charging 12 to an odd and 7 to an even gives an exact total
mass without ever assuming independence of actual forward trajectories.
-/
namespace CollatzMarks.Guards

open Mode Finset Thin
open private count_le from CollatzMarks.Window
open private next_counts from CollatzMarks.GateCount
open private odds_next loop_count from CollatzMarks.Thin
open private score_rise from CollatzMarks.RunGate
open private odd_end from CollatzMarks.RunPair
open private odd_split to_short from CollatzMarks.RisingPrice

theorem high_score {q n d : ℕ} (pos : 0<d) (ok : read q n d≠out) :
    enough d (odds d n) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' pos
  rw [odds_next]
  by_contra wrong
  exact ok (by rw [read,step.eq_def,if_pos (.inr wrong)])

def mass (d u : ℕ) := 12^u*7^(d-u)

/-- The analogue of the coordinator's score_mass with two nontrivial weights. -/
theorem exact_mass (d : ℕ) : ∑ n ∈ range (2^d), mass d (odds d n) = 19^d := by
  induction d with
  | zero => simp [odds,shortcutProfile,mass]
  | succ d ih =>
    rw [pow_succ 2 d,Nat.mul_two,sum_range_add,←sum_add_distrib,
        pow_succ' 19 d,←ih,Finset.mul_sum]
    apply sum_congr rfl
    intro n _
    let u := odds d n
    have le : u≤d := count_le _ _
    have split : mass (d+1) u+mass (d+1) (u+1) = 19*mass d u := by
      unfold mass
      rw [show d+1-u=d-u+1 by omega,show d+1-(u+1)=d-u by omega,pow_succ,pow_succ]
      ring
    rcases next_counts d n with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact split
    · exact (Nat.add_comm _ _).trans split

private theorem compare_power {u v x y : ℕ} (total : u+v=x+y) (le : u≤x) :
    12^u*7^v ≤ 12^x*7^y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [show v=k+y by omega,pow_add,pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (by decide : 7≤12) k))).trans_eq (by ring)

/-- Raise to power 34 to clear the rational cutoff. -/
theorem expensive {b u : ℕ} (pos : 0<b) (hi : enough (20*b) u) (cap : u≤20*b) :
    2^b*19^(20*b) < 2^(20*b)*mass (20*b) u := by
  have key : 2^34*19^680 < 2^680*(12^429*7^251) := by decide +kernel
  have charge : 429*b ≤ u*34 := by unfold enough at hi;omega
  apply (Nat.pow_lt_pow_iff_left (by decide : 34≠0)).mp
  calc
    _ = (2^34*19^680)^b := by
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
        Nat.mul_comm b 34,show 20*b*34=680*b by omega]
    _ < (2^680*(12^429*7^251))^b := Nat.pow_lt_pow_left key pos.ne'
    _ = 2^(680*b)*(12^(429*b)*7^(251*b)) := by
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul]
    _ ≤ 2^(680*b)*(12^(u*34)*7^((20*b-u)*34)) :=
        Nat.mul_le_mul_left _ (compare_power (by omega) charge)
    _ = _ := by
      rw [mass,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,show 20*b*34=680*b by omega]

/-- Fewer than one in 2^b of the binary words of length 20b survive.
The stronger arm b>0 is essential for the strict inequality. -/
theorem fraction (q : ℕ) {b : ℕ} (pos : 0<b) :
    2^b*(accepted q (20*b)).card < 2^(20*b) := by
  let d := 20*b
  let s := accepted q d
  by_cases nonempty : s.Nonempty
  · have one (x : ℕ) (hx : x ∈ s) : 2^b*19^d < 2^d*mass d (odds d x) := by
      have h := (mem_filter.mp hx).2
      exact expensive pos (high_score (by omega : 0<20*b) h) (count_le _ _)
    obtain ⟨x,hx⟩ := nonempty
    have sumless : (∑ _ ∈ s, 2^b*19^d) < ∑ x ∈ s, 2^d*mass d (odds d x) :=
      sum_lt_sum (fun y hy ↦ (one y hy).le) ⟨x,hx,one x hx⟩
    have subset : s ⊆ range (2^d) := filter_subset _ _
    have strict : 2^b*s.card*19^d < 2^d*19^d := calc
      _ = ∑ _ ∈ s, 2^b*19^d := by rw [sum_const,smul_eq_mul];ring
      _ < _ := sumless
      _ ≤ ∑ x ∈ range (2^d), 2^d*mass d (odds d x) := sum_le_sum_of_subset subset
      _ = _ := by rw [← Finset.mul_sum,exact_mass]
    exact Nat.lt_of_mul_lt_mul_right strict
  · have none : accepted q (20*b)=∅ := not_nonempty_iff_eq_empty.mp nonempty
    rw [none,card_empty,Nat.mul_zero]
    exact Nat.two_pow_pos _

/-- A convergent path eventually fails the guard at every later depth. -/
theorem eventual {n : ℕ} (good : ReachesOne n) :
    ∃ D, ∀ d≥D, (n%2^d,n%27) ∉ codes d := by
  obtain ⟨j,hj⟩ := good
  obtain ⟨t,ht,_⟩ := to_short (by decide : 1%2=1) hj
  refine ⟨4*(t+1),?_⟩
  intro d late mem
  have ok := accepted_iff.mp (mem_product.mp mem).1
  have high := high_score (by omega : 0<d) ok
  have pieces := odd_split t (d-t) n
  rw [Nat.sub_add_cancel (by omega : t≤d),ht] at pieces
  have first := count_le t n
  have tail := (loop_count (d-t)).1
  unfold enough odds at high
  unfold odds at tail
  omega

/-- A separate all-index argument would be necessary to force this exit. -/
theorem fixed_input_iff : CollatzTarget ↔ ∀ n>4478976, ∃ d, (n%2^d,n%27) ∉ codes d := by
  constructor
  · intro all n large
    obtain ⟨d,after⟩ := eventual (n:=n) (all n (by omega))
    exact ⟨d,after d le_rfl⟩
  intro exits
  apply LeastUnitFailure.iff_none.mpr
  intro n fail
  obtain ⟨d,no⟩ := exits n (fail.above CollatzMarks.Cycle.checked_floor)
  apply no
  refine mem_product.mpr ⟨accepted_iff.mpr (unconditional fail d),(ternary_iff n).mpr ⟨?_,?_⟩⟩
  · have := fail.phases
    omega
  · exact fun h ↦ (RunPair.surviving_parent fail h).1

private theorem all_odd {n d : ℕ} (h : RunPair.Rising n d) :
    read 8 n d≠out := by
  induction d with
  | zero => exact (by decide : free≠out)
  | succ d ih =>
    have prev : RunPair.Rising n d := fun i hi ↦ h i (by omega)
    have prior := ih prev
    have bit : oddUpdate ((shortcut^[d]) n)=1 := by simp [oddUpdate,h d (Nat.lt_succ_self _)]
    have high : enough (d+1) (d+1) := by unfold enough;omega
    rw [read,bit,score_rise prev,step.eq_def,if_neg (not_or_intro prior (not_not.mpr high)),if_pos rfl]
    unfold onOdd
    split_ifs <;> decide

/-- An arbitrarily large, genuinely convergent start survives any fixed
finite set of depths. Its low d binary digits are ones, and its residue
modulo 27 is one. -/
theorem arbitrary_finite {d B : ℕ} : ∃ n≥B, ReachesOne n ∧
    (∀ i≤d, (n%2^i,n%27) ∈ codes i) ∧ (∃ D, ∀ i≥D, (n%2^i,n%27) ∉ codes i) := by
  let z := 2^d-1
  let base := Nat.chineseRemainder ((by decide : Nat.Coprime 2 27).pow_left d) z 1
  obtain ⟨u,large,done⟩ := Progression.convergent_in_every_address d 3 base.val B
  let n := base.val+2^d*3^3*u
  have same : n ≡ base.val [MOD 2^d*27] := Nat.add_mul_mod_self_left _ _ _
  have bin : n ≡ z [MOD 2^d] := (same.of_dvd (dvd_mul_right _ _)).trans base.property.1
  have rem : n%27=1 := (same.of_dvd (dvd_mul_left _ _)).trans base.property.2
  have many : B≤n := large.trans ((Nat.le_mul_of_pos_left u
    (Nat.mul_pos (Nat.two_pow_pos d) (Nat.pow_pos (by decide : 0<3) (n:=3)))).trans
    (Nat.le_add_left _ _))
  have run := (odd_end (by decide : 1%2=1) (show z+1=2^d*1 by
    have := Nat.two_pow_pos d
    unfold z
    omega)).1
  have top : read 8 n d ≠ out := by rw [read_equal 8 bin]; exact all_odd run
  refine ⟨n,many,done,?_,eventual done⟩
  intro i hi
  exact mem_product.mpr ⟨accepted_iff.mpr (previous_live (q:=8) hi top),by rw [rem];exact (by decide : 1 ∈ ternary)⟩

end CollatzMarks.Guards
