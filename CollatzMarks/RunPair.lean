import CollatzMarks.GateCount

/-! Least failing positive starts prime to three. A smaller companion
in this argument need only be prime to three. It need not be a return
checkpoint. -/

namespace CollatzMarks

structure LeastUnitFailure (n : ℕ) : Prop where
  unit : n%3≠0
  bad : ¬ReachesOne n
  smaller : ∀ y < n, y%3≠0 → ReachesOne y

namespace LeastUnitFailure
open private reachable from CollatzMarks.Thin

theorem positive {n : ℕ} (h : LeastUnitFailure n) : 0<n := by
  have := h.unit
  omega

/-- Choosing a minimum among failing units is legitimate even when
the first supplied failing integer is a multiple of three. -/
theorem of_failure {x : ℕ} (pos : 0<x) (bad : ¬ReachesOne x) :
    ∃ n, LeastUnitFailure n := by
  classical
  obtain ⟨a,u,odd,hx⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  have hs : collatzStep u=3*u+1 := by
    rw [collatzStep,if_neg]
    exact Nat.not_even_iff_odd.mpr odd
  have hit : (collatzStep^[a+1]) x=3*u+1 := by
    rw [hx,Function.iterate_succ_apply',halve_pow,hs]
  have exists_bad : ∃ n : ℕ, n%3≠0 ∧ ¬ReachesOne n := by
    refine ⟨3*u+1,by omega,fun done => bad ?_⟩
    rw [←reachesOne_iterate_iff x (a+1),hit]
    exact done
  obtain ⟨un,miss⟩ := Nat.find_spec exists_bad
  refine ⟨Nat.find exists_bad,un,miss,?_⟩
  intro y small hy
  by_contra fail
  exact small.not_ge (Nat.find_min' exists_bad ⟨hy,fail⟩)

theorem iff_none : CollatzTarget ↔ ∀ n : ℕ, ¬LeastUnitFailure n := by
  constructor
  · exact fun all n h => h.bad (all n h.positive)
  · intro none x hx
    change ReachesOne x
    by_contra bad
    obtain ⟨n,h⟩ := of_failure hx bad
    exact none n h

theorem at_most {x n : ℕ} (h : LeastUnitFailure n) (unit : x%3≠0) (bad : ¬ReachesOne x) :
    n≤x := le_of_not_gt fun small => bad (h.smaller _ small unit)

theorem no_meeting {x n : ℕ} (h : LeastUnitFailure n)
    (small : x<n) (unit : x%3≠0) (meet : Meet n x) : False :=
  h.bad (meet.reachesOne_iff.mpr (h.smaller x small unit))

theorem high {n : ℕ} (h : LeastUnitFailure n) (t : ℕ) : n≤(shortcut^[t]) n := by
  have unit : (shortcut^[t]) n%3≠0 := by
    induction t with
    | zero => exact h.unit
    | succ t ih =>
      rw [Function.iterate_succ_apply',shortcut]
      split <;> omega
  obtain ⟨j,e⟩ := reachable n t
  exact le_of_not_gt (fun lt => h.no_meeting lt unit ⟨j,0,e⟩)

theorem above {n F : ℕ} (h : LeastUnitFailure n) (floor : Cycle.Floor F) : F<n :=
  lt_of_not_ge fun small => h.bad (floor n h.positive small)

theorem mod_four {n : ℕ} (h : LeastUnitFailure n) : n%4=3 := by
  have pos := h.positive
  have big := h.above Cycle.checked_floor
  have odd : n%2≠0 := by
    intro even
    have := h.high 1
    simp [shortcut,even] at this
    omega
  by_contra ne
  have even : ((3*n+1)/2)%2=0 := by omega
  have drop := h.high 2
  change n≤shortcut (shortcut n) at drop
  rw [show shortcut n=(3*n+1)/2 by simp [shortcut,odd]] at drop
  simp only [shortcut,even,if_true] at drop
  omega

/-- If n is two modulo three, its immediate odd parent is smaller.
That parent must be divisible by three and above the verified floor. -/
theorem odd_parent {n : ℕ} (h : LeastUnitFailure n) (res : n%3=2) :
    n%9=5 ∧ ∀ F, Cycle.Floor F → 3*F+1 < 2*n := by
  let p := (2*n-1)/3
  have big := h.above Cycle.checked_floor
  have eq : 3*p+1=2*n := by dsimp [p];omega
  have step : shortcut p=n := by simp [shortcut,show p%2≠0 by omega,eq]
  obtain ⟨i,hi⟩ := visits_shortcut p
  have bad : ¬ReachesOne p := by rw [←reachesOne_iterate_iff p i,hi,step]; exact h.bad
  have mult : p%3=0 := by
    by_contra un
    exact bad (h.smaller _ (by omega) un)
  refine ⟨by omega,?_⟩
  intro F floor
  have t : F<p := lt_of_not_ge (fun le => bad (floor _ (by omega) le))
  omega

theorem phases {n : ℕ} (h : LeastUnitFailure n) :
    n%12=7 ∨ n%36=23 := by
  have a := h.mod_four
  have b := h.unit
  by_cases res : n%3=2
  · have := (h.odd_parent res).1
    omega
  omega

end LeastUnitFailure

namespace RunPair

def partner (n : ℕ) := (3*n-1)/4

def Rising (n r : ℕ) : Prop := ∀ i<r, (shortcut^[i]) n%2=1

private theorem odd_end {n r u : ℕ} (hu : u%2=1) (hn : n+1=2^r*u) :
    Rising n r ∧ (shortcut^[r]) n%2=0 := by
  induction r generalizing n u with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact ⟨fun i h => False.elim (by omega),by change n%2=0; omega⟩
  | succ r ih =>
    have e : n+1=2*(2^r*u) := by rw [hn,pow_succ',Nat.mul_assoc]
    have odd : n%2≠0 := by omega
    have first : shortcut n=(3*n+1)/2 := by simp [shortcut,odd]
    have h : shortcut n+1=2^r*(3*u) := by
      rw [first, Nat.mul_left_comm]
      omega
    obtain ⟨rise,done⟩ := ih (by omega : (3*u)%2=1) h
    rw [Function.iterate_succ_apply]
    refine ⟨?_,done⟩
    rintro (_|j) hj
    · change n%2=1;omega
    · rw [Function.iterate_succ_apply]
      exact rise j (by omega)

theorem exit_exists {n : ℕ} (hn : n%4=3) :
    ∃ r, Rising n (r+2) ∧ (shortcut^[r+2]) n%2=0 := by
  obtain ⟨a,u,odd,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n+1 ≠ 0)
  have hu := Nat.odd_iff.mp odd
  have hi : 2≤a := by
    by_contra! lo
    interval_cases a <;> norm_num at he <;> omega
  obtain ⟨r,rfl⟩ : ∃ r, a=r+2 := ⟨a-2,by omega⟩
  exact ⟨r,odd_end hu he⟩

/-- During the rise, the original is two shortcut steps ahead. -/
theorem parallel {n r : ℕ} (hn : n%4=3) (h : Rising n (r+2)) :
    (shortcut^[r+2]) n=3*(shortcut^[r]) (partner n)+2 ∧
    (shortcut^[r]) (partner n)%3=2 := by
  induction r with
  | zero =>
    change shortcut (shortcut n)=3*partner n+2 ∧ partner n%3=2
    simp [shortcut,partner,show n%2≠0 by omega,show ((3*n+1)/2)%2≠0 by omega]
    omega
  | succ r ih =>
    obtain ⟨e,_⟩ := ih fun j hj => h j (by omega)
    have odd := h (r+2) (by omega)
    rw [e] at odd
    rw [show r+1+2=r+2+1 by omega,Function.iterate_succ_apply' shortcut (r+2),
      Function.iterate_succ_apply' shortcut r,e]
    have ho : (shortcut^[r]) (partner n)%2≠0 := by omega
    simp [shortcut,ho,odd]
    omega


open private reachable from CollatzMarks.Thin

theorem partner_facts {n : ℕ} (hn : n%4=3) :
    partner n<n ∧ partner n%3=2 ∧ 4*partner n+1=3*n := by
  unfold partner
  omega

private theorem two_steps {v : ℕ} (h : v%4=2) :
    (shortcut^[2]) (3*v+2)=(shortcut^[2]) v := by
  change shortcut (shortcut (3*v+2))=shortcut (shortcut v)
  have a : (3*v+2)%2=0 := by omega
  have b : ((3*v+2)/2)%2=0 := by omega
  have c : v%2=0 := by omega
  have d : v/2%2≠0 := by omega
  simp only [shortcut,a,b,c,d,if_true,if_false]
  omega

/-- Two successive even inputs immediately after the odd run give a
specific, strictly smaller companion for every possible run length. -/
theorem two_even {n r : ℕ} (hn : n%4=3) (h : Rising n (r+2))
    (last : (shortcut^[r+2]) n%4=0) :
    (shortcut^[r+4]) n=(shortcut^[r+2]) (partner n) := by
  obtain ⟨eq,_⟩ := parallel hn h
  have side : (shortcut^[r]) (partner n)%4=2 := by omega
  rw [show r+4=2+(r+2) by omega,Function.iterate_add_apply,
    show (shortcut^[r+2]) (partner n)=(shortcut^[2]) ((shortcut^[r]) (partner n)) by
      rw [←Function.iterate_add_apply,Nat.add_comm],eq]
  exact two_steps side

theorem meeting {n r : ℕ} (hn : n%4=3) (h : Rising n (r+2))
    (last : (shortcut^[r+2]) n%4=0) : Meet n (partner n) := by
  obtain ⟨i,hi⟩ := reachable n (r+4)
  obtain ⟨j,hj⟩ := reachable (partner n) (r+2)
  exact ⟨i,j,hi.trans ((two_even hn h last).trans hj.symm)⟩

/-- A single even input leaves an explicit pair at a common parameter.
It is an open question whether their later trajectories must meet. -/
theorem one_even {n r : ℕ} (hn : n%4=3) (h : Rising n (r+2))
    (last : (shortcut^[r+2]) n%4=2) :
    ∃ q, (shortcut^[r+3]) n=18*q+13 ∧
      (shortcut^[r+2]) (partner n)=3*q+2 := by
  obtain ⟨eq,res⟩ := parallel hn h
  let y := (shortcut^[r]) (partner n)
  have hy : y=12*(y/12)+8 := by dsimp [y];omega
  let q := y/12
  have f1 : shortcut ((shortcut^[r+2]) n)=18*q+13 := by
    rw [shortcut, if_pos (by omega)]
    rw [eq]
    change (3*y+2) / 2 = 18*(y/12)+13
    omega
  have f2 : (shortcut^[2]) y = 3*q+2 := by
    change shortcut (shortcut y)=3*(y/12)+2
    simp only [shortcut,show y%2=0 by omega,show y/2%2=0 by omega,if_true]
    omega
  exact ⟨q,by rw [Function.iterate_succ_apply'];exact f1,
    by rw [Nat.add_comm r 2, Function.iterate_add_apply];exact f2⟩

theorem no_double {n r : ℕ} (fail : LeastUnitFailure n) (h : Rising n (r+2)) :
    (shortcut^[r+2]) n%4≠0 := by
  intro last
  obtain ⟨small,unit,_⟩ := partner_facts fail.mod_four
  exact fail.no_meeting small (by omega) (meeting fail.mod_four h last)

theorem separate_orbits {n : ℕ} (fail : LeastUnitFailure n) :
    ∃ q, ¬ ReachesOne (18*q+13) ∧ ReachesOne (3*q+2) := by
  obtain ⟨small,unit,_⟩ := partner_facts fail.mod_four
  obtain ⟨r,h,even⟩ := exit_exists fail.mod_four
  have diff := no_double fail h
  obtain ⟨q,a,b⟩ := one_even fail.mod_four h (by omega)
  refine ⟨q,?_,?_⟩
  · obtain ⟨j,jh⟩ := reachable n (r+3)
    rw [←a,←jh,reachesOne_iterate_iff]
    exact fail.bad
  · obtain ⟨j,jh⟩ := reachable (partner n) (r+2)
    rw [←b,←jh,reachesOne_iterate_iff]
    exact fail.smaller _ small (by omega)

/-- A single family of pair questions with no time synchronization. -/
theorem collatz_iff_pairs : CollatzTarget ↔
    ∀ q : ℕ, Meet (18*q+13) (3*q+2) := by
  constructor
  · intro all q
    obtain ⟨i,h⟩ := all (18*q+13) (by omega)
    obtain ⟨j,g⟩ := all (3*q+2) (by omega)
    exact ⟨i,j,h.trans g.symm⟩
  · intro pairs
    apply LeastUnitFailure.iff_none.mpr
    intro n fail
    obtain ⟨q,miss,good⟩ := separate_orbits fail
    exact miss ((pairs q).reachesOne_iff.mpr good)

/-- The weaker transfer of convergence is already sufficient. -/
theorem collatz_iff_transfer : CollatzTarget ↔
    ∀ q : ℕ, ReachesOne (3*q+2) → ReachesOne (18*q+13) := by
  constructor
  · intro all q _
    exact all _ (by omega)
  · intro transfer
    apply LeastUnitFailure.iff_none.mpr
    intro n fail
    obtain ⟨q,miss,good⟩ := separate_orbits fail
    exact miss (transfer _ good)


/-- After the start, the same two-even pattern is impossible while
the path remains within the bottom third above its least failing unit. -/
theorem later_run {n t r : ℕ} (fail : LeastUnitFailure n)
    (hn : (shortcut^[t]) n%4=3) (h : Rising ((shortcut^[t]) n) (r+2))
    (last : (shortcut^[r+2]) ((shortcut^[t]) n)%4=0) :
    4*n < 3*(shortcut^[t]) n := by
  obtain ⟨_,unit,eq⟩ := partner_facts hn
  obtain ⟨i,hi⟩ := reachable n t
  have meet : Meet n ((shortcut^[t]) n) := ⟨i,0,hi⟩
  have le : n ≤ partner ((shortcut^[t]) n) := le_of_not_gt (fun small =>
    fail.no_meeting small (by omega) (meet.trans (meeting hn h last)))
  omega

/-- The general question expressed directly with the explicit companion. -/
theorem collatz_iff_partner : CollatzTarget ↔ ∀ n : ℕ, n%4=3 → Meet n (partner n) := by
  constructor
  · intro all n res
    obtain ⟨_,other,_⟩ := partner_facts res
    obtain ⟨i,h⟩ := all n (by omega)
    obtain ⟨j,g⟩ := all (partner n) (by omega)
    exact ⟨i,j,h.trans g.symm⟩
  · intro pairs
    apply LeastUnitFailure.iff_none.mpr
    intro n fail
    obtain ⟨small,unit,_⟩ := partner_facts fail.mod_four
    exact fail.no_meeting small (by omega) (pairs n fail.mod_four)

/-- The smaller companion reaches the meeting point in fewer ordinary
steps, even though that point lies above both starts. -/
theorem at_79 : partner 79=59 ∧ (collatzStep^[10]) 79=101 ∧
    (collatzStep^[7]) 59=101 ∧ 79<101 := by decide +kernel

end RunPair
end CollatzMarks
