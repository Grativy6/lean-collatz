import CollatzMarks.Window

/-! Reading a smaller seventeen-family index from an observed ordinary state.
The companion reaches the observed value in at most 63 ordinary steps. -/

namespace CollatzMarks.Handoff

/-- The step after the seven-step reduction takes three ordinary moves to
the ternary address with the same index. -/
theorem three_after_seven (q : ℕ) : (collatzStep^[3]) (5 + 108*q) = 4 + 81*q := by
  rw [show 5+108*q = 4*(1+27*q)+1 by ring, three_steps_four_one]
  ring

private def phaseAt (a : ℕ) : Option ℕ :=
  (List.range 54).find? (fun d ↦ (2^d * a) % 81 == 4)

/-- Number of doublings needed to reach four modulo 81, in one period.
A multiple of three has no such address. -/
def alignmentPhase (y : ℕ) : Option ℕ := phaseAt (y % 81)

private theorem phase_table : ∀ a : Fin 81, ∀ d : Fin 54,
    phaseAt a.val = some d.val ↔ (2^d.val * a.val) % 81 = 4 := by decide +kernel

private theorem phase_exists_table : ∀ a : Fin 81, a.val % 3 ≠ 0 →
    (phaseAt a.val).isSome = true := by decide +kernel

theorem has_phase {y : ℕ} (h : y%3 ≠ 0) : (alignmentPhase y).isSome = true := by
  apply phase_exists_table ⟨y%81,Nat.mod_lt _ (by decide)⟩
  rwa [show (⟨y%81,Nat.mod_lt y (by decide)⟩ : Fin 81).val % 3 = y%3 from
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 81)]

theorem two_pow_mod_81 (j : ℕ) : 2^j ≡ 2^(j%54) [MOD 81] := by
  have h : 2^(54*(j/54)) ≡ 1 [MOD 81] := by
    rw [pow_mul]
    simpa only [one_pow] using (by decide : 2^54 ≡ 1 [MOD 81]).pow (j/54)
  calc
    2^j = 2^(j%54) * 2^(54*(j/54)) := by rw [← pow_add, Nat.mod_add_div]
    _ ≡ 2^(j%54) * 1 [MOD 81] := h.mul_left _
    _ = _ := Nat.mul_one _

theorem phase_iff (y j : ℕ) :
    alignmentPhase y = some (j%54) ↔ (2^j*y) % 81 = 4 := by
  have ht := phase_table ⟨y%81, Nat.mod_lt _ (by decide)⟩ ⟨j%54,Nat.mod_lt _ (by decide)⟩
  have he : 2^j*y ≡ 2^(j%54)*(y%81) [MOD 81] := (two_pow_mod_81 j).mul (by
    change y%81 = (y%81)%81; rw [Nat.mod_mod])
  change (2^j*y)%81 = (2^(j%54)*(y%81))%81 at he
  change alignmentPhase y = some (j%54) ↔ (2^(j%54)*(y%81))%81=4 at ht
  rwa [he]

private theorem phase_lt {y e : ℕ} (h : alignmentPhase y = some e) : e < 54 :=
  List.mem_range.mp (List.mem_of_find?_eq_some (show (List.range 54).find? (fun d ↦ (2^d * (y%81)) % 81 == 4) = some e from h))

/-- Exact test for a smaller companion whose ten-step endpoint is a pure
doubling of the observed state. Every eligible exponent has the same phase. -/
theorem smaller_doubling_iff (q y : ℕ) :
    (∃ r < q, ∃ d : ℕ, 4 + 81*r = 2^d*y) ↔
    ∃ e, alignmentPhase y = some e ∧ 2^e*y < 4 + 81*q := by
  constructor
  · rintro ⟨r,hr,d,he⟩
    have hm : (2^d*y)%81 = 4 := by rw [← he]; omega
    have hle := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mod_le d 54))
    exact ⟨_,(phase_iff y d).mpr hm,by omega⟩
  · rintro ⟨e,hp,hl⟩
    have hm : (2^e*y)%81 = 4 := (phase_iff y e).mp (by rwa [Nat.mod_eq_of_lt (phase_lt hp)])
    have hdiv := Nat.mod_add_div (2^e*y) 81
    refine ⟨(2^e*y)/81,by omega,e,by omega⟩

/-- A successful reading gives the index, the ordinary meeting state and
both clocks. The original search time is allowed to depend on the index. -/
theorem read_companion {q t y e : ℕ} (hv : (collatzStep^[t]) (5+108*q) = y)
    (hp : alignmentPhase y = some e) (hl : 2^e*y < 4+81*q) :
    let r := (2^e*y)/81
    r < q ∧ e < 54 ∧ (collatzStep^[t+7]) (17+384*q) = y ∧
      (collatzStep^[e+10]) (17+384*r) = y := by
  have hmod : (2^e*y)%81=4 := (phase_iff y e).mp (by rwa [Nat.mod_eq_of_lt (phase_lt hp)])
  have hdiv := Nat.mod_add_div (2^e*y) 81
  have he : 4+81*((2^e*y)/81) = 2^e*y := by omega
  refine ⟨by omega, phase_lt hp, ?_, ?_⟩
  · rw [Function.iterate_add_apply, (return_17 q).1, hv]
  · rw [Function.iterate_add_apply, Progression.seventeen_after_ten, he, halve_pow]

/-- Run the comparison on an observed ordinary value. The result is the
specific smaller index, when the aligned checkpoint is small enough. -/
def smallerIndex? (q y : ℕ) : Option ℕ := do
  let e ← alignmentPhase y
  let r := (2^e*y)/81
  if r < q then some r else none

theorem smallerIndex?_spec (q y r : ℕ) : smallerIndex? q y = some r ↔
    ∃ e, alignmentPhase y = some e ∧ 2^e*y=4+81*r ∧ r<q := by
  cases hp : alignmentPhase y with
  | none => simp [smallerIndex?,hp]
  | some e =>
    have hm : (2^e*y)%81=4 := (phase_iff y e).mp (by rwa [Nat.mod_eq_of_lt (phase_lt hp)])
    have div := Nat.mod_add_div (2^e*y) 81
    simp only [smallerIndex?,hp,Option.some.injEq,exists_eq_left']
    change (if (2^e*y)/81 < q then some ((2^e*y)/81) else none) = some r ↔ _
    split <;> simp_all <;> omega

/-- A reported index supplies a witness for the original ordinary orbits;
only the companion clock has a uniform bound. -/
theorem reported_handoff {q t y r : ℕ} (hv : (collatzStep^[t]) (5+108*q)=y)
    (report : smallerIndex? q y = some r) :
    r < q ∧ ∃ j ≤ 63, (collatzStep^[t+7]) (17+384*q) = (collatzStep^[j]) (17+384*r) := by
  obtain ⟨e,hp,he,hr⟩ := (smallerIndex?_spec q y r).mp report
  obtain ⟨_,hb,hx,hy⟩ := read_companion hv hp (by omega : 2^e*y<4+81*q)
  have hi : (2^e*y)/81=r := by rw [he]; omega
  rw [hi] at hy
  exact ⟨hr,e+10,by omega,hx.trans hy.symm⟩

/-- The absence of a uniform two-clock radius still permits a fixed bound
on the companion's clock. The qualifying read on the original orbit is
the open quantified obligation. At a hit of one the read returns index zero. -/
theorem collatz_iff_eventual_read : CollatzTarget ↔ ∀ q > 0, ∃ t y e : ℕ,
    (collatzStep^[t]) (5+108*q) = y ∧ alignmentPhase y = some e ∧ 2^e*y < 4+81*q := by
  constructor
  · intro h q hq
    obtain ⟨t,ht⟩ := h (5+108*q) (by omega)
    exact ⟨t,1,2,ht,by decide,by norm_num; omega⟩
  · intro h
    apply Window.collatz_iff_seventeen_descent.mpr
    intro q
    by_cases h0 : q = 0
    · subst q; exact .inl ⟨12, by decide⟩
    · obtain ⟨t,y,e,hv,hp,hl⟩ := h q (by omega)
      obtain ⟨hr,_,hx,hy⟩ := read_companion hv hp hl
      exact .inr ⟨_,hr,_,_,hx.trans hy.symm⟩

/-- After stripping the initial `a` twos from four modulo 81, the phase
of the next odd numerator depends only on `a mod 18`. -/
def numeratorPhase (a : ℕ) : ℕ :=
  [48,40,0,34,42,46,12,22,18,16,6,28,30,4,36,52,24,10][a%18]?.getD 54

private theorem numerator_table : ∀ i : Fin 54, ∀ t : Fin 81,
    (2^i.val*t.val)%81 = 4 →
      alignmentPhase (3*t.val+1) = some (numeratorPhase i.val) := by decide +kernel

private theorem numerator_phase_le (a : ℕ) : numeratorPhase a ≤ 52 := by
  have tab : ∀ i : Fin 18, numeratorPhase i.val ≤ 52 := by decide +kernel
  simpa only [numeratorPhase, Nat.mod_mod] using tab ⟨a%18,Nat.mod_lt _ (by decide)⟩

/-- Given an exact next odd mark, its endpoint's alignment can be read
from the initial number of twos and the new mark alone. -/
theorem phase_after_first_mark {q a u k v : ℕ} (hx : 4+81*q = 2^a*u)
    (hk : 3*u+1 = 2^k*v) :
    alignmentPhase v = some ((numeratorPhase a+k)%54) := by
  have hres : (2^a*u)%81=4 := by rw [← hx]; omega
  have hm : 2^a*u ≡ 2^(a%54)*(u%81) [MOD 81] :=
    (two_pow_mod_81 a).mul (by change u%81=(u%81)%81; rw [Nat.mod_mod])
  have hnum := numerator_table ⟨a%54,Nat.mod_lt _ (by decide)⟩ ⟨u%81,Nat.mod_lt _ (by decide)⟩
    ((show (2^(a%54)*(u%81))%81 = (2^a*u)%81 from hm.symm).trans hres)
  have hbase : alignmentPhase (3*u+1) = some (numeratorPhase a) := by
    have hu : (3*(u%81)+1)%81 = (3*u+1)%81 := by omega
    simpa only [alignmentPhase, hu, numeratorPhase, Nat.mod_mod_of_dvd a (by decide : 18 ∣ 54)] using hnum
  apply (phase_iff v _).mpr
  have hb : (2^(numeratorPhase a)*(3*u+1))%81 = 4 :=
    (phase_iff _ _).mp (by rwa [Nat.mod_eq_of_lt (by have := numerator_phase_le a; omega : numeratorPhase a < 54)])
  rwa [pow_add, Nat.mul_assoc, ← hk]

private theorem mark_sign {a u k v e : ℕ} (hu : 1 < u) (hc : 3*u+1 = 2^k*v) :
    2^e*v < 2^a*u ↔ e+2 ≤ k+a := by
  have hv : 2^k*(2^e*v) = 2^e*(3*u+1) := by rw [hc]; ring
  have hx : 2^k*(2^a*u) = 2^(k+a)*u := by rw [pow_add]; ring
  by_cases h : e+2 ≤ k+a
  · refine iff_of_true ?_ h
    apply Nat.lt_of_mul_lt_mul_left (a := 2^k)
    rw [hv,hx]
    calc _ < 2^e*(4*u) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
         _ = 2^(e+2)*u := by rw [pow_add]; ring
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) h)
  · refine iff_of_false ?_ h
    intro hlt
    have xlt := Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos k)
    rw [hx,hv] at xlt
    have back : 2^(k+a)*u ≤ 2^e*(3*u+1) := calc
      _ ≤ 2^(e+1)*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
      _ = 2^e*(2*u) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    omega

/-- Exact first-mark decision. An odd core of one has already finished.
The comparison uses just the initial number of halvings and the next mark. -/
theorem two_marks_decide {q a u k v : ℕ} (hu : 1 < u) (hx : 4+81*q = 2^a*u)
    (hc : 3*u+1 = 2^k*v) :
    (∃ e, alignmentPhase v = some e ∧ 2^e*v < 4+81*q) ↔
      numeratorPhase a + 2 ≤ a ∨ 54 ≤ numeratorPhase a + k := by
  have hp := phase_after_first_mark hx hc
  rw [hp,hx]
  simp only [Option.some.injEq, exists_eq_left']
  rw [mark_sign hu hc]
  have hb := numerator_phase_le a
  by_cases hw : numeratorPhase a + k < 54
  · rw [Nat.mod_eq_of_lt hw]; omega
  · have := Nat.mod_add_div (numeratorPhase a+k) 54
    omega

/-- A frequent whole family: every positive index divisible by eight passes
the first-mark test, for every possible next mark. -/
theorem first_mark_on_multiples_of_eight {j k v : ℕ} (hj : 0 < j)
    (hc : 3*(1+162*j)+1 = 2^k*v) :
    ∃ e, alignmentPhase v = some e ∧ 2^e*v < 4+81*(8*j) := by
  apply (two_marks_decide (q := 8*j) (a := 2) (by omega : 1 < 1+162*j) (by ring) hc).mpr
  exact .inl (by decide)

/-- The six ordinary steps after the drop from index eight reach the
ten-step endpoint for the smaller index six. -/
theorem eight_meets_six :
    (collatzStep^[6]) (5+108*8) = 490 ∧ (collatzStep^[10]) (17+384*6) = 490 ∧
      alignmentPhase 490 = some 0 := by decide +kernel

end CollatzMarks.Handoff
