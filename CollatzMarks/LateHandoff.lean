import CollatzMarks.HandoffRuns
import CollatzMarks.SplitCover

/-! Late, positive handoffs inside one specific surviving address. -/
namespace CollatzMarks.Handoff

private theorem split_last {x y J : ℕ} {w : List ℕ} (h : History 3 x (w ++ [J]) y) :
    ∃ z, History 3 x w z ∧ 3*z+1 = 2^J*y := by
  obtain ⟨z,hz,tail⟩ := history_append_iff.mp h
  cases tail with
  | cons _ _ hc last => cases last; exact ⟨z,hz,hc⟩

/-- Realize any positive mark word at an arbitrarily large index with
prescribed ternary digits, in any chosen positive component. -/
theorem word_at_index {target : ℕ} (htarget : 0 < target) (w : List ℕ)
    (hw : ∀ k ∈ w, 0 < k) (b d B : ℕ) (hdigit : d < 3^b) :
    ∃ q ≥ B, q % 3^b = d ∧ Meet (4+81*q) target ∧ ∃ y, History 3 (4+81*q) w y := by
  let D := 2^(w.sum+1)
  let M := 3^(b+4)
  let base := 4+81*d
  have hD : 0 < D := Nat.two_pow_pos _
  have hM : M = 81*3^b := by dsimp [M]; rw [pow_add]; ring
  have hthree : 0 < 3^b := Nat.pow_pos (by decide)
  have hbase : base < M := by dsimp [base]; omega
  obtain ⟨u,⟨_,z,hu⟩,_⟩ := unique_start_residue (a:=3) (by decide) w hw
  have co : Nat.Coprime D M := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  let seed := Nat.chineseRemainder co u base
  obtain ⟨s,hs,_,hmets⟩ := Progression.meets_every_address htarget (w.sum+1) (b+4) seed.val (B+1)
  let n := seed.val+D*(M*s)
  have hmeet : Meet n target := by simpa only [n,Nat.mul_assoc] using hmets
  have hd : n ≡ u [MOD D] := by
    change (seed.val+D*(M*s))%D=u%D
    rw [Nat.add_mul_mod_self_left]; exact seed.property.1
  have hm : seed.val % M = base :=
    (show seed.val % M = base % M from seed.property.2).trans (Nat.mod_eq_of_lt hbase)
  let v := seed.val/M+D*s
  let q := d+3^b*v
  have hn : n = 4+81*q := by
    have hdec : seed.val=base+M*(seed.val/M) := by have := Nat.mod_add_div seed.val M; omega
    calc
      n = seed.val + D*(M*s) := rfl
      _ = base+M*(seed.val/M) + D*(M*s) := congrArg (fun t ↦ t+D*(M*s)) hdec
      _ = base+M*v := by dsimp [v]; ring
      _ = 4+81*q := by dsimp [q,base]; rw [hM]; ring
  obtain ⟨y,hy⟩ := (hu.same_start_iff (by decide)).mpr hd
  have hv : B ≤ v := (show B≤s by omega).trans ((Nat.le_mul_of_pos_left s hD).trans (Nat.le_add_left _ _))
  have hq : B ≤ q := hv.trans ((Nat.le_mul_of_pos_left v hthree).trans (Nat.le_add_left _ _))
  refine ⟨q,hq,?_,hn ▸ hmeet,y,hn ▸ hy⟩
  dsimp only [q]; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hdigit]

private theorem project_five (s i : ℕ) :
    (collatzStep^[3]) ((collatzStep^[i]) (5+12*s)) = (collatzStep^[i]) (4+9*s) := by
  rw [← Function.iterate_add_apply, Nat.add_comm 3 i, Function.iterate_add_apply,
    show 5+12*s = 4*(1+3*s)+1 by ring, three_steps_four_one]
  congr 1
  ring

/-- The old search obstruction at four also applies to *every* smaller
five-modulo-twelve checkpoint at the post-drop state. -/
theorem no_early_five_companion {q T i j p : ℕ} (h2 : 2^(T+1) ∣ 5+81*q)
    (h3 : 3^(T+1) ∣ q) (hp : p%12=5) (hl : p < 5+108*q) (hi : i ≤ T) (hj : j ≤ T) :
    (collatzStep^[i]) (5+108*q) ≠ (collatzStep^[j]) p := by
  intro h
  obtain ⟨s,hs⟩ : ∃ s, p=5+12*s := ⟨p/12,by omega⟩
  obtain ⟨v,hv⟩ := h3
  have hme : (collatzStep^[i]) (4+81*q) = (collatzStep^[j]) (4+9*s) := by
    rw [hs,show 5+108*q=5+12*(9*q) by ring] at h
    have hh := ((project_five (9*q) i).symm.trans (congrArg (collatzStep^[3]) h)).trans (project_five s j)
    simpa only [← Nat.mul_assoc,Nat.reduceMul] using hh
  have hmod : 4 ≤ (4+9*s)%81 := by
    have he : ((4+9*s)%81)%9 = 4 := by rw [Nat.mod_mod_of_dvd _ (by decide : 9∣81)]; omega
    have := Nat.mod_le ((4+9*s)%81) 9
    omega
  have hn := Window.no_ordinary_meeting_of_lower_residue
    (show 2^(T+1) ∣ (4+81*q)+1 by convert h2 using 1; omega)
    (show ∃ t, 4+81*q=4+81*3^(T+1)*t from ⟨v,by rw [hv]; ring⟩) hmod hi hj hme
  omega

/-- These binary and ternary conditions identify the original candidate address. -/
theorem address_of_powers {q : ℕ} (h2 : 512 ∣ 5+81*q) (h3 : 81 ∣ q) :
    (5+108*q)%4478976=236201 := by
  obtain ⟨v,rfl⟩ := h3
  rw [Nat.dvd_iff_mod_eq_zero] at h2
  let t := v%512
  let k := v/512
  have hv : v=t+512*k := (Nat.mod_add_div v 512).symm
  have eq : 5+81*(81*v) = (5+6561*t)+512*(6561*k) := by
    conv_lhs => rw [hv]
    ring
  rw [eq, Nat.add_mul_mod_self_left] at h2
  have table : ∀ i : Fin 512, (5+6561*i.val)%512=0 → i.val=27 := by decide +kernel
  have h27 := table ⟨t,Nat.mod_lt _ (by decide)⟩ h2
  change t=27 at h27
  have he : 5+108*(81*v) = 236201+4478976*k := by rw [hv,h27]; ring
  rw [he,Nat.add_mul_mod_self_left]

/-- This is one specific address accepted by the earlier 44,697-class table. -/
theorem address_236201_survived : Route.Survivor 236201 := by unfold Route.Survivor; decide +kernel

set_option maxHeartbeats 1200000 in
/-- Arbitrarily late successful handoffs at one old address. Every finite
two-clock test there misses some starts, yet a longer exact word takes those
same starts to an explicit smaller positive index. -/
theorem late_handoff {target : ℕ} (htarget : 0 < target) (T B : ℕ) :
    ∃ q ≥ B, (5+108*q)%4478976=236201 ∧ Meet (5+108*q) target ∧
      (∀ i ≤ T, (collatzStep^[i]) (5+108*q) ≠ 1) ∧
      (∀ p < 5+108*q, p%12=5 → ∀ i ≤ T, ∀ j ≤ T,
        (collatzStep^[i]) (5+108*q) ≠ (collatzStep^[j]) p) ∧
      ∃ R r : ℕ, T < R ∧ 0 < r ∧ r < q ∧
        (collatzStep^[sufficientHalvings R + 1 + 2*R + 3]) (5+108*q) =
          (collatzStep^[10]) (17+384*r) := by
  let U := T+5
  let R := T+12
  let J := sufficientHalvings R
  let w := List.replicate R 1 ++ [J]
  have hR : 3 ≤ R := by dsimp [R]; omega
  have hJ : 0 < J := by dsimp [J,sufficientHalvings]; omega
  have hw : ∀ k ∈ w, 0 < k := by simp [w,hJ]
  obtain ⟨q,hq,hzero,hmets,y,hword⟩ := word_at_index htarget w hw (U+1) 0 (B+1) (Nat.pow_pos (by decide))
  have h3 : 3^(U+1) ∣ q := Nat.dvd_iff_mod_eq_zero.mpr hzero
  have hmeet : Meet (5+108*q) target := (show Meet (5+108*q) (4+81*q) from ⟨3,0,three_after_seven q⟩).trans hmets
  obtain ⟨z,hrun,hcut⟩ := split_last hword
  obtain ⟨u,_,hx,_⟩ := hrun.ones_parameters
  have hdiv : 2^(R+1) ∣ 5+81*q := ⟨u,by omega⟩
  have h2 := (pow_dvd_pow 2 (by dsimp [R,U]; omega : U+1 ≤ R+1)).trans hdiv
  have h2' : 512 ∣ 5+81*q := (pow_dvd_pow 2 (by dsimp [R]; omega : 9 ≤ R+1)).trans hdiv
  have h3' : 81 ∣ q := (pow_dvd_pow 3 (by dsimp [U]; omega : 4 ≤ U+1)).trans h3
  have early {i j p : ℕ} (hp : p%12=5) (hl : p<5+108*q) (hi : i≤U) (hj : j≤U) :=
    no_early_five_companion h2 h3 hp hl hi hj
  have hphase : J%54=26 := by dsimp [J,sufficientHalvings]; omega
  have drop := sufficient_halvings_drop hrun hcut
  obtain ⟨hlt,hvisit,hend⟩ := run_handoff (three_after_seven q) hrun hR hcut hphase drop
  have hy := hword.end_odd
  have hmod := (run_return_phase hrun hR hcut).mpr hphase
  refine ⟨q,by omega,address_of_powers h2' h3',hmeet,?_,?_, R,y/81,by dsimp [R]; omega,by omega,hlt,hvisit.trans hend.symm⟩
  · intro i hi hone
    have h5 : (collatzStep^[5]) 5 = 1 := by decide
    exact early (by decide : 5%12=5) (by omega) (by dsimp [U]; omega) (by dsimp [U]; omega) (hone.trans h5.symm)
  · intro p hl hp i hi j hj
    exact early hp hl (by dsimp [U]; omega) (by dsimp [U]; omega)

/-- A `[1,2]` block spends its middle one-cut before its two-cut. The
smallest ordinary state in the block is its start, and the endpoint is larger. -/
private theorem rising_pair {x z : ℕ} (h : History 3 x [1,2] z) :
    x < z ∧ ∀ j ≤ 5, x ≤ (collatzStep^[j]) x := by
  obtain ⟨m,h₁,h₂⟩ := history_append_iff.mp (show History 3 x ([1]++[2]) z from h)
  have hto : (collatzStep^[2]) x = m := h₁.ordinary
  have hend : (collatzStep^[5]) x = z := h.ordinary
  have e₁ : 3*x+1=2*m := by cases h₁ with | cons _ _ he tail => cases tail; exact he
  have e₂ : 3*m+1=4*z := by cases h₂ with | cons _ _ he tail => cases tail; exact he
  have ho := h.start_odd
  have hm := h₂.start_odd
  have s1 : collatzStep x=3*x+1 := by simp [collatzStep,Nat.even_iff,show x%2≠0 by omega]
  have s3 : collatzStep m=4*z := by simp [collatzStep,Nat.even_iff,show m%2≠0 by omega, e₂]
  have s4 : collatzStep (4*z) = 2*z := by
    rw [show 4*z=2*(2*z) by ring]; simp [collatzStep]
  refine ⟨by omega,?_⟩
  intro j hj
  have cases' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · simp only [Function.iterate_one,s1]; omega
  · rw [hto]; omega
  · rw [show 3=1+2 by decide,Function.iterate_add_apply,hto,Function.iterate_one,s3]; omega
  · rw [show 4=2+2 by decide,Function.iterate_add_apply,hto]; change x ≤ collatzStep (collatzStep m)
    rw [s3,s4]; omega
  · rw [hend]; omega

private theorem pairs_above {x z L : ℕ} (h : History 3 x (copies [1,2] L) z) :
    ∀ j ≤ 5*L, x ≤ (collatzStep^[j]) x := by
  induction L generalizing x with
  | zero =>
    intro j hj
    have h0 : j=0 := by omega
    subst j
    rfl
  | succ L ih =>
    obtain ⟨m,head,tail⟩ := history_append_iff.mp h
    obtain ⟨bigger,small⟩ := rising_pair head
    intro j hj
    by_cases early : j ≤ 5
    · exact small j early
    · have htime : j=j-5+5 := by omega
      have first : (collatzStep^[5]) x = m := head.ordinary
      rw [htime,Function.iterate_add_apply,first]
      exact bigger.le.trans (ih tail (j-5) (by omega))

private theorem half_lt {x y : ℕ} (h : 2*(x+1) ≤ 2*y+1) : x < y := by omega

private theorem nine_then_two {x z y : ℕ} (h : History 3 x (List.replicate 9 1) z)
    (next : History 3 z [2] y) : x < y ∧ (x+1)%2048=1024 := by
  obtain ⟨u,hu,hx,hz⟩ := h.ones_parameters
  change x+1=1024*u at hx
  change z+1=39366*u at hz
  have he : 3*z+1=4*y := by cases next with | cons _ _ hc tail => cases tail; exact hc
  have eq : 2*y+1=59049*u := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc 2*(2*y+1) = 4*y+2 := by ring
         _ = 3*(z+1) := by rw [← he]; ring
         _ = 2*(59049*u) := by rw [hz]; ring
  have odd_eq (t : ℕ) : (2*t+1)%2=1 := by omega
  have parity : (59049*u)%2=1 := (congrArg (· % 2) eq).symm.trans (odd_eq y)
  have huodd : u%2=1 := by
    rw [Nat.mul_mod] at parity
    simpa only [Nat.reduceMod,Nat.one_mul,Nat.mod_mod] using parity
  have ht : u = 1+2*(u/2) := by simpa only [huodd] using (Nat.mod_add_div u 2).symm
  constructor
  · apply half_lt
    calc 2*(x+1) = 2048*u := by rw [hx]; ring
         _ ≤ 59049*u := Nat.mul_le_mul_right _ (by decide)
         _ = _ := eq.symm
  · have hval : x+1 = 1024+2048*(u/2) := calc
      x+1 = 1024*u := hx
      _ = 1024*(1+2*(u/2)) := congrArg (1024*·) ht
      _ = _ := by ring
    rw [hval,Nat.add_mul_mod_self_left]

/-- The exact initial valuations ten and seven can occur inside the surviving
address with nine one-cuts and then a two-cut. Even on convergent inputs,
the doubling reader can still wait arbitrarily long *after* that exit. -/
theorem fixed_exit_still_waits (T B : ℕ) :
    ∃ q ≥ B, (5+108*q)%4478976=236201 ∧ (5+81*q)%2048=1024 ∧ q%6561=2187 ∧
      ReachesOne (5+108*q) ∧ ∃ z y,
      History 3 (4+81*q) (List.replicate 9 1) z ∧ History 3 z [2] y ∧
      (collatzStep^[24]) (5+108*q)=y ∧
      ∀ i ≤ T, ∀ e : ℕ, 4+81*q < 2^e*((collatzStep^[i]) y) := by
  let L := T+1
  let final := copies [1,2] L
  let w := List.replicate 9 1 ++ ([2] ++ final)
  have positive (i : ℕ) : ∀ k ∈ copies [1,2] i, 0 < k := by
    induction i with
    | zero => simp [copies]
    | succ i ih => simpa [copies] using ih
  have hw : ∀ k ∈ w, 0<k := by simpa [w, final] using positive L
  obtain ⟨q,hq,hmod,hm,last,h⟩ := word_at_index (target:=1) (by decide) w hw 8 2187 B (by decide)
  change q%6561=2187 at hmod
  obtain ⟨z,hones,rest⟩ := history_append_iff.mp h
  obtain ⟨y,htwo,tail⟩ := history_append_iff.mp rest
  obtain ⟨hl,hs⟩ := nine_then_two hones htwo
  have hres : (5+81*q)%2048=1024 := by rw [show 5+81*q=(4+81*q)+1 by ring]; exact hs
  have ha : 512 ∣ 5+81*q := Nat.dvd_iff_mod_eq_zero.mpr (by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 512∣2048),hres])
  have hb : 81 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr (by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 81∣6561),hmod])
  have good : ReachesOne (5+108*q) := (reachesOne_iterate_iff _ 3).mp
    (by rw [three_after_seven]; exact hm.reachesOne_iff.mpr ⟨0,rfl⟩)
  have hz : (collatzStep^[18]) (4+81*q)=z := hones.ordinary
  have hy : (collatzStep^[3]) z=y := htwo.ordinary
  have reach : (collatzStep^[24]) (5+108*q)=y := by
    rw [show 24=21+3 by decide,Function.iterate_add_apply,three_after_seven,
      show 21=3+18 by decide,Function.iterate_add_apply,hz,hy]
  refine ⟨q,hq,address_of_powers ha hb,hres,hmod,good,z,y,hones,htwo,reach,?_⟩
  intro i hi e
  have high := pairs_above tail i (by dsimp [L]; omega)
  exact hl.trans_le (high.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos e)))

/-- An explicit current address defeats every fixed-radius meeting table for
the original five-modulo-twelve checkpoints. The same starts have positive
certificates of convergence and of later comparison to a smaller checkpoint. -/
theorem no_uniform_table_finish (T B : ℕ) :
    ∃ n > B, Refined.Candidate n ∧ n%4478976=236201 ∧ ReachesOne n ∧
      (∀ i ≤ T, (collatzStep^[i]) n ≠ 1) ∧
      (∀ p < n, p%12=5 → ∀ i ≤ T, ∀ j ≤ T, (collatzStep^[i]) n ≠ (collatzStep^[j]) p) ∧
      ∃ p < n, p%12=5 ∧ Meet n p := by
  obtain ⟨q,hq,ha,hm,hno,early,R,r,_,_,hr,hmeet⟩ := late_handoff (target:=1) (by decide) T B
  refine ⟨5+108*q,by omega,Refined.candidate_at_236201 ha,ha,hm.reachesOne_iff.mpr ⟨0,rfl⟩,hno,early,
    5+108*r,by omega,by omega,sufficientHalvings R+1+2*R+3,3,?_⟩
  exact hmeet.trans ((Progression.seventeen_after_ten r).trans (three_after_seven r).symm)

end CollatzMarks.Handoff
