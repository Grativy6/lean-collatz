import CollatzMarks.LongReturn.Line
import CollatzMarks.FirstMeeting

/-! Unconditionally separate two convergent examples at every
finite resolution. The first has no smaller partner by step 32,
the second a fresh smaller checkpoint on a chosen rise. -/
namespace CollatzMarks.LongReturn
open Mirror Reverse

private def avoid (n : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | j+1,x =>
    if x=347732 then false else if x≤1 ∨ x<n then true
    else avoid n j (if x%2=0 then x/2 else 3*x+1)

private theorem sound {p t x : ℕ}
    (ih : ∀ y<p, ∀ j, (collatzStep^[j]) y≠347732)
    (h : avoid p t x=true) : ∀ j, (collatzStep^[j]) x≠347732 := by
  induction t generalizing x with
  | zero => simp [avoid] at h
  | succ t step =>
    rw [avoid] at h
    split at h
    · contradiction
    rename_i ne
    split at h
    · rename_i small
      rcases small with lo|lo
      · interval_cases x
        · intro j
          have eq : (collatzStep^[j]) 0=0 := by
            induction j with
            | zero => rfl
            | succ j hh => rw [Function.iterate_succ_apply',hh];rfl
          omega
        exact loop_avoids (by decide)
      exact ih x lo
    rintro (_|j)
    · exact ne
    rw [Function.iterate_succ_apply]
    exact step (by simpa only [collatzStep,Nat.even_iff] using h) j

private def piece (i : ℕ) :=
  (List.range 635).all fun j => avoid (635*i+j) 133 (635*i+j)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
private theorem pieces (i : Fin 5) : piece i.val=true := by
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem smaller (p : ℕ) (h : p<3175) : ∀ j, (collatzStep^[j]) p≠347732 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have ok := pieces ⟨p/635,by omega⟩
    have yes := List.all_eq_true.mp ok (p%635) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    change avoid (635*(p/635)+p%635) 133 (635*(p/635)+p%635)=true at yes
    rw [Nat.div_add_mod] at yes
    exact sound (fun y lt => ih y lt (by omega)) yes

theorem no_meeting {t p : ℕ} (cap : t≤32) (lt : p<3175) (j : ℕ) :
    (collatzStep^[t]) 3175 ≠ (collatzStep^[j]) p := by
  intro eq
  apply smaller p lt (32-t+j)
  rw [Function.iterate_add_apply,←eq,←Function.iterate_add_apply,Nat.sub_add_cancel cap]
  decide +kernel

theorem base_done : ReachesOne 3175 := ⟨198,by decide +kernel⟩

/-- The original and the lifted start agree at all the requested
low digits. Both reach one, and only the latter admits a smaller
checkpoint meeting at the prescribed time. -/
theorem twins (r b d B : ℕ) (pos : 0<r) (le : r≤7) :
    ∃ v p j, max B 3175<start v ∧ start v ≡ 3175 [MOD 2^b*3^d] ∧
      ReachesOne (start v) ∧ Return v r (r+d) p j ∧
      (∀ p'<3175, ∀ j', (collatzStep^[17+2*r]) 3175≠(collatzStep^[j']) p') := by
  have div := (pow_dvd_pow 2 le).trans (by decide +kernel : 2^7∣raised 0+1)
  obtain ⟨l,e⟩ := within pos div b d (max B 3175)
  obtain ⟨i,_,join,_⟩ := l.carries (by decide : 0<1) 0
  obtain ⟨gt,m,_⟩ := e i
  refine ⟨l.parameter i,l.partner i,l.time,gt,?_,join.reachesOne_iff.mpr ⟨0,rfl⟩,l.ticket i,?_⟩
  · exact (same_start m).of_dvd (Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow 3 (by omega)))
  exact fun _ lt j => no_meeting (by omega) lt j

end CollatzMarks.LongReturn
