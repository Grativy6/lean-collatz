import CollatzMarks.AfterTurn.Prefix

/-! A small check of the unbounded band condition. Two guards justify
the finite limits. Every examined trajectory must enter {0,1,2}, and
the first omitted band must already lie above every inspected state. -/
namespace CollatzMarks.AfterTurn
open private profile_end from CollatzMarks.Window

def audit (a b A B D E : ℕ) : Prop :=
  ∀ x ∈ List.range (a+1), (shortcutProfile D x).2≤2 ∧
    ∀ d ∈ List.range D, 0<d →
      (shortcutProfile d x).2<3^E*b ∧
      ∀ e ∈ List.range E,
        3^e*b≤(shortcutProfile d x).2 →
        (shortcutProfile d x).2+1≤3^e*(b+1) →
        x=a ∧ A*3^(shortcutProfile d x).1≤2^d*3^e*B

instance (a b A B D E : ℕ) : Decidable (audit a b A B D E) := by
  unfold audit;infer_instance

private theorem stopped {x : ℕ} (le : x≤2) (d : ℕ) : (shortcut^[d]) x≤2 := by
  induction d with
  | zero => exact le
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    generalize (shortcut^[d]) x=z at ih ⊢
    interval_cases z <;> decide

theorem audit.sound {a b A B D E : ℕ} (pass : audit a b A B D E) (large : 2<b) :
    Safe a b A B := by
  intro x small d positive e low high
  obtain ⟨last,inside⟩ := pass x (List.mem_range.mpr (by omega))
  have lt : d<D := by
    by_contra! beyond
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' beyond
    rw [profile_end] at last
    rw [profile_end,Function.iterate_add_apply] at low
    have bound := Nat.le_mul_of_pos_left b (by positivity : 0<3^e)
    have := stopped last k
    omega
  obtain ⟨cap,ok⟩ := inside d (List.mem_range.mpr lt) positive
  have l : e<E := by
    by_contra! fail
    exact cap.not_ge ((Nat.mul_le_mul_right b
      (Nat.pow_le_pow_right (by decide : 0<3) fail)).trans low)
  exact ok e (List.mem_range.mpr l) low high

theorem six : Safe 7 6 32 27 := by
  refine audit.sound (D:=12) (E:=2) ?_ (by decide)
  decide +kernel

theorem seven : Fence 7 20 32 81 := by
  refine ⟨by decide,by decide,by decide,audit.sound (D:=12) (E:=1) ?_ (by decide)⟩
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem twenty_seven : Fence 27 47 16 27 := by
  refine ⟨by decide,by decide,by decide,audit.sound (D:=70) (E:=5) ?_ (by decide)⟩
  decide +kernel

/-- The second band visit at the larger base is genuine. A decision
based only on band membership would reject this usable base. -/
theorem extra : shortcutProfile 31 27=(22,425) ∧
    3^2*47≤425 ∧ 425+1≤3^2*(47+1) ∧ 16*3^22<2^31*3^2*27 := by
  decide +kernel

end CollatzMarks.AfterTurn
