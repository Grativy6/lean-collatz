import CollatzMarks.VisitRay.Scale

/-! Only the difference of odd counts needs a finite check. The
halving counts may be arbitrarily far apart. -/
namespace CollatzMarks.VisitRay
variable {a b c e g h r s t u v x y : ℕ}

def Gap (g x y : ℕ) :=
  (x<y → (g+1)*x ≤ g*y) ∧ (y<x → (g+1)*y ≤ g*x)

theorem Gap.flip (ok : Gap g x y) : Gap g y x := ⟨ok.2,ok.1⟩

theorem Gap.mul (ok : Gap g x y) (t : ℕ) : Gap g (x*t) (y*t) := by
  unfold Gap
  constructor
  · intro lt
    rw [←Nat.mul_assoc,←Nat.mul_assoc g]
    exact Nat.mul_le_mul_right _ (ok.1 (Nat.lt_of_mul_lt_mul_right lt))
  intro lt
  rw [←Nat.mul_assoc,←Nat.mul_assoc g]
  exact Nat.mul_le_mul_right _ (ok.2 (Nat.lt_of_mul_lt_mul_right lt))

def Near (g r : ℕ) : Prop :=
  let a := 3^r
  let b := 2^a.log2
  (g+1)*b ≤ g*a ∧ (g+1)*a ≤ g*(b*2)

instance (g r : ℕ) : Decidable (Near g r) := by unfold Near;infer_instance

def Spaced (g u : ℕ) := 1≤g ∧ ∀ r, 0<r → r≤u → Near g r

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem table : ∀ i ∈ List.range 305, Near 479 (i+1) := by decide +kernel

theorem through305 : Spaced 479 305 := by
  refine ⟨by decide,?_⟩
  rintro (_|r) lo hi
  · omega
  exact table r (List.mem_range.mpr (by omega))

private theorem double_gap (gpos : 1 ≤ g) (double : 2*x≤y) : Gap g x y := by
  constructor
  · intro _
    calc
      _ ≤ (g*2)*x := Nat.mul_le_mul_right _ (by omega)
      _ = g*(2*x) := Nat.mul_assoc ..
      _ ≤ _ := Nat.mul_le_mul_left _ double
  intro lt;omega

theorem separate (ok : Spaced g u) (le : r≤u) (s : ℕ) :
    Gap g (2^s) (3^r) := by
  by_cases base : r=0
  · subst r
    cases s with
    | zero => simp [Gap]
    | succ s =>
      apply Gap.flip
      apply double_gap ok.1
      rw [pow_succ,pow_zero];have := Nat.two_pow_pos s;omega
  obtain ⟨lo,hi⟩ := ok.2 r (by omega) le
  let k := (3^r).log2
  change (g+1)*2^k ≤ g*3^r at lo
  change (g+1)*3^r ≤ g*(2^k*2) at hi
  by_cases low : s ≤ k
  · have h := Nat.pow_le_pow_right (by decide : 0<2) low
    have bound : 2^k ≤ 3^r := Nat.log2_self_le (by positivity)
    exact ⟨fun _ => (Nat.mul_le_mul_left _ h).trans lo,fun _ => by omega⟩
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤s by omega)
  have strict : 3^r < 2^(k+1) := Nat.lt_log2_self
  rw [pow_succ] at h strict
  exact ⟨fun _ => by omega,fun _ => hi.trans (Nat.mul_le_mul_left _ h)⟩

private theorem power_step (ok : Spaced g u) (le : r≤u) (b e : ℕ) :
    Gap g (2^b) (2^e*3^r) := by
  rcases le_or_gt e b with small|big
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le small
    simpa only [pow_add,mul_comm (2^s),mul_comm (3^r)] using (separate ok le s).mul (2^e)
  apply double_gap ok.1
  have low := Nat.pow_le_pow_right (by decide : 0<2) (show b+1≤e by omega)
  rw [pow_succ'] at low
  exact low.trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem compare_powers (ok : Spaced g u) (ha : a≤u) (hh : h ≤ a+u) (b e : ℕ) :
    Gap g (2^b*3^a) (2^e*3^h) := by
  rcases le_total a h with low|high
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le low
    rw [pow_add,Nat.mul_comm (3^a),←Nat.mul_assoc]
    exact (power_step ok (show r≤u by omega) b e).mul _
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le high
  rw [pow_add,Nat.mul_comm (3^h),←Nat.mul_assoc]
  exact ((power_step ok (show r≤u by omega) e b).mul _).flip

end CollatzMarks.VisitRay
