import CollatzMarks.Mirror.Transfer

/-! Two adjacent rises realize both possible checkpoint surcharges.
At the earlier rise, one extra factor of three changes both answers. -/
namespace CollatzMarks.Mirror

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem blocked : noMirror 17 32 240=true := by decide +kernel

theorem min_time17 {a t : ℕ} (hit : (minusStep^[t]) a=4) (ct : count a t=17) :
    50≤t :=
  (noMirror_complete (r:=17) (h:=32) (n:=240) (by decide +kernel)).mp blocked a t hit ct

theorem clock17 (marked : Bool) (s : ℕ) :
    Possible marked 17 s ↔ 0<s ∧ fee marked*2^s*(2^33*4)<3^s*2^17 := by
  exact first_clock (r:=17) (h:=33) (a:=273) (by decide) (by decide +kernel) (by decide +kernel)
    (fun _ _ => min_time17) marked s

set_option maxRecDepth 6000 in
theorem clock18 (marked : Bool) (s : ℕ) :
    Possible marked 18 s ↔ 0<s ∧ fee marked*2^s*(2^36*4)<3^s*2^18 :=
  first_clock (r:=18) (h:=36) (a:=727) (by decide) attains.1 attains.2
    (fun _ _ => min_time) marked s

theorem prices17 : LeastPrice false 17 48 ∧ LeastPrice true 17 50 := by
  constructor
  · apply least_of_adjacent (s:=30)
    · rw [clock17];decide +kernel
    · rw [clock17];decide +kernel
  · apply least_of_adjacent (s:=32)
    · rw [clock17];decide +kernel
    · rw [clock17];decide +kernel

theorem prices18 : LeastPrice false 18 53 ∧ LeastPrice true 18 54 := by
  constructor
  · apply least_of_adjacent (s:=34)
    · rw [clock18];decide +kernel
    · rw [clock18];decide +kernel
  · apply least_of_adjacent (s:=35)
    · rw [clock18];decide +kernel
    · rw [clock18];decide +kernel

/-- Same original time 33 in all four cases. -/
theorem one_trit_prices (k : ℕ) :
    (Retained false 17 0 k ↔ 48≤k) ∧ (Retained true 17 0 k ↔ 50≤k) ∧
    (Retained false 17 1 k ↔ 52≤k) ∧ (Retained true 17 1 k ↔ 53≤k) := by
  have one := first_trit (by decide : 0<17)
  have zero := one.mono (Nat.zero_le _)
  refine ⟨transfer_price (by decide) zero prices17.1 k,
    transfer_price (by decide) zero prices17.2 k,?_,?_⟩
  · rw [transfer_price (by decide) one prices18.1]
    omega
  · rw [transfer_price (by decide) one prices18.2]
    omega

end CollatzMarks.Mirror
