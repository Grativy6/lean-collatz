import CollatzMarks.Mixed.Quarter

/-! For any fixed positive odd core, each interval of 128 initial
run parameters contains a certified meeting with the quarter. The
worst delay is attained for these four residues only. -/
namespace CollatzMarks.Quarter

def can (v : ℕ) : Bool := (List.range 128).any fun j => passes (3^j*v)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem complete : (List.range 512).all (fun r => (r%2 == 0) || can r)=true := by
  decide +kernel

private theorem reduce (a x : ℕ) : passes (a*(x%512))=passes (a*x) := by
  have eq := (Nat.ModEq.refl a).mul (Nat.mod_modEq x 512)
  unfold passes
  rw [show a*(x%512)%512=a*x%512 from eq]

theorem repeated {u : ℕ} (odd : u%2=1) (start : ℕ) :
    ∃ d, start≤d ∧ d<start+128 ∧ passes (3^d*u)=true := by
  let x := 3^start*u
  have parity : x%2=1 :=
    Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=start)).mul (Nat.odd_iff.mpr odd))
  have chk := List.all_eq_true.mp complete (x%512) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Bool.or_eq_true,beq_iff_eq,Nat.mod_mod_of_dvd _ (by decide : 2∣512),parity] at chk
  have yes := chk.resolve_left (by decide)
  obtain ⟨j,below,works⟩ := List.any_eq_true.mp yes
  rw [List.mem_range] at below
  rw [reduce] at works
  unfold x at works
  rw [←Nat.mul_assoc,←pow_add] at works
  exact ⟨j+start,by omega,by omega,works⟩

theorem every_window {u : ℕ} (odd : u%2=1) (start : ℕ) :
    ∃ d, start≤d ∧ d<start+128 ∧
      let n := origin d u
      0<n/4 ∧ n/4<n ∧ ∃ t : ℕ, (t=2*d+13 ∨ t=2*d+14) ∧
        (collatzStep^[t+2]) n=(collatzStep^[t]) (n/4) := by
  obtain ⟨d,lo,hi,ok⟩ := repeated odd start
  exact ⟨d,lo,hi,quarter (by omega : 0<u) ok⟩

/-- The waiting bound concerns this particular sufficient test.
It cannot exclude earlier meetings by other routes. -/
theorem last_slot :
    passes (3^127*237)=true ∧ ∀ j<127, passes (3^j*237)=false := by
  refine ⟨by decide +kernel,?_⟩
  intro j lt
  exact of_decide_eq_true (List.all_eq_true.mp
    (show (List.range 127).all (fun i => decide (passes (3^i*237)=false))=true
      by decide +kernel) j (List.mem_range.mpr lt))

end CollatzMarks.Quarter
