import CollatzMarks.Mirror.Gate

/-! A finite list of all seeds for each clock. The two short lists below
give exact fixed-input tests for the 17th and 18th rises. -/
namespace CollatzMarks.Mirror

instance (r h a : ℕ) : Decidable (Seed r h a) := by unfold Seed;infer_instance
instance (b : Bool) (s h u a : ℕ) : Decidable (Aligns b s h u a) := by unfold Aligns;infer_instance

/-- Scan the positive interval. The validity of the upper bound is
checked separately by a sixth-power comparison. -/
def roots (R h : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if Seed R h (n+1) then (n+1)::roots R h n else roots R h n

private theorem finite_roots (R h n a : ℕ) :
    a∈roots R h n ↔ Seed R h a ∧ a≤n := by
  induction n with
  | zero =>
    simp only [roots,List.not_mem_nil, false_iff]
    exact fun ⟨root,le⟩ => (by have := root.1;omega)
  | succ n ih =>
    rw [roots];split
    · rename_i good
      rw [List.mem_cons,ih]
      constructor
      · rintro (rfl|⟨hit,le⟩)
        · exact ⟨good,le_rfl⟩
        exact ⟨hit,by omega⟩
      rintro ⟨hit,le⟩
      by_cases eq : a=n+1
      · exact .inl eq
      exact .inr ⟨hit,by omega⟩
    rename_i no
    rw [ih]
    refine ⟨fun ⟨hit,le⟩ => ⟨hit,by omega⟩,?_⟩
    rintro ⟨hit,le⟩
    have ne : a≠n+1 := by rintro rfl;exact no hit
    exact ⟨hit,by omega⟩

theorem all_roots {R h n : ℕ} (cap : (2*R+1)*(2^h*4)^6<(3^R*(n+1))^6) (a : ℕ) :
    Seed R h a ↔ a∈roots R h n := by
  rw [finite_roots]
  refine ⟨fun root => ⟨root,?_⟩,And.left⟩
  have bound := distortion root.2.2.1
  rw [root.2.2.2,Nat.add_sub_cancel_left] at bound
  by_contra! large
  exact cap.not_ge ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ large) 6).trans bound)

theorem Price.reader {b : Bool} {r d s h n w u : ℕ}
    (P : Price b r d s h) (start : w+1=2^r*3^d*u) (clear : Clear b r d s h u)
    (cap : (2*(r+d)+1)*(2^h*4)^6<(3^(r+d)*(n+1))^6) :
    AtMost b r w (r+d+s) ↔
      (roots (r+d) h n).any (fun a => decide (Aligns b s h u a))=true := by
  simp only [P.lookup start clear,Matches,all_roots cap,List.any_eq_true,decide_eq_true_eq]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem table17 : roots 17 33 481=[273] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem table18 : roots 18 36 1295=[759,729,727] := by decide +kernel

theorem seed17 (a : ℕ) : Seed 17 33 a ↔ a=273 := by
  rw [all_roots (n:=481) (by decide +kernel),table17];simp

theorem seed18 (a : ℕ) : Seed 18 36 a ↔ a=727 ∨ a=729 ∨ a=759 := by
  rw [all_roots (n:=1295) (by decide +kernel),table18]
  simp only [List.mem_cons,List.not_mem_nil,or_false];tauto

end CollatzMarks.Mirror
