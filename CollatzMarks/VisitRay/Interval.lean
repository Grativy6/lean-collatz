import CollatzMarks.VisitRay.Family

/-! Any two misses on one target progression bracket only misses.
This uses no bound on the time allowed to the visitor. -/
namespace CollatzMarks.VisitRay
variable {n d i k l r p j : ℕ}

theorem previous (ok : guest n d i p j k < target n d i k)
    (fast : stride n d i ≤ velocity n d i p j) (lo : l ≤ k) :
    guest n d i p j l < target n d i l := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le lo
  unfold guest target at *
  rw [Nat.mul_add,Nat.mul_add (stride ..)] at ok
  have := Nat.mul_le_mul_right u fast
  omega

theorem following (ok : guest n d i p j k < target n d i k)
    (slow : velocity n d i p j ≤ stride n d i) (hi : k ≤ r) :
    guest n d i p j r < target n d i r := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold guest target at *
  rw [Nat.mul_add,Nat.mul_add (stride ..)]
  have := Nat.mul_le_mul_right u slow
  omega

theorem to_end (pos : 0<n) (lo : l ≤ k) (hi : k ≤ r) (hit : By (target n d i k) d i) :
    By (target n d i l) d i ∨ By (target n d i r) d i := by
  obtain ⟨p,j,link,low⟩ := (exact_test pos ..).mp hit
  rcases le_total (stride n d i) (velocity n d i p j) with fast|slow
  · exact .inl ((exact_test pos ..).mpr ⟨p,j,link,previous low fast lo⟩)
  exact .inr ((exact_test pos ..).mpr ⟨p,j,link,following low slow hi⟩)

theorem interval (pos : 0<n) (lo : l ≤ k) (hi : k ≤ r)
    (left : ¬By (target n d i l) d i) (right : ¬By (target n d i r) d i) :
    ¬By (target n d i k) d i := fun h => (to_end pos lo hi h).elim left right

end CollatzMarks.VisitRay
