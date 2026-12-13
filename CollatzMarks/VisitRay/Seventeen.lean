import CollatzMarks.VisitRay.Cover

/-! At 17 the same visitor and the same meeting value are compatible
with two distinct clocks. Only one of these routes stays smaller. -/
namespace CollatzMarks.VisitRay

theorem twice :
    (collatzStep^[12]) 17=1 ∧ Ready 17 3 12 5 5 ∧ Ready 17 3 12 5 20 ∧
    stride 17 3 12=165888 ∧ velocity 17 3 12 5 5=46656 ∧
    velocity 17 3 12 5 20=196608 := by
  unfold Ready
  decide +kernel

theorem disappears (k : ℕ) :
    let n := 17+165888*k
    Ready n 3 12 (5+196608*k) 20 ∧ (5+196608*k<n ↔ k=0) ∧
    Ready n 3 12 (5+46656*k) 5 ∧ 5+46656*k<n := by
  obtain ⟨_,short,long,m,v,w⟩ := twice
  have a := long.up k
  have b := short.up k
  rw [target,guest,m,w] at a
  rw [target,guest,m,v] at b
  exact ⟨a,by omega,b,by omega⟩

theorem stays (k : ℕ) : By (17+165888*k) 3 12 := by
  obtain ⟨_,_,ok,low⟩ := disappears k
  exact (at_base ..).mpr ⟨_,low,_,ok⟩

end CollatzMarks.VisitRay
