import CollatzMarks.Mixed.JumpLimit

/-! Replacing q by m*q+r in a certified progression keeps its
ordinary meetings. If J adds a new case, an even m guarantees direct
meetings on the finer progressions, without either switch. -/
namespace CollatzMarks.Uniform
open Mixed
open private shape fixed_bit from CollatzMarks.Mixed.Combined

/-- Read the original parameter only within one congruence class. -/
def sub (m r : ℕ) (x : Ray) : Ray := ⟨x.a*m,x.a*r+x.b⟩

variable {x y k : Ray} {m r : ℕ}

theorem sub_at (x : Ray) (m r q : ℕ) : (sub m r x).atQ q=x.atQ (m*q+r) := by
  unfold sub Ray.atQ
  simp only
  ring

theorem sub_even (m r : ℕ) (x : Ray) : sub m r (even x)=even (sub m r x) := by
  apply ext <;> simp [sub,even] <;> ring

theorem sub_odd (m r : ℕ) (x : Ray) : sub m r (odd x)=odd (sub m r x) := by
  apply ext <;> simp [sub,odd] <;> ring

theorem sub_sw (m r : ℕ) (x : Ray) : sub m r (sw x)=sw (sub m r x) := by
  apply ext <;> simp [sub,sw] <;> ring

theorem sub_late (m r : ℕ) (x : Ray) : sub m r (late x)=late (sub m r x) := by
  apply ext <;> simp [sub,late] <;> ring

theorem Edge.subset (m r : ℕ) (h : Edge x y) : Edge (sub m r x) (sub m r y) := by
  cases h
  · rw [sub_even];exact .halve _
  · rw [sub_odd,sub_sw];exact .turn _

theorem progress (m r : ℕ) (a : Up x y) : Up (sub m r x) (sub m r y) := by
  induction a with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (e.subset m r)

theorem Link.subset (m r : ℕ) (h : Link x y) : Link (sub m r x) (sub m r y) := by
  obtain ⟨z,a,b⟩ := h
  exact ⟨sub m r z,progress m r a,progress m r b⟩

theorem Small.subset (m r : ℕ) (h : Small k y) : Small (sub m r k) (sub m r y) :=
  ⟨by simp only [sub];have := h.1;omega,
   Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right r h.2.2) h.2.1,Nat.mul_le_mul_right m h.2.2⟩

theorem Guard.subset (m r : ℕ) (h : Guard k y) : Guard (sub m r k) (sub m r y) := by
  have a := Nat.mul_le_mul_right m h.2.2
  have b := Nat.mul_le_mul_right r h.2.2
  rw [Nat.mul_assoc] at a b
  simp only [Guard,sub] at *
  omega

theorem Done.subset (m r : ℕ) (h : Done k x) : Done (sub m r k) (sub m r x) := by
  obtain ⟨y,a,b⟩ := h
  exact ⟨_,a.subset m r,b.subset m r⟩

theorem Once.subset (m r : ℕ) (h : Once k x) : Once (sub m r k) (sub m r x) := by
  rcases h with old | ⟨p,g,a,b⟩
  · exact .inl (old.subset m r)
  exact .inr ⟨_,g.subset m r,a.subset m r,by rw [←sub_sw];exact b.subset m r⟩

theorem ready_sub (m r : ℕ) (h : Jump.ready k x) : Jump.ready (sub m r k) (sub m r x) := by
  obtain ⟨p,rfl,small⟩ := shape h
  rw [sub_late]
  have ok := small.subset m r
  simp only [Jump.ready,late,Small] at *
  omega

/-- When the new language is needed on the whole line, supplying the
parameter parity suffices to remove *every* switch. -/
theorem direct_sub (r : ℕ) (even : m%2=0) (pos : 0<k.a) (extra : Extra k (terminal k)) :
    Done (sub m r k) (sub m r k) := by
  obtain ⟨ok,p,small,back⟩ := extra
  have hit := Link.of_up (progress m r (closed pos).1)
  apply Done.pull hit
  have evenA : (sub m r (terminal k)).a%2=0 := by simp [sub,Nat.mul_mod,even]
  rcases fixed_bit (ready_sub m r ok) evenA with done|next
  · exact done
  apply Done.pull next
  rw [←sub_late]
  exact Done.subset m r ⟨p,small,(Link.of_up back).symm⟩

theorem one_bit (r : ℕ) (par : m%2=0) (pos : 0<k.a) {w : List Char}
    (h : Jump.accepts k k w=true) :
    ∃ v, follows (sub m r k) (sub m r k) v=true := by
  have a : Once (sub m r k) (sub m r k) := by
    rcases (extended_iff pos).mp ⟨w,h⟩ with ⟨v,ok⟩|extra
    · exact (extract ok).subset m r
    exact .inl (direct_sub r par pos extra)
  obtain ⟨_,ok⟩ := a.write
  exact ⟨_,ok.passes⟩

end CollatzMarks.Uniform
