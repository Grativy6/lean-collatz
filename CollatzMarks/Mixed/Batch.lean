import CollatzMarks.Mixed.Rows

/-! Split a large certified table into bounded checks. No intermediate
trust step is needed. Concatenation of all the proofs gives the single
unsplit condition used by the reduction. -/
namespace CollatzMarks.Mixed.Batch
variable {X Y : Type} {n width i : ℕ} {xs : List X} {ys : List Y}

def slice (width i : ℕ) (xs : List X) := (xs.drop (i*width)).take width

private theorem cut (P : List X → List Y → Prop)
    (empty : P [] []) (append : ∀ a b c d, P a b → P c d → P (a++c) (b++d))
    (left : xs.length≤n*width) (right : ys.length≤n*width)
    (pieces : ∀ j : Fin n, P (slice width j.val xs) (slice width j.val ys)) :
    P xs ys := by
  induction n generalizing xs ys with
  | zero =>
    simp only [Nat.zero_mul, nonpos_iff_eq_zero, List.length_eq_zero_iff] at left right
    subst xs;subst ys;exact empty
  | succ n ih =>
    have first := pieces ⟨0,Nat.succ_pos _⟩
    simp only [slice,Nat.zero_mul,List.drop_zero] at first
    have next (j : Fin n) : P (slice width j.val (xs.drop width))
        (slice width j.val (ys.drop width)) := by
      have t := pieces ⟨j.val+1, Nat.succ_lt_succ j.isLt⟩
      simpa only [slice, List.drop_drop, Nat.succ_mul, Nat.add_comm width] using t
    rw [Nat.succ_mul] at left right
    have rest := ih (xs:=xs.drop width) (ys:=ys.drop width)
      (by rw [List.length_drop];omega) (by rw [List.length_drop];omega) next
    simpa only [List.take_append_drop] using append _ _ _ _ first rest

variable {rs : List ℕ} {ws : List Block} {b d inv : ℕ}

private theorem combine (xs : List ℕ) (ys : List Block) (u : List ℕ) (v : List Block)
    (a : aligned b d inv xs ys=true) (g : aligned b d inv u v=true) :
    aligned b d inv (xs++u) (ys++v)=true := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | exact g | simp [aligned] at a
  | cons x xs ih =>
    cases ys with
    | nil => simp [aligned] at a
    | cons y ys =>
      rw [aligned,Bool.and_eq_true] at a
      simp only [List.cons_append,aligned,a.1,ih _ a.2,Bool.and_self]

theorem fit (left : rs.length≤n*width) (right : ws.length≤n*width)
    (pieces : ∀ j : Fin n, aligned b d inv (slice width j.val rs) (slice width j.val ws)=true) :
    aligned b d inv rs ws=true :=
  cut (fun a b' => aligned b d inv a b'=true) rfl combine left right pieces

/-- Check a pointwise condition in consecutive batches. -/
theorem every {P : X → Prop} (bound : xs.length≤n*width)
    (pieces : ∀ j : Fin n, ∀ x ∈ slice width j.val xs, P x) :
    ∀ x ∈ xs, P x := by
  refine cut (fun us (_ : List Unit) => ∀ x ∈ us, P x) (ys:=[])
    (by simp) ?_ bound (Nat.zero_le _) pieces
  intro a _ c _ first last w hw
  exact (List.mem_append.mp hw).elim (first w) (last w)

end CollatzMarks.Mixed.Batch
