import CollatzMarks.Mixed.Leg

/-! One word, chosen before the parameter. For a nonzero stride A
we need at most 2 log₂ A + 2 log₂ (2A) + 1 letters (integer floors).
The bound applies even if the original word had no length limit. -/
namespace CollatzMarks.Uniform
open Mixed
variable {x y k : Ray} {w : List Char}

/-- A canonical certificate is one forward-backward leg, or two
such legs separated by one guarded switch. -/
inductive Form (k x : Ray) : List Char → Prop
  | direct {z u} : Leg k x z u → Small k z → Form k x u
  | pivot {p z u v} : Leg k x p u → Guard k p → Leg k (sw p) z v → Small k z →
      Form k x (u++'T'::v)

theorem Once.write (h : Once k x) : ∃ w, Form k x w := by
  rcases h with ⟨z,small,hit⟩|⟨p,g,hit,z,small,endpt⟩
  · obtain ⟨w,leg⟩ := hit.write k
    exact ⟨w,.direct leg small⟩
  obtain ⟨u,a⟩ := hit.write k
  obtain ⟨v,b⟩ := endpt.write k
  exact ⟨_,.pivot a g b small⟩

theorem Leg.finish (h : Leg k x y w) (endpt : Small k y) : follows k x w=true := by
  have eq := h.1.use []
  rw [List.append_nil] at eq
  rw [eq,follows,decide_eq_true_eq]
  exact endpt

theorem Form.passes (h : Form k x w) : follows k x w=true := by
  cases h with
  | direct a endpt => exact a.finish endpt
  | @pivot p z u v a g b endpt =>
    have go : move k p 'T'=some (sw p) := by
      unfold Guard at g
      simp [move,sw,g.1,g.2.1,g.2.2]
    rw [a.1.use,follows,go]
    exact b.finish endpt

theorem Form.count (h : Form k x w) : w.count 'T' ≤ 1 := by
  cases h with
  | direct a _ => simp [a.plain]
  | pivot a _ b _ => simp [a.plain,b.plain]

/-- No refinement of the progression is required. -/
theorem one_word (ok : follows k x w=true) :
    ∃ v, v.count 'T' ≤ 1 ∧ follows k x v=true := by
  obtain ⟨v,h⟩ := (extract ok).write
  exact ⟨v,h.count,h.passes⟩

def cap (a : ℕ) := 2*(a.log2+(2*a).log2)+1

private theorem length_bound {a b : ℕ} (h : Leg k x y w) (pos : 0<x.a) (ha : 0<a)
    (left : ∀ i : ℕ, 2^i∣x.a → 2^i≤a) (right : y.a≤b) :
    w.length≤a.log2+b.log2 := by
  obtain ⟨_,hit,i,r,rfl,_,l,d⟩ := h
  have py := hit.positive.mp pos
  have hb := py.trans_le right
  have first := (Nat.le_log2 ha.ne').mpr (left i l)
  have last := (Nat.le_log2 hb.ne').mpr ((Nat.le_of_dvd py d).trans right)
  rw [List.length_append,List.length_replicate]
  exact Nat.add_le_add first last

theorem Form.bounded (h : Form k k w) (pos : 0<k.a) : w.length ≤ cap k.a := by
  unfold cap
  cases h with
  | direct a s =>
    have := length_bound a pos pos (fun _ d => Nat.le_of_dvd pos d) s.2.2
    omega
  | @pivot p z u v a guard b small =>
    have first := length_bound a pos pos (fun _ d => Nat.le_of_dvd pos d) guard.2.2
    have pp := a.2.1.positive.mp pos
    have sp : 0<(sw p).a := by simp [sw,pp]
    have last := length_bound (a:=2*k.a) b sp (by omega)
      (fun _ d => (Nat.le_of_dvd pp (strip d)).trans guard.2.2) small.2.2
    rw [List.length_append,List.length_cons];omega

/-- The unrestricted search for any accepted word has a finite
complete horizon, including arbitrary reversals and switches. -/
theorem bounded_iff (pos : 0<k.a) :
    (∃ w, follows k k w=true) ↔
    ∃ v : List Char, v.length ≤ cap k.a ∧ v.count 'T' ≤ 1 ∧ follows k k v=true := by
  constructor
  · rintro ⟨u,ok⟩
    obtain ⟨v,h⟩ := (extract ok).write
    exact ⟨v,h.bounded pos,h.count,h.passes⟩
  rintro ⟨v,_,_,pass⟩
  exact ⟨v,pass⟩

end CollatzMarks.Uniform
