import CollatzMarks.APath.Controls

/-! The last occupied level is a certificate. The finite tree
starts after any skipped A prefix, so its counters are local. -/
namespace CollatzMarks.APath
open Wide Receiver Origin SixReturns

def emptyAfter (q d : ℕ) := back (d+1) q = []

instance (q d : ℕ) : Decidable (emptyAfter q d) := by unfold emptyAfter;infer_instance

private theorem no_later {q d : ℕ} (endTree : emptyAfter q d) (j : ℕ) (high : d<j) :
    back j q=[] := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le high
  induction i with
  | zero => exact endTree
  | succ i ih =>
    have tail : back (d.succ+i) q=[] := ih (by omega)
    rw [Nat.add_succ,back,tail]
    rfl

theorem least_seen {q d : ℕ} (stop : emptyAfter q d) (o j : ℕ) :
    read q o d≤read q o j := by
  obtain ⟨k,_,x,b,h,p,eq⟩ := (options ..).mp (available q o j)
  have low : k≤d := by
    by_contra! high
    have mem := (back_iff ..).mpr p
    rw [no_later stop k high] at mem
    contradiction
  exact cheapest_offer ((options ..).mpr ⟨k,low,x,b,h,p,eq⟩)

def exhausted (n q d : ℕ) :=
  if n%8=7 ∧ 0<length n then
    length n≤d ∧ emptyAfter (endExit n (length n)) (d-length n)
  else emptyAfter q d

instance (n q d : ℕ) : Decidable (exhausted n q d) := by
  unfold exhausted;split <;> infer_instance

theorem final_price {q n r d : ℕ} (src : Source q n r)
    (stop : exhausted n q d) (later : ℕ) : read q 0 d≤read q 0 later := by
  unfold exhausted at stop
  split at stop
  · rename_i h
    have move := (skip src h.1 h.2 le_rfl).2
    by_cases small : later≤length n
    · rw [through src h.1 small]
      exact (Receiver.stable src (Path.stop q) (k:=0) rfl (Nat.zero_le _)).1
    have a := move (d-length n)
    have b := move (later-length n)
    rw [Nat.add_sub_of_le stop.1] at a
    rw [Nat.add_sub_of_le (by omega : length n≤later)] at b
    rw [a,b]
    exact min_le_min le_rfl (least_seen stop.2 _ _)
  · exact least_seen stop _ _

/-- None means no improvement in the inspected levels. False
additionally supplies a reason no larger budget can help here. -/
def verdict (n q d : ℕ) : Option Bool :=
  match verify n q d with
  | some b => some b
  | none => if exhausted n q d then some false else none

theorem sound_for_source {q n r budget : ℕ} (src : Source q n r) (ok : Clean n) :
    match verdict n q budget with
    | some true => read q 0 budget<n ∧ ∃ i, (collatzStep^[i]) (read q 0 budget)=n
    | some false => ∀ j, read q 0 j=n
    | none => read q 0 budget=n := by
  unfold verdict
  cases h : verify n q budget with
  | some b =>
    rw [verify,APath.exact src] at h
    cases b
    · apply ends src
      split_ifs at h <;> first | assumption | contradiction
    · have lo : read q 0 budget<n := by split_ifs at h <;> first | assumption | contradiction
      exact ⟨lo,direct src ok lo⟩
  | none =>
    have base := open_now src h
    dsimp only
    by_cases endTree : exhausted n q budget
    · rw [if_pos endTree]
      dsimp only
      intro j
      have lo := final_price src endTree j
      rw [base] at lo
      exact le_antisymm (Receiver.stable src (Path.stop q) (k:=0) rfl (Nat.zero_le _)).1 lo
    · rw [if_neg endTree];exact base

theorem correct {q d budget : ℕ} (ok : Cluster.retained d q) :
    let n := Exit.start q
    match verdict n q budget with
    | some true => read q 0 budget<n ∧ ∃ i, (collatzStep^[i]) (read q 0 budget)=n
    | some false => ∀ j, read q 0 j=n
    | none => read q 0 budget=n := by
  have prior := (Cluster.both ok).2.1.1
  have src := (exact_source ..).mp (Exit.read_source prior.1)
  exact sound_for_source src (clean prior)

theorem pending {q d budget : ℕ} (ok : Cluster.retained d q)
    (empty : verify (Exit.start q) q budget=none) (later : Ever q) :
    verdict (Exit.start q) q budget=none := by
  have src := (exact_source ..).mp (Exit.read_source (Cluster.both ok).2.1.1.1)
  rw [verdict,empty]
  dsimp only
  apply if_neg
  intro stop
  obtain ⟨j,lt⟩ := later
  have ge := final_price src stop j
  rw [open_now src empty] at ge
  exact lt.not_ge ge

end CollatzMarks.APath
