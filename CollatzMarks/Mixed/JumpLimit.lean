import CollatzMarks.Mixed.Combined

/-! Complete decision for U, E, O, T and J on a fixed positive
progression. Only the admission rule for the third target changes.
Whenever J adds a case, one J with no T suffices. -/
namespace CollatzMarks.Uniform
open Mixed
variable {k x y z : Ray} {w v : List Char}

/-- A walk without the new move can feed an arbitrary extended suffix. -/
theorem Leads.extended (a : Leads k x y w) (v : List Char) :
    Jump.accepts k x (w++v)=Jump.accepts k y v := by
  induction w generalizing x with
  | nil => cases Option.some.inj a; rfl
  | cons c w ih =>
    have ne : c≠'J' := by
      rintro rfl
      simp [Leads,travel,move] at a
    rw [List.cons_append,Jump.accepts,if_neg ne]
    unfold Leads at a
    rw [travel] at a
    cases h : move k x c with
    | none => simp [h] at a
    | some m => rw [h] at a;exact ih a

/-- In the extra case the word is all forward, J, all reverse.
A forward or backward leg costs at most log₂ of the starting stride. -/
theorem direct_jump (e : Ends k z) (ready : Jump.ready k z) (found : Sender k (late z)) :
    ∃ i, ∃ r : List Char, Reverse r ∧ i≤k.a.log2 ∧ r.length≤k.a.log2 ∧
      Jump.accepts k k (List.replicate i 'U' ++ 'J'::r)=true := by
  obtain ⟨p,small,path⟩ := found
  have hz : 0<z.a := by have := e.2;omega
  have hk := (positive_up e.1).mpr hz
  have hp := (positive_up path).mpr (by simp [late,hz])
  obtain ⟨i,_,d,_,_,front,_⟩ := letters k e.1
  obtain ⟨j,r,d',len,alphabet,_,back⟩ := letters k path
  have first := (Nat.le_log2 hk.ne').mpr (Nat.le_of_dvd hk d)
  have last := (Nat.le_log2 hk.ne').mpr ((Nat.le_of_dvd hp d').trans small.2.2)
  refine ⟨i,r,alphabet,first,len.le.trans last,?_⟩
  rw [front.extended,Jump.accepts,if_pos rfl,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨ready,?_⟩
  have out := back.extended []
  rw [List.append_nil] at out
  change Jump.accepts k (late z) r=true
  rw [out,Jump.accepts,follows,decide_eq_true_eq];exact small

def Extra (k z : Ray) := Jump.ready k z ∧ Sender k (late z)

theorem extended_iff (pos : 0<k.a) :
    (∃ w, Jump.accepts k k w=true) ↔ (∃ w, follows k k w=true) ∨ Extra k (terminal k) := by
  constructor
  · rintro ⟨w,pass⟩
    rcases from_script pass with old|⟨z,e,ok,sender⟩
    · obtain ⟨u,h⟩ := old.write
      exact .inl ⟨u,h.passes⟩
    rw [(closed pos).agree e (.id _)]
    exact .inr ⟨ok,sender⟩
  rintro (⟨v,pass⟩|⟨ok,sender⟩)
  · exact ⟨v,Jump.includes pass⟩
  obtain ⟨i,r,_,_,_,h⟩ := direct_jump (closed pos) ok sender
  exact ⟨_,h⟩

theorem new_only (pos : 0<k.a) (success : Jump.accepts k k w=true)
    (blocked : ¬∃ v, follows k k v=true) :
    ∃ i, ∃ r : List Char, Reverse r ∧ i≤k.a.log2 ∧ r.length≤k.a.log2 ∧
      Jump.accepts k k (List.replicate i 'U' ++ 'J'::r)=true := by
  have h := ((extended_iff pos).mp ⟨_,success⟩).resolve_left blocked
  exact direct_jump (closed pos) h.1 h.2

theorem extended_bound (pos : 0<k.a) :
    (∃ w, Jump.accepts k k w=true) ↔
    ∃ w : List Char, w.length≤cap k.a ∧ w.count 'T'+w.count 'J'≤1 ∧ Jump.accepts k k w=true := by
  constructor
  · rintro ⟨w,pass⟩
    by_cases old : ∃ u, follows k k u=true
    · obtain ⟨u,len,count,h⟩ := (bounded_iff pos).mp old
      have avoid : ∀ x : Ray, ∀ v : List Char, follows k x v=true → 'J'∉v := by
        intro x v
        induction v generalizing x with
        | nil => simp
        | cons c v ih =>
          intro yes
          rw [follows] at yes
          split at yes
          · contradiction
          rename_i y edge
          have ne : 'J'≠c := by rintro rfl;simp [move] at edge
          simp [ne,ih _ yes]
      exact ⟨u,len,by rw [List.count_eq_zero.mpr (avoid k u h)];exact count,Jump.includes h⟩
    obtain ⟨i,r,alphabet,a,b,h⟩ := new_only pos pass old
    have free (c : Char) (he : c≠'E') (ho : c≠'O') : r.count c=0 := by
      apply List.count_eq_zero.mpr
      intro mem
      exact (alphabet c mem).elim he ho
    refine ⟨_,?_,?_,h⟩
    · rw [List.length_append,List.length_replicate,List.length_cons];unfold cap;omega
    · simp [List.count_replicate,free 'T' (by decide) (by decide),free 'J' (by decide) (by decide)]
  rintro ⟨_,_,_,h⟩
  exact ⟨_,h⟩

namespace Search

def expanded (k : Ray) := possible k ||
  (decide (Jump.ready k (terminal k)) && lower k (late (terminal k)))

theorem expanded_iff (pos : 0<k.a) : expanded k=true ↔ ∃ w, Jump.accepts k k w=true := by
  have h := (positive_up (closed pos).1).mp pos
  rw [expanded,Bool.or_eq_true,correct pos,Bool.and_eq_true,decide_eq_true_eq,
    lower_iff (t:=late (terminal k)) k (by simp [late,h]),extended_iff pos,Extra]

end Search
end CollatzMarks.Uniform
