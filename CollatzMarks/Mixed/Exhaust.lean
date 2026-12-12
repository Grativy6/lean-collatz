import CollatzMarks.Mixed.Targets

/-! An executable decision for the four-letter affine language.
The search keeps both the ordinary and the odd-only queries. The
depth limit is complete because each reverse letter contributes
another factor of two to the candidate stride. -/
namespace CollatzMarks.Uniform
open Mixed

namespace Search

/-- Full search permits both predecessors. A switch site uses just
the odd predecessor. -/
def step (full : Bool) : Ray → Ray → Prop := if full then Edge else Rise

def Test (full : Bool) (ask : Ray → Bool) (t : Ray) :=
  ∃ x, ask x=true ∧ Relation.ReflTransGen (step full) x t

def scan (full : Bool) (ask : Ray → Bool) : ℕ → Ray → Bool
  | 0,t => ask t
  | n+1,t => ask t || (full && scan full ask n (even t)) ||
      (t.a%3 == 0 && t.b%3 == 2 && scan full ask n (odd ⟨t.a/3,t.b/3⟩))

variable {full : Bool} {ask : Ray → Bool} {x y z k t : Ray} {n i : ℕ}

theorem edge (h : step full x y) : Edge x y := by
  cases full
  · change Rise x y at h;cases h;exact .turn _
  exact h

theorem odd_step (full : Bool) (x : Ray) : step full (odd x) (sw x) := by
  cases full
  · exact Rise.turn _
  · exact Edge.turn _

theorem Test.follow (hit : Test full ask x) (e : step full x y) : Test full ask y := by
  obtain ⟨u,h,p⟩ := hit
  exact ⟨u,h,p.tail e⟩

theorem sound (h : scan full ask n t=true) : Test full ask t := by
  induction n generalizing t with
  | zero => exact ⟨t,h,.refl⟩
  | succ n ih =>
    rw [scan] at h
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    rcases h with (yes|⟨rfl,ok⟩)|⟨⟨a,b⟩,ok⟩
    · exact ⟨t,yes,.refl⟩
    · exact (ih ok).follow (Edge.halve t)
    have same : sw ⟨t.a/3,t.b/3⟩=t := ext (by simp [sw];omega) (by simp [sw];omega)
    have e := odd_step full ⟨t.a/3,t.b/3⟩
    rw [same] at e
    exact (ih ok).follow e

theorem at_root (h : ask t=true) (n : ℕ) : scan full ask n t=true := by
  cases n <;> simp [scan,h]

theorem add_step (e : step full x y) (h : scan full ask n x=true) :
    scan full ask (n+1) y=true := by
  have add (p : Ray) (go : scan full ask n (odd p)=true) :
      scan full ask (n+1) (sw p)=true := by
    have r : ((3*p.b+2)/3)=p.b := by omega
    rw [scan]
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
    right
    exact ⟨by simp [sw],by simp [sw,r];exact go⟩
  cases full with
  | false =>
    change Rise x y at e
    cases e
    exact add _ h
  | true =>
    change Edge x y at e
    cases e with
    | halve p => simp [scan,h]
    | turn p => exact add p h

/-- Account for each step in powers of two, without requiring the
path length as data from the caller. -/
theorem cost (hit : Relation.ReflTransGen (step full) x t) (yes : ask x=true) :
    ∃ m : ℕ, (∀ d : ℕ, 2^d∣t.a → 2^(d+m)∣x.a) ∧
      ∀ n ≥ m, scan full ask n t=true := by
  induction hit with
  | refl => exact ⟨0,fun _ d => d,fun n _ => at_root yes n⟩
  | tail _ e ih =>
    obtain ⟨m,budget,ok⟩ := ih
    refine ⟨m+1,?_,?_⟩
    · intro d dvd
      rw [show d+(m+1)=d+1+m by omega]
      exact budget _ ((edge e).spend dvd)
    · intro n le
      cases n with
      | zero => omega
      | succ n => exact add_step e (ok n (by omega))

theorem exact_scan (a : ℕ) (bound : ∀ y, ask y=true → y.a≤a) (pos : 0<t.a) :
    scan full ask a.log2 t=true ↔ Test full ask t := by
  refine ⟨sound,?_⟩
  rintro ⟨y,h,g⟩
  have line : Up y t := Relation.ReflTransGen.mono (r:=step full) (p:=Edge)
    (fun _ _ h => edge h) y t g
  have hy := (positive_up line).mpr pos
  have ha := hy.trans_le (bound y h)
  obtain ⟨m,s,work⟩ := cost g h
  have d : 2^m∣y.a := by simpa using s 0 (by simp)
  exact work _ ((Nat.le_log2 ha.ne').mpr ((Nat.le_of_dvd hy d).trans (bound y h)))

def lower (k t : Ray) :=
  scan true (fun y => decide (0<y.b ∧ y.b<k.b ∧ y.a≤k.a)) k.a.log2 t

def site (k t : Ray) :=
  scan false (fun y => decide (2≤y.b ∧ y.b<2*k.b ∧ y.a≤2*k.a)) (2*k.a).log2 t

def possible (k : Ray) :=
  let z := terminal k
  lower k z || ((site k z && lower k (sw z)) || (site k (even z) && lower k (late z)))

theorem lower_iff (k : Ray) (pos : 0<t.a) : lower k t=true ↔ Sender k t := by
  unfold lower
  rw [exact_scan k.a (fun y yes => (of_decide_eq_true yes).2.2) pos]
  simp only [Test,step,Sender,Small,decide_eq_true_eq,if_true]

theorem site_iff (k : Ray) (pos : 0<t.a) : site k t=true ↔ Site k t := by
  unfold site
  rw [exact_scan (2*k.a) (fun y yes => (of_decide_eq_true yes).2.2) pos]
  simp only [Test,step,Site,Guard,decide_eq_true_eq,Bool.false_eq_true,if_false]

/-- A negative answer excludes every word of the original language.
It carries no negative conclusion about a finer grid or the orbit. -/
theorem correct (pos : 0<k.a) :
    possible k=true ↔ ∃ w, follows k k w=true := by
  have h := (positive_up (closed pos).1).mp pos
  rw [classification pos]
  simp only [possible,Bool.or_eq_true,Bool.and_eq_true,Three,lower_iff k h,site_iff k h,
    site_iff (t:=even (terminal k)) k (by simp [even,h]),
    lower_iff (t:=sw (terminal k)) k (by simp [sw,h]),
    lower_iff (t:=late (terminal k)) k (by simp [late,h])]

end Search
end CollatzMarks.Uniform
