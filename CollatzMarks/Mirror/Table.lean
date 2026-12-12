import CollatzMarks.Mirror.First

/-! To exclude every suffix with eighteen odd moves and at most
35 halvings, pad with leading doublings on the negative side. Only
647 possible magnitudes remain. This is a finite kernel calculation. -/
namespace CollatzMarks.Mirror
open Reverse

theorem double (a d : ℕ) :
    (minusStep^[d]) (2^d*a)=a ∧ ∀ t, count (2^d*a) (d+t)=count a t := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : minusStep (2*(2^d*a))=2^d*a := by simp [minusStep]
    rw [pow_succ',Nat.mul_assoc,Function.iterate_succ_apply,h]
    refine ⟨ih.1,fun t => ?_⟩
    rw [Nat.succ_add,count,h,ih.2]
    simp [oddUpdate]

theorem pad {a t h r : ℕ} (hit : (minusStep^[t]) a=4) (ct : count a t=r)
    (le : t≤r+h) :
    ∃ b, (minusStep^[r+h]) b=4 ∧ count b (r+h)=r := by
  let d := r+h-t
  refine ⟨2^d*a,?_⟩
  have eq : r+h=d+t := (Nat.sub_add_cancel le).symm
  rw [eq,Nat.add_comm d,Function.iterate_add_apply,(double a d).1,Nat.add_comm t,
    (double a d).2]
  exact ⟨hit,ct⟩

/-- Absence of a seed through n at a single padded clock. -/
def noMirror (r h : ℕ) : ℕ → Bool
  | 0 => true
  | b+1 => decide ((minusStep^[r+h]) (b+1)≠4 ∨ count (b+1) (r+h)≠r) && noMirror r h b

theorem noMirror_iff (r h n : ℕ) :
    noMirror r h n=true ↔ ∀ b≤n, (minusStep^[r+h]) b=4 → count b (r+h)≠r := by
  induction n with
  | zero =>
    simp [noMirror,Function.iterate_fixed (by decide : minusStep 0=0)]
  | succ n ih =>
    rw [noMirror,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨new,rest⟩ b lo hit
      by_cases e : b=n+1
      · rw [e] at hit ⊢
        exact new.resolve_left (not_not.mpr hit)
      exact rest b (by omega) hit
    · intro all
      exact ⟨or_iff_not_imp_left.mpr (fun eq => all _ le_rfl (not_not.mp eq)),
        fun b le => all b (by omega)⟩

/-- At a fixed halving budget, padding lets the distortion bound
give a single interval of seeds for all the shorter paths too. -/
theorem noMirror_complete {r h n : ℕ}
    (wide : (2*r+1)*(2^h*4)^6 < (3^r*(n+1))^6) :
    noMirror r h n=true ↔ ∀ a t, (minusStep^[t]) a=4 → count a t=r → r+h<t := by
  rw [noMirror_iff]
  constructor
  · intro clear a t hit ct
    by_contra! short
    obtain ⟨b,goal,cnt⟩ := pad hit ct short
    have cap : b≤n := by
      by_contra! large
      have lim := distortion goal
      rw [cnt,Nat.add_sub_cancel_left] at lim
      exact wide.not_ge ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ large) 6).trans lim)
    exact clear b cap goal cnt
  · intro after b _ hit ct
    exact (lt_irrefl _ (after b (r+h) hit ct))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
private theorem table : noMirror 18 35 647=true := by decide +kernel

theorem tiny {a t : ℕ} (hit : (minusStep^[t]) a=4) (ct : count a t=18) :
    4*a≤2^(t-18) := by
  have pay := distortion hit
  rw [ct] at pay
  by_contra! bad
  let h := t-18
  have l : (2^h*3^18)^6<(4*a*3^18)^6 :=
    Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_right bad (by decide)) (by decide)
  have no : (2^h*3^18)^6 < (2^h*3^18)^6 := by
    calc
      _ < (4*a*3^18)^6 := l
      _ = 4^6*(3^18*a)^6 := by ring
      _ ≤ 4^6*((2*18+1)*(2^h*4)^6) := Nat.mul_le_mul_left _ pay
      _ = (4^6*37*4^6)*(2^h)^6 := by ring
      _ ≤ (3^18)^6*(2^h)^6 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  exact (lt_irrefl _ no)

theorem min_time {a t : ℕ} (hit : (minusStep^[t]) a=4) (ct : count a t=18) :
    54≤t := by
  exact (noMirror_complete (r:=18) (h:=35) (n:=647) (by decide +kernel)).mp
    table a t hit ct

theorem attains : (minusStep^[54]) 727=4 ∧ count 727 54=18 := by decide +kernel

end CollatzMarks.Mirror
