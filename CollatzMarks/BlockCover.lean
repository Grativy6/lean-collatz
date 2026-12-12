import CollatzMarks.Thin

/-! Variable-length growth bounds above a verified floor.
The two children split the unknown integer parameter by parity. Each
leaf certifies an inequality on the entire remaining arithmetic ray. -/

namespace CollatzMarks.Blocks

open Thin
open private odds_next from CollatzMarks.Thin
open private odd_split from CollatzMarks.RisingPrice

structure Ray where
  first : ℕ
  current : ℕ
  count : ℕ

/-- At depth t the two strides are 2^t and 3^count. -/
def Ray.has (r : Ray) (n t : ℕ) : Prop :=
  r.count=odds t n ∧ ∃ q : ℕ, n=2^t*q+r.first ∧
    (shortcut^[t]) n=3^r.count*q+r.current

def Ray.child (r : Ray) (t i : ℕ) : Ray :=
  let x := 3^r.count*i+r.current
  ⟨2^t*i+r.first, shortcut x, r.count+oddUpdate x⟩

/-- Discard only terms known to be at or below the floor at this step. -/
def Ray.trim (r : Ray) (t F : ℕ) : Ray :=
  let d := 3^r.count
  let j := (F+d-r.current)/d
  ⟨2^t*j+r.first, d*j+r.current, r.count⟩

private theorem trim_ok {r : Ray} {n t F : ℕ} (h : r.has n t)
    (hi : F < (shortcut^[t]) n) : (r.trim t F).has n t := by
  obtain ⟨count,q,orig,dest⟩ := h
  let d := 3^r.count
  let j := (F+d-r.current)/d
  have hq : j≤q := by
    have e : F < d*q+r.current := by rw [dest] at hi;exact hi
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<3))).mpr
    rw [Nat.succ_mul,Nat.mul_comm q]
    have hd : 0<d := Nat.pow_pos (by decide)
    unfold d at *
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hq
  refine ⟨count,u,?_,?_⟩
  · change n=2^t*u+(2^t*j+r.first)
    rw [orig,hu]; ring
  · change (shortcut^[t]) n=d*u+(d*j+r.current)
    rw [dest,hu]
    dsimp [d]
    ring

private theorem branch_ok {r : Ray} {n t : ℕ} (h : r.has n t) :
    ∃ i < 2, (r.child t i).has n (t+1) := by
  obtain ⟨count,q,orig,dest⟩ := h
  let i := q%2
  let u := q/2
  let x := 3^r.count*i+r.current
  let d := 3^r.count
  have e : q=2*u+i := by dsimp [u,i];omega
  have hdest : (shortcut^[t]) n=2*d*u+x := by rw [dest,e]; dsimp [d,x];ring
  have odd : oddUpdate ((shortcut^[t]) n)=oddUpdate x := by
    rw [hdest,Nat.mul_assoc]
    simp only [oddUpdate,show (2*(d*u)+x)%2=x%2 by omega]
  refine ⟨i,Nat.mod_lt _ (by decide),?_,u,?_,?_⟩
  · change r.count+oddUpdate x=odds (t+1) n
    rw [odds_next,odd,count]
  · change n=2^(t+1)*u+(2^t*i+r.first)
    rw [orig,e,pow_succ];ring
  · change (shortcut^[t+1]) n=3^(r.count+oddUpdate x)*u+shortcut x
    rw [Function.iterate_succ_apply',hdest,shortcut_affine,pow_add]
    have hg : shortcutGain x=3^(oddUpdate x) := by
      by_cases h : x%2=0 <;> simp [shortcutGain,oddUpdate,h]
    rw [hg]
    dsimp [d]
    ring

def Ray.paid (r : Ray) (A B t : ℕ) : Prop :=
  0<t ∧ 2^t*B^r.count*r.current ≤ A^r.count*r.first

instance (r : Ray) (A B t : ℕ) : Decidable (r.paid A B t) := by
  unfold Ray.paid; infer_instance

def covers (F A B : ℕ) : ℕ → ℕ → Ray → Bool
  | 0, t, r => decide (r.paid A B t)
  | f+1, t, r => if r.paid A B t then true else
      covers F A B f (t+1) ((r.child t 0).trim (t+1) F) &&
      covers F A B f (t+1) ((r.child t 1).trim (t+1) F)

def Growth (A B n t : ℕ) :=
  2^t*B^(odds t n)*(shortcut^[t]) n ≤ A^(odds t n)*n

private theorem paid_ok {r : Ray} {A B n t : ℕ} (scale : 3*B ≤ A)
    (h : r.has n t) (ok : r.paid A B t) : Growth A B n t := by
  obtain ⟨count,q,orig,dest⟩ := h
  unfold Growth
  rw [←count,dest]
  calc
    _ = 2^t*((3*B)^r.count*q)+2^t*B^r.count*r.current := by rw [mul_pow]; ring
    _ ≤ 2^t*(A^r.count*q)+A^r.count*r.first :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left scale _))) ok.2
    _ = _ := by rw [orig];ring

private theorem sound {F A B n : ℕ} (scale : 3*B ≤ A)
    (above : ∀ i, F < (shortcut^[i]) n)
    {f t : ℕ} {r : Ray} (h : r.has n t) (check : covers F A B f t r=true) :
    ∃ j, 0<j ∧ j≤t+f ∧ Growth A B n j := by
  induction f generalizing t r with
  | zero =>
    have ok : r.paid A B t := of_decide_eq_true check
    exact ⟨t,ok.1,le_rfl,paid_ok scale h ok⟩
  | succ f ih =>
    rw [covers] at check
    split at check
    · next ok => exact ⟨t,ok.1,by omega,paid_ok scale h ok⟩
    next =>
      obtain ⟨i,hi,branch⟩ := branch_ok h
      have go := trim_ok branch (above (t+1))
      have pair := Bool.and_eq_true_iff.mp check
      have good : covers F A B f (t+1) ((r.child t i).trim (t+1) F)=true := by
        interval_cases i
        · exact pair.1
        · exact pair.2
      obtain ⟨j,hpos,limit,grow⟩ := ih go good
      exact ⟨j,hpos,by omega,grow⟩

def Pass (F A B M : ℕ) : Prop :=
  covers F A B M 0 ⟨F+1,F+1,0⟩ = true

/-- A successful finite computation produces a growth estimate starting
at any point of any orbit entirely above F. -/
theorem pass_sound {F A B M n : ℕ} (scale : 3*B ≤ A) (pass : Pass F A B M)
    (above : ∀ i, F < (shortcut^[i]) n) :
    ∃ j, 0<j ∧ j≤M ∧ Growth A B n j := by
  have high : F<n := above 0
  have h : Ray.has ⟨F+1,F+1,0⟩ n 0 := by
    refine ⟨rfl,n-(F+1),?_,?_⟩ <;> simp <;> omega
  simpa using sound scale above h pass

theorem short_pass : Pass 4478976 (3*(25*4478976)+17) (25*4478976) 22 := by
  unfold Pass
  decide +kernel


private theorem crude (n t : ℕ) : 2^t*(shortcut^[t]) n ≤ 4^t*n := by
  induction t with
  | zero => simp
  | succ t ih =>
    let x := (shortcut^[t]) n
    have h : 2*shortcut x ≤ 4*x := by unfold shortcut;split <;> omega
    rw [Function.iterate_succ_apply',pow_succ,pow_succ,Nat.mul_assoc]
    calc
      _ ≤ 2^t*(4*x) := Nat.mul_le_mul_left _ h
      _ = 4*(2^t*x) := by ring
      _ ≤ 4*(4^t*n) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- Concatenate the checked blocks. There is at most one incomplete
block, charged once even when the requested prefix is very long. -/
theorem envelope {F A B M n : ℕ} (scale : 3*B ≤ A) (pass : Pass F A B M)
    (above : ∀ i, F < (shortcut^[i]) n) (t : ℕ) :
    2^t*B^(odds t n)*(shortcut^[t]) n ≤ 4^M*A^(odds t n)*n := by
  induction t using Nat.strong_induction_on generalizing n with
  | h t ih =>
    obtain ⟨s,hs,cap,grow⟩ := pass_sound scale pass above
    by_cases short : t<s
    · calc
        _ = B^(odds t n)*(2^t*(shortcut^[t]) n) := by ring
        _ ≤ A^(odds t n)*(4^M*n) := Nat.mul_le_mul
          (Nat.pow_le_pow_left (by omega : B≤A) _)
          ((crude n t).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
            (show t≤M by omega))))
        _ = _ := by ring
    obtain ⟨k,hk⟩ : ∃ k, t=k+s := ⟨t-s,by omega⟩
    let x := (shortcut^[s]) n
    have cont : ∀ i, F < (shortcut^[i]) x := fun i => by
      unfold x
      rw [← Function.iterate_add_apply]
      exact above _
    have later := ih k (by omega) cont
    have counts : odds t n=odds s n+odds k x := by rw [hk];exact odd_split s k n
    rw [counts,hk,Function.iterate_add_apply,pow_add 2,pow_add B,pow_add A]
    calc
      _ = 2^s*B^(odds s n)*(2^k*B^(odds k x)*(shortcut^[k]) x) := by dsimp [x];ring
      _ ≤ 2^s*B^(odds s n)*(4^M*A^(odds k x)*x) := Nat.mul_le_mul_left _ later
      _ = 4^M*A^(odds k x)*(2^s*B^(odds s n)*x) := by ring
      _ ≤ 4^M*A^(odds k x)*(A^(odds s n)*n) := Nat.mul_le_mul_left _ grow
      _ = _ := by ring

/-- A constant factor in front of all powers cannot reverse the order of
their bases. The induction uses just the first two binomial terms. -/
theorem remove_slack {a b C : ℕ} (hb : 0<b) (h : ∀ i : ℕ, a^i ≤ C*b^i) : a≤b := by
  by_contra! lt
  have low (i : ℕ) : (b+i)*b^i ≤ b*a^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ = ((b+i)*b+b)*b^i := by rw [pow_succ];ring
        _ ≤ ((b+i)*(b+1))*b^i := Nat.mul_le_mul_right _ (by rw [Nat.mul_succ];omega)
        _ = ((b+i)*b^i)*(b+1) := by ring
        _ ≤ (b*a^i)*a := Nat.mul_le_mul ih lt
        _ = _ := by rw [pow_succ];ring
  let i := b*C
  have hh := (low i).trans (Nat.mul_le_mul_left b (h i))
  rw [←Nat.mul_assoc b C] at hh
  have hsmall := Nat.le_of_mul_le_mul_right hh (Nat.pow_pos hb)
  dsimp [i] at hsmall
  omega

end CollatzMarks.Blocks
