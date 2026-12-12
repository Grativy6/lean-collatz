import Mathlib.Tactic.Ring

/-! Compare 2^p with (a/b)^q using short integer intervals.
The checker verifies the exponents too. Exponents outside the 48-bit
input range or an interval that still contains one cannot give a proof. -/

namespace CollatzMarks.PowerCheck

def scale : ℕ := 2^144

structure Band where
  q : ℕ
  p : ℕ
  lo : ℕ
  hi : ℕ

def Band.next (t : Band) (a b i j : ℕ) : Band :=
  let m := scale * (2^j * b^i)
  ⟨2*t.q+i, 2*t.p+j, t.lo^2*a^i/m, t.hi^2*a^i/m+1⟩

def encloses (a b : ℕ) (t : Band) : Prop :=
  t.lo*(2^t.p*b^t.q) ≤ scale*a^t.q ∧ scale*a^t.q ≤ t.hi*(2^t.p*b^t.q)

private theorem next_bounds {L U P N A E : ℕ} (he : 0<E)
    (low : L*P ≤ scale*N) (high : scale*N ≤ U*P) :
    (L^2*A/(scale*E))*(P^2*E) ≤ scale*(N^2*A) ∧
      scale*(N^2*A) ≤ (U^2*A/(scale*E)+1)*(P^2*E) := by
  have pos : 0<scale := by decide
  let m := scale*E
  have hm : 0<m := Nat.mul_pos pos he
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = (m*(L^2*A/m))*P^2 := by dsimp [m];ring
      _ ≤ (L^2*A)*P^2 := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
      _ = (L*P)^2*A := by ring
      _ ≤ (scale*N)^2*A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left low _)
      _ = _ := by ring
  · have up : U^2*A ≤ m*(U^2*A/m+1) := by
      have div := Nat.mod_add_div (U^2*A) m
      have rem := Nat.mod_lt (U^2*A) hm
      rw [Nat.mul_succ]
      omega
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = (scale*N)^2*A := by ring
      _ ≤ (U*P)^2*A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left high _)
      _ = (U^2*A)*P^2 := by ring
      _ ≤ (m*(U^2*A/m+1))*P^2 := Nat.mul_le_mul_right _ up
      _ = _ := by dsimp [m];ring

theorem next_sound {a b : ℕ} {t : Band} (hb : 0<b) (h : encloses a b t) (i j : ℕ) :
    encloses a b (t.next a b i j) := by
  have pos : 0<2^j*b^i := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos hb)
  have out := next_bounds (A:=a^i) pos h.1 h.2
  have dn : 2^(2*t.p+j)*b^(2*t.q+i)=(2^t.p*b^t.q)^2*(2^j*b^i) := by
    rw [pow_add,pow_add,Nat.mul_comm 2 t.p,Nat.mul_comm 2 t.q,pow_mul,pow_mul]
    ring
  have nr : a^(2*t.q+i)=(a^t.q)^2*a^i := by rw [pow_add,Nat.mul_comm 2 t.q,pow_mul]
  simp only [encloses,Band.next,dn,nr]
  exact out

def track (a b : ℕ) : List (ℕ × ℕ) → Band
  | [] => ⟨0,0,scale,scale⟩
  | (i,j)::ds => (track a b ds).next a b i j

theorem track_sound {a b : ℕ} (hb : 0<b) (ds : List (ℕ × ℕ)) :
    encloses a b (track a b ds) := by
  induction ds with
  | nil => simp [track,encloses]
  | cons d ds ih => exact next_sound hb ih d.1 d.2

def digits (q p : ℕ) : List (ℕ × ℕ) :=
  (List.range 48).map fun i => (q/2^i%2,p/2^i%2)

/-- True if the given side is strictly larger. The last comparison
uses the adverse end of the rounding interval. -/
def test (a b q p : ℕ) (left : Bool) : Bool :=
  let t := track a b (digits q p)
  t.q == q && t.p == p && (if left then decide (scale < t.lo) else decide (t.hi < scale))

theorem lower {a b q p : ℕ} (hb : 0<b) (ok : test a b q p true = true) :
    2^p*b^q < a^q := by
  let t := track a b (digits q p)
  have h : t.q=q ∧ t.p=p ∧ scale<t.lo := by simpa [test,t,and_assoc] using ok
  have bound : t.lo * (2^t.p*b^t.q) ≤ scale*a^t.q := (track_sound hb (digits q p)).1
  rw [h.1,h.2.1] at bound
  exact Nat.lt_of_mul_lt_mul_left
    ((Nat.mul_lt_mul_of_pos_right h.2.2 (Nat.mul_pos (Nat.two_pow_pos p) (Nat.pow_pos hb))).trans_le bound)

theorem upper {a b q p : ℕ} (hb : 0<b) (ok : test a b q p false = true) :
    a^q < 2^p*b^q := by
  let t := track a b (digits q p)
  have h : t.q=q ∧ t.p=p ∧ t.hi<scale := by simpa [test,t,and_assoc] using ok
  have bound : scale*a^t.q ≤ t.hi*(2^t.p*b^t.q) := (track_sound hb (digits q p)).2
  rw [h.1,h.2.1] at bound
  exact Nat.lt_of_mul_lt_mul_left
    (bound.trans_lt (Nat.mul_lt_mul_of_pos_right h.2.2
      (Nat.mul_pos (Nat.two_pow_pos p) (Nat.pow_pos hb))))

end CollatzMarks.PowerCheck
