import CollatzMarks.Neighbor.Clocks
import CollatzMarks.Neighbor.Exit

/-! A complete affirmative answer on an old parent can require no
choice bit. To replay the selected comparison, even a fixed modulus
together with the exact rise length may fail. -/
namespace CollatzMarks.Neighbor.Turn
open Clocks
open private affine from CollatzMarks.Beyond.Label
variable {s k v u : ℕ}

/-- Fix the old parent and even the two extra trits used in its
higher-price test. Vary only the unrestricted index k. -/
def index (s k : ℕ) := s + 6561*k
def parameter (s k : ℕ) := 1205 + 23328*index s k
def line (s k : ℕ) := 339+6561*s+43046721*k

theorem source (s k : ℕ) :
    original (parameter s k)=Thin.start 231413 (index s k) := by
  unfold original parameter Thin.start;ring

theorem state (s k : ℕ) :
    pivot (parameter s k)+1=64*line s k := by
  unfold parameter pivot line index;ring

theorem run (eq : line s k=2^v*u) :
    pivot (parameter s k)+1=2^(6+v)*u := by
  rw [state,eq,pow_add,Nat.mul_assoc];rfl

structure Reading where
  old : ℕ
  lift : ℕ
  rise : ℕ
  unit : ℕ
  split : line old lift=2^rise*unit
  exactUnit : unit%2=1

def Reading.rank (a : Reading) := 6+a.rise
def Reading.q (a : Reading) := parameter a.old a.lift
def Reading.high (a : Reading) := decide (3^a.rank*a.unit%4=3)

theorem directions (a : Reading) :
    (Left a.q a.rank ↔ a.high=false) ∧ (Right a.q a.rank ↔ a.high=true) := by
  have h := (Clocks.left (run a.split) a.exactUnit).1
  have g := (Clocks.right (run a.split) a.exactUnit).1
  unfold Reading.q Reading.high Reading.rank
  rw [h,g,decide_eq_true_eq,decide_eq_false_iff_not]
  have b := odd_exit a.exactUnit (6+a.rise)
  omega

theorem affordable (a : Reading) : VisitRay.By (Thin.start 231413 (index a.old a.lift))
    0 (2*a.rank+8) := by
  rw [←source]
  exact zero (run a.split) a.exactUnit

theorem exists_reading (s k : ℕ) :
    ∃ a : Reading, a.old=s ∧ a.lift=k := by
  obtain ⟨r,u,odd,h⟩ := Nat.exists_eq_two_pow_mul_odd (show line s k≠0 by unfold line;omega)
  exact ⟨⟨s,k,r,u,h,Nat.odd_iff.mp odd⟩,rfl,rfl⟩

private theorem sample (s v : ℕ) :
    ∃ k u, line s k=2^v*u ∧ u%2=1 := by
  obtain ⟨k,h⟩ := affine ((by decide : Nat.Coprime 2 43046721).pow_left (v+1))
    (by positivity) (by decide) (339+6561*s) (2^v)
  rw [Nat.add_comm (43046721*k)] at h
  change line s k ≡ 2^v [MOD 2^(v+1)] at h
  have r : line s k%2^(v+1)=2^v := Eq.trans h
    (Nat.mod_eq_of_lt (by rw [pow_succ]; have := Nat.two_pow_pos v;omega))
  refine ⟨k,1+2*(line s k/2^(v+1)),?_,by omega⟩
  have eq := Nat.mod_add_div (line s k) (2^(v+1))
  rw [r] at eq
  calc
    _ = 2^v + 2^(v+1)*(line s k/2^(v+1)) := eq.symm
    _ = _ := by rw [pow_succ];ring

/-- Both original starts agree modulo any requested positive m.
Even the exact rise length and the earlier coefficient s agree. -/
theorem ambiguity (s h : ℕ) {m : ℕ} (pos : 0<m) :
    ∃ a b : Reading, a.old=s ∧ b.old=s ∧ h≤a.rank ∧ a.rank=b.rank ∧
      a.lift ≡ b.lift [MOD m] ∧ a.high≠b.high := by
  obtain ⟨d,w,odd,hm⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  let t := d+h
  obtain ⟨k,u,first,a⟩ := sample s t
  let j := k+2^(t+1)*w
  let u' := u+2*43046721*w
  have next : line s j=2^t*u' := by
    calc
      _ = line s k+43046721*(2^(t+1)*w) := by unfold line j;ring
      _ = _ := by rw [first,pow_succ]; unfold u';ring
  have b : u'%2=1 := by unfold u';omega
  have rem : k ≡ j [MOD m] := by
    symm
    apply Nat.add_modEq_left_iff.mpr
    rw [hm]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow _ (by unfold t;omega)) _
  refine ⟨⟨s,k,t,u,first,a⟩,⟨s,j,t,u',next,b⟩,rfl,rfl,?_,rfl,rem,?_⟩
  · change h≤6+t;unfold t;omega
  change decide (3^(6+t)*u%4=3)≠decide (3^(6+t)*u'%4=3)
  have x := odd_exit a (6+t)
  have y := odd_exit (Nat.odd_iff.mp odd) (6+t)
  have e : 3^(6+t)*u' = 3^(6+t)*u + 86093442*(3^(6+t)*w) := by unfold u';ring
  intro same
  simp only [decide_eq_decide] at same
  omega

theorem ordinary (t : ℕ) : ∃ i, VisitRay.By (Thin.start 231413 t) 0 i := by
  obtain ⟨a,h,k⟩ := exists_reading t 0
  have hit := affordable a
  rw [h,k,index,Nat.mul_zero,Nat.add_zero] at hit
  exact ⟨_,hit⟩

theorem same_source {m : ℕ} {a b : Reading}
    (same : a.old=b.old) (h : a.lift ≡ b.lift [MOD m]) :
    Thin.start 231413 (index a.old a.lift) ≡
      Thin.start 231413 (index b.old b.lift) [MOD m] := by
  rw [same]
  exact (((h.mul_left 6561).add_left b.old).mul_left 4478976).add_left 231413

end CollatzMarks.Neighbor.Turn
