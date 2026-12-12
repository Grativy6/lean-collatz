import CollatzMarks.Cluster.Step
import Mathlib.Data.Finset.Image

/-! A complete inverse for one grouped step. Clock index t denotes
t+2 applications of the ordinary rule. -/
namespace CollatzMarks.Cluster
open Finset

def rank (w : ℕ) := (Origin.peel (4*w+1)).1
def core (w : ℕ) := (Origin.peel (4*w+1)).2

theorem factors (w : ℕ) :
    4*w+1=3^rank w*core w ∧ core w%3≠0 :=
  Origin.peel_spec (by omega)

theorem core_pos (w : ℕ) : 0<core w := by
  have := (factors w).2
  omega

private theorem odd_factor {w a u : ℕ} (h : 4*w+1=a*u) : Odd u := by
  rw [Nat.odd_iff]
  by_contra no
  have even : 2∣u := by omega
  have : 2∣4*w+1 := h ▸ dvd_mul_of_dvd_right even a
  omega

theorem ticket (n w t : ℕ) :
    jump n=w ∧ index n=t ↔
    ∃ u, 4*w+1=3^(t/2+t%2)*u ∧ n+1=2^(t/2)*u := by
  constructor
  · rintro ⟨rfl,rfl⟩
    obtain ⟨e,u,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n+1≠0)
    obtain ⟨i,eq⟩ := decode fac odd
    have hi : extra (3^e*u) ≤ 1 := by unfold extra;split <;> decide
    have half : index n/2=e := by omega
    have bit : index n%2=extra (3^e*u) := by omega
    rw [half,bit,Nat.add_comm e,pow_add]
    exact ⟨u,by rw [Nat.mul_assoc];exact eq,fac⟩
  · rintro ⟨u,eq,fac⟩
    obtain ⟨i,last⟩ := decode fac (odd_factor eq)
    have bit : extra (3^(t/2)*u)=t%2 := by
      rw [Nat.add_comm (t/2),pow_add,Nat.mul_assoc] at eq
      unfold extra
      rcases Nat.mod_two_eq_zero_or_one t with h|h <;>
        rw [h] at eq ⊢ <;> norm_num at eq <;> split <;> omega
    rw [bit] at i last
    rw [Nat.add_comm (t/2),pow_add,Nat.mul_assoc] at eq
    omega

private theorem limit {w j u : ℕ} (h : 4*w+1=3^j*u) : j≤rank w := by
  by_contra! gt
  have d : 3^(rank w+1) ∣ 4*w+1 := by
    rw [h]
    exact (pow_dvd_pow 3 gt).trans (dvd_mul_right _ _)
  rw [(factors w).1,pow_succ] at d
  have : 3 ∣ core w := Nat.dvd_of_mul_dvd_mul_left (by positivity) d
  exact (factors w).2 (Nat.mod_eq_zero_of_dvd this)

def remaining (w t : ℕ) := rank w-(t/2+t%2)
def source (w t : ℕ) := 2^(t/2)*(3^remaining w t*core w)-1

theorem source_succ (w t : ℕ) :
    source w t+1=2^(t/2)*(3^remaining w t*core w) := by
  have h := core_pos w
  unfold source
  exact Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (by positivity) h))

theorem bound {n w t : ℕ} (h : jump n=w ∧ index n=t) : t≤2*rank w := by
  obtain ⟨_,eq,_⟩ := (ticket ..).mp h
  have := limit eq
  omega

theorem round_trip {w t : ℕ} (cap : t≤2*rank w) :
    jump (source w t)=w ∧ index (source w t)=t := by
  refine (ticket ..).mpr ⟨_,?_,source_succ w t⟩
  rw [←Nat.mul_assoc,←pow_add,show t/2+t%2+remaining w t=rank w by unfold remaining;omega]
  exact (factors w).1

theorem unique {n m : ℕ} (arrival : jump n=jump m) (clock : index n=index m) : n=m := by
  obtain ⟨u,h,eq⟩ := (ticket n (jump m) (index m)).mp ⟨arrival,clock⟩
  obtain ⟨v,h',eq'⟩ := (ticket m (jump m) (index m)).mp ⟨rfl,rfl⟩
  have e := Nat.eq_of_mul_eq_mul_left (by positivity) (h.symm.trans h')
  rw [e] at eq
  omega

theorem back (n : ℕ) : source (jump n) (index n)=n := by
  obtain ⟨a,b⟩ := round_trip (bound (n:=n) ⟨rfl,rfl⟩)
  exact unique a b

/-- All inputs. Each has a distinct recorded time. -/
def fibre (w : ℕ) := (range (2*rank w+1)).image (source w)

theorem belongs (n w : ℕ) : n ∈ fibre w ↔ jump n=w := by
  constructor
  · intro h
    obtain ⟨t,cap,rfl⟩ := mem_image.mp h
    exact (round_trip (Nat.lt_succ_iff.mp (mem_range.mp cap))).1
  · rintro rfl
    exact mem_image.mpr ⟨index n,mem_range.mpr (Nat.lt_succ_of_le
      (bound (n:=n) ⟨rfl,rfl⟩)),back n⟩

theorem count (w : ℕ) : (fibre w).card=2*rank w+1 := by
  unfold fibre
  rw [card_image_of_injOn,card_range]
  intro s hs t ht eq
  have a := (round_trip (Nat.lt_succ_iff.mp (mem_range.mp hs))).2
  have b := (round_trip (Nat.lt_succ_iff.mp (mem_range.mp ht))).2
  exact a.symm.trans ((congrArg index eq).trans b)

end CollatzMarks.Cluster
