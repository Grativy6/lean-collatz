import CollatzMarks.Climbs.Miss
import CollatzMarks.LateHandoff

/-! At tick 19 on the surviving address, y+5 is twice a
linear function with odd slope 3^16. Every depth and every
repeat count therefore picks out a full child progression. -/
namespace CollatzMarks.Climbs.Home
open Reverse
open private affine from CollatzMarks.Beyond.Label
variable {t k H u q r : ℕ}

def root (t : ℕ) := 236201+4478976*t
def exit (t : ℕ) := 4540211+86093442*t

theorem candidate (t : ℕ) : Refined.Candidate (root t) :=
  Refined.candidate_at_236201 (by simp [root,Nat.add_mul_mod_self_left])

theorem nineteen (t : ℕ) : (collatzStep^[19]) (root t)=exit t := by
  have go := (Entrance.path (s:=10) (x:=236201) (a:=9) (y:=4540211)
    (by decide +kernel) (4374*t)).1
  rw [show 2^10*(4374*t)+236201=root t by unfold root;ring,
    show 3^9*(4374*t)+4540211=exit t by unfold exit;ring] at go
  exact go

def test (k H t : ℕ) :=
  3^(2*k+2)*(2270108+3^16*t) ≡ 2^(3*k-1)*(2^H+5) [MOD 2^(3*k+H)]

instance : Decidable (test k H t) := by unfold test;infer_instance

theorem test_iff (hi : 2≤k) (depth : 7≤H) :
    test k H t ↔ ∃ u q, Site (exit t) k u H q ∧ q%2=1 := by
  have split : 2^(3*k+H)=2^(3*k-1)*2^(H+1) := by rw [←pow_add];congr 1;omega
  have low : 2^(3*k)=2*2^(3*k-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
  have top : exit t+5=2*(2270108+3^16*t) := by unfold exit;ring
  unfold test
  rw [split]
  constructor
  · intro h
    have thin := h.of_dvd (dvd_mul_right (2^(3*k-1)) (2^(H+1)))
    have div := Nat.modEq_zero_iff_dvd.mp
      (thin.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)))
    have unit := ((by decide : Nat.Coprime 2 3).pow_left (3*k-1)).pow_right (2*k+2)
    obtain ⟨u,eq⟩ := unit.dvd_of_dvd_mul_left div
    have src : exit t+5=2^(3*k)*u := by rw [top,eq,low,Nat.mul_assoc]
    rw [eq,Nat.mul_left_comm (3^_)] at h
    exact ⟨u,(open_iff hi src depth).mp
      (Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos _).ne' h)⟩
  rintro ⟨u,q,c,odd⟩
  have base := c.src
  rw [top,low,Nat.mul_assoc] at base
  have eq := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) base
  rw [eq,Nat.mul_left_comm (3^_)]
  exact ((open_iff hi c.src depth).mpr ⟨q,c,odd⟩).mul_left' _

theorem same (hit : test k H r) : test k H t ↔ t ≡ r [MOD 2^(3*k+H)] := by
  have unit : Nat.Coprime (2^(3*k+H)) (3^(2*k+2)*3^16) :=
    (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _).mul_right
      ((by decide : Nat.Coprime 2 3).pow_left _ |>.pow_right _)
  constructor
  · intro yes
    have eq := Nat.ModEq.trans yes (Nat.ModEq.symm hit)
    rw [Nat.mul_add,Nat.mul_add (3^_) 2270108 (3^16*r),←Nat.mul_assoc,←Nat.mul_assoc] at eq
    exact (eq.add_left_cancel' _).cancel_left_of_coprime unit
  intro eq
  exact (((eq.mul_left (3^16)).add_left 2270108).mul_left _).trans hit

theorem unique (k H : ℕ) : ∃! r, r<2^(3*k+H) ∧ test k H r := by
  have unit : Nat.Coprime (2^(3*k+H)) (3^(2*k+2)*3^16) :=
    (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _).mul_right
      ((by decide : Nat.Coprime 2 3).pow_left _ |>.pow_right _)
  obtain ⟨v,h⟩ := affine unit (Nat.two_pow_pos _) (by positivity)
    (3^(2*k+2)*2270108) (2^(3*k-1)*(2^H+5))
  have yes : test k H v := by unfold test;rw [Nat.mul_add,←Nat.mul_assoc,Nat.add_comm (3^_*2270108)];exact h
  let M := 2^(3*k+H)
  have ok : test k H (v%M) := (same yes).mpr (Nat.mod_mod v M)
  have small := Nat.mod_lt v (Nat.two_pow_pos (3*k+H))
  exact ⟨v%M,⟨small,ok⟩,fun _ other => ((same ok).mp other.2).eq_of_lt_of_lt other.1 small⟩

end CollatzMarks.Climbs.Home
