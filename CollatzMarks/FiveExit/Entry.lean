import CollatzMarks.FiveExit.Cost

/-! At the indicated depth of the reverse search the denominator is integral.
One exceptional cycle leads back to a known earlier contact.
The finite test keeps that case separate from the estimate. -/
namespace CollatzMarks.FiveExit
open Thin
open private profile_shift profile_end from CollatzMarks.Window
variable {l y u v h a q : ℕ}

def credit (l : ℕ) := if l=8 then 466 else if l=9 then 233 else if l=10 then 160 else 216
def Allowed (l : ℕ) := l=4 ∨ l=6 ∨ l=9 ∨ l=8 ∨ l=10

def Good (l u y a h : ℕ) :=
  cost u y≠0 ∧ 144^a*cost u y≤credit l*2^h*49^a

instance : Decidable (Good l u y a h) := by unfold Good;infer_instance

private def test (l r : ℕ) :=
  let (a,z) := shortcutProfile l r
  let b := 115*2^l*z-71
  let g := b/3^a
  decide ((z=0 ∧ a=0 ∧ r=0) ∨
    (0<z ∧ (3^a∣b → Good l g r a l ∨ (a=1 ∧ g=115*r+283))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private theorem checked :
    ∀ l∈[4,6,9,8,10], ∀ r∈List.range (2^l), test l r=true := by decide +kernel

theorem cost_shift (u y k : ℕ) : cost (u+115*k) (y+k)=cost u y := by
  unfold cost
  rw [Nat.mul_add]
  by_cases low : u≤115*y
  · rw [if_pos low,if_pos (by omega : u+115*k≤115*y+115*k),Nat.add_sub_add_right]
  rw [if_neg low,if_neg (by omega : ¬u+115*k≤115*y+115*k),Nat.add_sub_add_right]

private theorem apply_test {r z : ℕ} (ok : Allowed l) (small : r<2^l) (prof : shortcutProfile l r=(a,z))
    (eq : 115*2^l*(3^a*q+z)=3^a*u+71) :
    Good l u (2^l*q+r) a l ∨ (a=1 ∧ u=115*(2^l*q+r)+283) := by
  have check := checked l (by simpa [Allowed] using ok) _ (List.mem_range.mpr small)
  unfold test at check
  rw [prof] at check
  simp only [decide_eq_true_eq] at check
  rcases check with ⟨rfl,rfl,rfl⟩|⟨pos,rule⟩
  · left
    have neg : 115*(2^l*q+0)-u=71 := by
      rw [pow_zero,one_mul,one_mul,add_zero] at eq
      rw [add_zero,←Nat.mul_assoc,eq];omega
    rw [Good,cost,if_pos (by omega),neg]
    rcases ok with rfl|rfl|rfl|rfl|rfl <;> decide
  let B := 115*2^l*z-71
  have add : 3^a*(115*(2^l*q))+B=3^a*u := by
    rw [show 3^a*(115*(2^l*q))=115*2^l*(3^a*q) by ring]
    rw [Nat.mul_add (115*2^l)] at eq
    have : 115≤115*2^l*z := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l)).trans
      (Nat.le_mul_of_pos_right _ pos)
    unfold B;omega
  have div : 3^a∣B := (Nat.dvd_add_right (dvd_mul_right (3^a) _)).mp
    (by rw [add];exact dvd_mul_right ..)
  have read := rule div
  let g := B/3^a
  have actual : u=g+115*(2^l*q) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^a)
    rw [Nat.mul_add,Nat.mul_div_cancel' div,←add,Nat.add_comm]
  change Good l g r a l ∨ a=1 ∧ g=115*r+283 at read
  rcases read with yes|⟨one,back⟩
  · left
    rw [actual,Nat.add_comm (2^l*q),Good,cost_shift]
    exact yes
  exact .inr ⟨one,by omega⟩

theorem entry (ok : Allowed l) (eq : 115*2^l*((shortcut^[l]) y)=3^(odds l y)*u+71) :
    Good l u y (odds l y) l ∨ (odds l y=1 ∧ u=115*y+283) := by
  obtain ⟨a,z,prof⟩ : ∃ a z, shortcutProfile l (y%2^l)=(a,z) :=
    ⟨_,_,rfl⟩
  have base : 2^l*(y/2^l)+y%2^l=y := Nat.div_add_mod ..
  have desc : shortcutProfile l y=(a,3^a*(y/2^l)+z) := by
    conv_lhs => rw [←base]
    rw [profile_shift,prof]
  rw [←profile_end,odds,desc] at eq
  rw [odds,desc]
  have h := apply_test ok (Nat.mod_lt y (Nat.two_pow_pos l)) prof
    (q:=y/2^l) (u:=u) eq
  rwa [base] at h

end CollatzMarks.FiveExit
