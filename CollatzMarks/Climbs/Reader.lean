import CollatzMarks.Climbs.Compress

/-! The small reader depends on H alone. Each candidate b has a
unique input residue mod 2^(H+1). Applying the shortcut only to
that residue suffices, even when the actual climb is enormous. -/
namespace CollatzMarks.Climbs
open private profile_shift from CollatzMarks.Window
variable {H b y s u R : ℕ}

def inverse (H : ℕ) := (2*4^H+1)/3
def seed (H b : ℕ) := (2^H+15)*inverse H^b%2^(H+1)

def accepts (H b : ℕ) : Bool :=
  let x := seed H b
  let (a,z) := shortcutProfile H (x/2)
  decide (a=b ∧ 2^(H+1)*z+15=3^b*x+2^H)

def choices (H : ℕ) := (List.range (H+1)).filter (accepts H)

theorem inverse_spec (H : ℕ) : 3*inverse H ≡ 1 [MOD 2^(H+1)] := by
  have rem := (by decide : (4:ℕ) ≡ 1 [MOD 3]).pow H
  rw [one_pow] at rem
  change 4^H%3=1 at rem
  have eq : 3*inverse H=2*4^H+1 := Nat.mul_div_cancel' (by omega : 3∣2*4^H+1)
  rw [eq,Nat.add_comm (2*_) 1]
  apply Nat.add_modEq_left_iff.mpr
  rw [show 4=2^2 by decide,←pow_mul,←pow_succ']
  exact pow_dvd_pow 2 (by omega)

theorem seed_spec (par : y%6=4) (line : 2^H*y+15=3^R*u+2^H) (bill : s+b=R) :
    3^s*u%2^(H+1)=seed H b := by
  have pre : 3^b*(3^s*u) ≡ 2^H+15 [MOD 2^(H+1)] := by
    have eq : 3^b*(3^s*u)=(2^H+15)+2^(H+1)*(y/2-1) := by
      rw [←Nat.mul_assoc,←pow_add,Nat.add_comm b,bill,pow_succ]
      have rel := congrArg (fun j => 2^H*j) (show y=2+2*(y/2-1) by omega)
      rw [Nat.mul_add,←Nat.mul_assoc] at rel
      omega
    rw [eq]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)
  have right : 3^s*u ≡ (2^H+15)*inverse H^b [MOD 2^(H+1)] := by
    have f := ((inverse_spec H).pow b).mul_right (3^s*u)
    rw [mul_pow,one_pow,one_mul,Nat.mul_right_comm] at f
    exact f.symm.trans (pre.mul_right _)
  exact right

theorem accepts_iff (odd : u%2=1) (par : y%6=4)
    (line : 2^H*y+15=3^R*u+2^H) (bill : s+b=R) :
    accepts H b=true ↔ Last u s y H b := by
  rw [last_iff odd par]
  let v := seed H b
  let q := 3^s*u/2^(H+1)
  have eq : 3^s*u=2^(H+1)*q+v := by
    unfold q v
    rw [←seed_spec par line bill,Nat.div_add_mod]
  have part : 3^s*u/2=2^H*q+v/2 := by
    rw [eq,pow_succ,Nat.mul_right_comm]
    omega
  obtain ⟨a,z,prof⟩ : ∃ a z, shortcutProfile H (v/2)=(a,z) := ⟨_,_,rfl⟩
  have shift : 2^(H+1)*(y/2)+15=2^(H+1)*(3^b*q)+(3^b*v+2^H) := by
    rw [pow_succ,Nat.mul_assoc,show 2*(y/2)=y by omega,line,
      show 3^R*u=3^b*(3^s*u) by rw [←Nat.mul_assoc,←pow_add,Nat.add_comm b,bill],eq]
    ring
  rw [accepts,part,profile_shift,prof]
  simp only [show seed H b=v from rfl,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,small⟩
    refine ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (H+1)) ?_⟩
    rw [Nat.mul_add];omega
  rintro ⟨rfl,go⟩
  rw [←go,Nat.mul_add] at shift
  exact ⟨rfl,by omega⟩

theorem member : b∈choices H ↔ b≤H ∧ accepts H b=true := by
  rw [choices,List.mem_filter,List.mem_range,Nat.lt_succ_iff]

end CollatzMarks.Climbs
