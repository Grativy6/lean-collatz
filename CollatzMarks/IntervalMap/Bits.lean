import CollatzMarks.IntervalMap.Pair

/-! Read only enough binary digits to certify a drop or determine
the turn after the first run. Both tests concern the supplied start. -/
namespace CollatzMarks.IntervalMap
open ExitBudget

variable {k b r : ℕ}

/-- A profile at this residue is shared by every high part q.
A falling line below the diagonal at the verified floor stays below. -/
def high (b r : ℕ) : Bool :=
  let p := shortcutProfile b r
  let q := 4478976 / 2^b
  decide (2^b ≤ 3^p.1 ∨ 2^b*q+r ≤ 3^p.1*q+p.2)

/-- With b+2 bits, the b-rise is known exactly when k+1 is 2^b
times an odd number. The residue of that odd part decides the turn. -/
def turnOK (b r : ℕ) : Bool :=
  let d := b-2
  let u := (r+1)/2^d
  decide (b<4 ∨ (r+1)%2^d≠0 ∨ u%2=0 ∨ (3^d*u)%4=3)

theorem Minimum.high (bad : Minimum k) (b : ℕ) : high b (k%2^b)=true := by
  let a := k/2^b
  let r := k%2^b
  let q := 4478976/2^b
  let p := shortcutProfile b r
  have le : q≤a := Nat.div_le_div_right bad.large.le
  have base : 2^b*a+r=k := Nat.div_add_mod k _
  have hit := ordinary_profile b a r
  rw [base] at hit
  have low : k≤3^p.1*a+p.2 := bad.floor (hit ▸ iter_pos bad.pos _) ⟨_,0,hit⟩
  rw [IntervalMap.high,decide_eq_true_eq]
  change 2^b ≤ 3^p.1 ∨ 2^b*q+r ≤ 3^p.1*q+p.2
  by_cases no : 2^b≤3^p.1
  · exact .inl no
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
  rw [hd,Nat.mul_add] at low base
  have := Nat.mul_le_mul_right d (le_of_not_ge no)
  exact .inr (by omega)

theorem Minimum.cut (bad : Minimum k) (b : ℕ) : turnOK b (k%2^b)=true := by
  let d := b-2
  let r := k%2^b
  let u := (r+1)/2^d
  rw [turnOK,decide_eq_true_eq]
  change b<4 ∨ (r+1)%2^d≠0 ∨ u%2=0 ∨ (3^d*u)%4=3
  by_contra! block
  obtain ⟨le,div,odd,wrong⟩ := block
  have factor : r+1=2^d*u := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero div)).symm
  let v := u+4*(k/2^b)
  have start : k+1=2^d*v := by
    rw [show 2^d*v=2^d*u+2^d*4*(k/2^b) by unfold v;ring,←factor,
      show 2^d*4=2^b by rw [show 4=(2:ℕ)^2 by decide,←pow_add,show d+2=b by unfold d;omega]]
    have h : r+2^b*(k/2^b)=k := Nat.mod_add_div k _
    omega
  have out : endValue k d%4=0 := by
    have eq := end_eq start
    have o := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow (n:=d) |>.mul
      (Nat.odd_iff.mpr (by omega : u%2=1)))
    unfold v at eq
    rw [Nat.mul_add,Nat.mul_left_comm (3^d) 4] at eq
    omega
  obtain ⟨sm,unit,hit,_⟩ := pair_clock (by unfold d;omega) start out
  exact sm.not_ge (bad.floor (by omega) ⟨_,_,hit.symm⟩)

def bits : ℕ → List ℕ
  | 0 => [0]
  | b+1 => ((bits b).flatMap fun r => [r,r+2^b]).filter
      (fun x => high (b+1) x && turnOK (b+1) x)

theorem Minimum.bits (bad : Minimum k) (b : ℕ) : k%2^b∈IntervalMap.bits b := by
  induction b with
  | zero => simp [IntervalMap.bits,Nat.mod_one]
  | succ b ih =>
    rw [IntervalMap.bits,List.mem_filter]
    refine ⟨List.mem_flatMap.mpr ⟨_,ih,?_⟩,by rw [bad.high,bad.cut];rfl⟩
    have eq : k%2^(b+1)%2^b=k%2^b := Nat.mod_mod_of_dvd k (pow_dvd_pow _ (by omega))
    have lt := Nat.mod_lt k (Nat.two_pow_pos (b+1))
    rw [pow_succ] at lt eq ⊢
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    generalize k%(2^b*2)=v at *
    by_cases small : v<2^b
    · left; rwa [Nat.mod_eq_of_lt small] at eq
    right
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at eq
    omega

end CollatzMarks.IntervalMap
