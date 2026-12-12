import CollatzMarks.ExitBudget.Toll

/-! The side entrance is unavailable after rise 17 on the entire line.
Only the next three rises require their own residue calculations. -/
namespace CollatzMarks.ExitBudget
open Reverse Mirror Mirror.Seventeen
open private ratio from CollatzMarks.Mirror.Charge

variable {p t r w j y a : ℕ}

private theorem cap (large : 2^60<w) (small : p<w) (high : r≤20)
    (rise : 2^r*(y+1)=3^r*(w+1))
    (go : (collatzStep^[t]) p=4*y) (budget : oddMoves p t≤r+37) :
    t≤2*oddMoves p t+19 := by
  let k := oddMoves p t
  have lo : 2^60<y := by
    have cmp := Nat.mul_le_mul_right (w+1) (Nat.pow_le_pow_left (by decide : 2≤3) r)
    rw [←rise] at cmp
    have := Nat.le_of_mul_le_mul_left cmp (Nat.two_pow_pos r)
    omega
  let z := 4*y-2*2^k
  have room : 7*(y+1)≤2*z := by
    have le : 2^k≤2^57 := Nat.pow_le_pow_right (by decide) (by unfold k;omega)
    unfold z
    norm_num at le lo
    omega
  have strict : 3^(r+37)*p<2^(r+37+20)*z := by
    calc
      _ < 3^(r+37)*(w+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = 3^37*(2^r*(y+1)) := by rw [rise,pow_add];ring
      _ ≤ 2^56*7*(2^r*(y+1)) :=
        Nat.mul_le_mul_right _ (by decide : 3^37≤2^56*7)
      _ = 2^56*2^r*(7*(y+1)) := by ring
      _ ≤ 2^56*2^r*(2*z) := Nat.mul_le_mul_left _ room
      _ = _ := by rw [show r+37+20=r+57 by omega,pow_add 2 r];ring
  have short : 3^k*p<2^(k+20)*z := by
    apply Nat.lt_of_mul_lt_mul_right (a:=2^(r+37))
    calc
      _ = 3^k*2^(r+37)*p := by ring
      _ ≤ 2^k*3^(r+37)*p := Nat.mul_le_mul_right _ (ratio budget)
      _ < 2^k*(2^(r+37+20)*z) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left strict (by positivity)
      _ = _ := by rw [pow_add 2 (r+37) 20,pow_add 2 k 20];ring
  apply Alternates.early go rfl
  change 6^k*p<2^(2*k+19+1)*z
  convert Nat.mul_lt_mul_of_pos_left short (Nat.two_pow_pos k) using 1
  · rw [show (6:ℕ)=2*3 by decide,mul_pow];ring
  · rw [←Nat.mul_assoc,←pow_add,show k+(k+20)=2*k+19+1 by omega]

private theorem residue {c : ℕ} (base : w+1=2^a*quotient j)
    (rise : 2^r*(y+1)=3^r*(w+1))
    (code : 3^r*(2^a*172282403051149)*2 ≡ 2^r*(c+2) [MOD 3^24]) :
    4*y ≡ 2*c [MOD 2*3^24] := by
  have start : w+1 ≡ 2^a*172282403051149 [MOD 3^24] := by
    rw [base,quotient,Nat.mul_add]
    exact Nat.add_modEq_left_iff.mpr
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow 3 (by decide : 24≤31)) _) _)
  have h : 2^r*(2*y+2) ≡ 2^r*(c+2) [MOD 3^24] := by
    rw [show 2^r*(2*y+2)=2^r*(y+1)*2 by ring,rise]
    exact ((start.mul_left _).mul_right _).trans code
  have same := Nat.ModEq.add_right_cancel' 2 (h.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left _).pow_right _).gcd_eq_one)
  rw [show 4*y=2*(2*y) by ring]
  exact same.mul_left' 2

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

private theorem exhausted (starts : a=17 ∨ a=18) (base : w+1=2^a*quotient j)
    (lo : a<r) (hi : r≤20) (rise : 2^r*(y+1)=3^r*(w+1)) :
    ∃ c, 4*y ≡ c [MOD 2*3^24] ∧ possible 67 c 24=false := by
  rcases starts with rfl|rfl
  · interval_cases r
    · exact ⟨_,residue (c:=1549681954) base rise (by decide +kernel),by decide +kernel⟩
    · exact ⟨_,residue (c:=2324522932) base rise (by decide +kernel),by decide +kernel⟩
    exact ⟨_,residue (c:=3486784399) base rise (by decide +kernel),by decide +kernel⟩
  interval_cases r
  · exact ⟨_,residue (c:=4649045866) base rise (by decide +kernel),by decide +kernel⟩
  exact ⟨_,residue (c:=6973568800) base rise (by decide +kernel),by decide +kernel⟩

/-- The two possible original scales correspond to w and its lift 2w+1.
Keep the comparison to the actual original when using the lifted line. -/
theorem no_side (starts : a=17 ∨ a=18) (base : w+1=2^a*quotient j)
    (lo : a<r) (long : 2^r∣w+1)
    (small : p<w) (go : (collatzStep^[t]) p=4*(collatzStep^[2*r]) w) :
    r+38≤oddMoves p t := by
  have late : 18≤r := by omega
  have large : 2^60<w := by
    rcases starts with rfl|rfl <;> norm_num [quotient] at base ⊢ <;> omega
  by_cases far : 21≤r
  · exact later far long small go
  by_contra! cheap
  have hi : r≤20 := by omega
  have enough : 24≤oddMoves p t := by
    by_contra! low
    have hit := charges (s:=5) (by omega) long small go (by omega)
    have := prices18.1.2.2 5 (shorten (by decide) late hit)
    omega
  have upper := cap large small hi (row long) go (by omega)
  obtain ⟨i,b,parts,odd,ct⟩ := odd_suffix (by decide : 0<24) enough
  rw [parts,Nat.add_comm,Function.iterate_add_apply] at go
  rw [parts,oddMoves_add,ct] at upper
  have dur := Alternates.spacing_end odd (rfl : oddMoves p i=oddMoves p i)
  obtain ⟨c,eq,blocked⟩ := exhausted starts base lo hi (row long)
  rw [←go] at eq
  have yes := passes (by omega : b≤67) ct eq
  rw [blocked] at yes
  contradiction

end CollatzMarks.ExitBudget
