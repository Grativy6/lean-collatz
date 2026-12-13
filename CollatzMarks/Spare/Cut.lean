import CollatzMarks.Spare.Growth

/-! At the final cut the surviving difference can have either
sign. A deficit of exactly one would spoil the backward lift. -/
namespace CollatzMarks.Spare
open Mirror hiding count_le
open Reverse ExitBudget Thin Incoming AfterTurn
open private count_le from CollatzMarks.Window
variable {i t a b x y z A : ℕ}

theorem gap (live : 0 < i) (seed : Seed i (i+b) a)
    (sum : x+a=2^b*(A+1)) (ct : oddMoves x (2*i+b)=i) :
    a<2^b ∨ 2^b+2≤a := by
  by_cases low : a<2^b
  · exact .inl low
  right
  have small := short_seed seed (by omega)
  have large := seed.1
  have odd := seed.2.1
  have ne : a≠2^b := by
    intro eq
    by_cases empty : b=0
    · rw [empty] at eq;omega
    have := dvd_pow_self 2 empty;omega
  by_contra! close
  have one : a=2^b+1 := by omega
  have short : b ≤ i := by
    by_contra! long
    rw [Nat.mul_succ] at sum
    have run : 2^(i+1)∣x+1 :=
      (pow_dvd_pow 2 long).trans (show 2^b∣x+1 from ⟨A,by omega⟩)
    obtain ⟨u,split⟩ := Nat.exists_eq_add_of_le (show 2*(i+1)≤2*i+b by omega)
    rw [split,oddMoves_add,rise_count run] at ct
    omega
  have exclude : ∀ j ∈ List.range 5, ∀ k ∈ List.range (j+1),
      j≠0 → ¬Seed j (j+k) (2^k+1) := by decide +kernel
  exact exclude i (List.mem_range.mpr (by omega)) b (List.mem_range.mpr (by omega))
    (by omega) (by rwa [←one])

theorem cut (live : 0 < i) (odd : x%2=1)
    (rise : y+1=3^i*z) (scale : 2^i*(4*z)=A+1)
    (go : (collatzStep^[t]) x=4*y) (ct : oddMoves x t=i) :
    ∃ b a, t=2*i+b ∧ Seed i (i+b) a ∧ x+a=2^b*(A+1) ∧
      (a<2^b ∨ 2^b+2≤a) := by
  have mult : 3∣y+1 := by rw [rise];exact dvd_mul_of_dvd_left (dvd_pow_self _ live.ne') _
  obtain ⟨q,dur,_⟩ := finish (by omega : (4*y)%3≠1) go
  have cost := (profile_bill q x).1
  unfold odds at cost
  rw [dur,ct] at cost
  have room := count_le q x
  obtain ⟨b,eq⟩ := Nat.exists_eq_add_of_le (show i≤q by omega)
  obtain ⟨a,lo,arrive,bill,add⟩ := (opposite rise).mp ⟨go,ct⟩
  have len : t=2*i+b := by omega
  have total : x+a=2^b*(A+1) := by
    rw [add,←scale,show t-i=b+i by omega,pow_add,mul_assoc]
  have ap : a%2=1 := by
    have := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 2∣4) z) (2^(t-i))
    omega
  have h : Seed i (i+b) a := by
    rw [Seed,show i+(i+b)=t by omega]
    exact ⟨lo,ap,arrive,bill⟩
  exact ⟨b,a,len,h,total,gap live h total (by rwa [←len])⟩

end CollatzMarks.Spare
