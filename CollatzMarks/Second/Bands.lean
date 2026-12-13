import CollatzMarks.Second.Sieve

/-! On the q=1 sequence, a further log-log allowance still
misses step 94 on most depths in a long binary block. -/
namespace CollatzMarks.Second.Line
open Finset
variable {d m H : ℕ}

def allowance (n : ℕ) := Nat.log 3 n + Nat.log 2 (Nat.log 3 n)

def band (m : ℕ) := Ico (2^m) (2^(m+1))

theorem length (m : ℕ) : (band m).card=2^m := by
  rw [band,Nat.card_Ico,pow_succ']
  omega

open Classical
noncomputable def exceptions (m : ℕ) : Finset ℕ :=
  (band m).filter fun d => Visit (start d 1) (allowance (start d 1)) 94

theorem beyond (inside : d∈band m) (out : d∉exceptions m) :
    Visit (start d 1) (allowance (start d 1)) H ↔ 95≤H :=
  threshold (fun h => out (mem_filter.mpr ⟨inside,h⟩)) (now ..)

theorem band_price (lo : 5≤m) (inside : d∈band m) :
    allowance (start d 1)≤d+(m+38) := by
  obtain ⟨_,high⟩ := mem_Ico.mp inside
  have big : 64≤2^(m+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 6≤m+1)
  have lim : d+37<2^(m+2) := by rw [pow_succ' 2 (m+1)];omega
  have part := Nat.log_lt_of_lt_pow (by omega : d+37≠0) lim
  rw [allowance,log_value]
  omega

theorem sparse (lo : 5≤m) : (exceptions m).card≤15*3^(m+38)/2^(m+38) := by
  obtain ⟨s,bound,eq⟩ := finite_exception (m+38)
  refine le_trans (card_le_card ?_) bound
  intro d hd
  obtain ⟨inside,hit⟩ := mem_filter.mp hd
  exact (eq d).mpr ⟨1,expand hit (band_price lo inside)⟩

private theorem numeric (lo : 100≤m) :
    40000*(15*3^(m+38))<2^m*2^(m+38) := by
  induction m,lo using Nat.le_induction with
  | base => decide +kernel
  | succ m _ ih =>
    rw [show m+1+38=m+38+1 by omega,pow_succ 3 (m+38),pow_succ 2 m,pow_succ 2 (m+38)]
    rw [←Nat.mul_assoc 15,←Nat.mul_assoc 40000,
      show 2^m*2*(2^(m+38)*2)=(2^m*2^(m+38))*4 from
        (show ∀ a b : ℕ, a*2*(b*2)=a*b*4 by intros;ring) _ _]
    exact (Nat.mul_lt_mul_of_pos_right ih (by decide : 0<3)).trans_le
      (Nat.mul_le_mul_left _ (by decide))

theorem less_than_one_in_forty_thousand (lo : 100≤m) :
    40000*(exceptions m).card<(band m).card := by
  rw [length]
  have h := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp (sparse (by omega : 5≤m))
  apply Nat.lt_of_mul_lt_mul_right (a:=2^(m+38))
  rw [Nat.mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h) (numeric lo)

end CollatzMarks.Second.Line
