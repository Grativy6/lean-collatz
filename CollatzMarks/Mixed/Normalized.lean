import CollatzMarks.Mixed.OrdinaryGap

/-! Read the shifted odd core after d turns. The larger start has
d+4 initial odd shortcuts. A smaller input omits either two or four.
A matching slope and intercept certify all higher binary digits. -/
namespace CollatzMarks.Spectrum
open private count_le profile_end from CollatzMarks.Window

def row (bits k x : ℕ) := shortcutProfile bits (3^k*(x%2^bits)-1)

def ties (bits h x : ℕ) :=
  let a := row bits 4 x
  let b := row bits (4-h) x
  (b.1 == a.1+h && b.2 == a.2)

def gate (x : ℕ) :=
  x%4 == 3 && (ties 9 2 x || ties 14 2 x || ties 14 4 x)

variable {u d k x h t : ℕ}

theorem lifted (positive : 0<x%2^t) (k : ℕ) :
    (collatzStep^[t+(row t k x).1]) (3^k*x-1)=
      3^(row t k x).1*(3^k*(x/2^t))+(row t k x).2 := by
  have exactPart : 3^k*x=2^t*(3^k*(x/2^t))+3^k*(x%2^t) := by
    conv_lhs => rw [←Nat.div_add_mod x (2^t)]
    ring
  have ok : 1≤3^k*(x%2^t) := Nat.mul_pos (by positivity) positive
  rw [exactPart,Nat.add_sub_assoc ok]
  exact ordinary_profile ..

/-- The larger reading requires h fewer odd updates. Appending
ordinary steps to both readings preserves a common meeting. -/
theorem equal_at (positive : 0<x%2^t) (depth : t≤14) (le : h≤4)
    (ok : ties t h x=true) :
    (collatzStep^[28-h]) (3^4*x-1)=(collatzStep^[28]) (3^(4-h)*x-1) := by
  simp only [ties,Bool.and_eq_true,beq_iff_eq] at ok
  let a := row t 4 x
  let b := row t (4-h) x
  have add : b.1=a.1+h := ok.1
  have bound : b.1≤t := count_le _ _
  have base : (collatzStep^[t+a.1]) (3^4*x-1)=(collatzStep^[t+b.1]) (3^(4-h)*x-1) := by
    unfold a b
    rw [lifted positive,lifted positive,ok.1,ok.2]
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←pow_add,←pow_add]
    rw [show (row t 4 x).1+h+(4-h)=(row t 4 x).1+4 by omega]
  let j := 28-(t+b.1)
  conv_lhs => rw [show 28-h=j+(t+a.1) by unfold j;omega,Function.iterate_add_apply,base]
  conv_rhs => rw [show 28=j+(t+b.1) by unfold j;omega,Function.iterate_add_apply]

theorem legal (ok : gate x=true) :
    x%4=3 ∧ ∃ h, (h=2 ∨ h=4) ∧
    (collatzStep^[28-h]) (3^4*x-1)=(collatzStep^[28]) (3^(4-h)*x-1) := by
  simp only [gate,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  have small : 0<x%2^9 := by norm_num;omega
  have wide : 0<x%2^14 := by norm_num;omega
  refine ⟨ok.1,?_⟩
  rcases ok.2 with (a|a)|a
  · exact ⟨2,.inl rfl,equal_at small (by decide) (by decide) a⟩
  · exact ⟨2,.inl rfl,equal_at wide (by decide) (by decide) a⟩
  · exact ⟨4,.inr rfl,equal_at wide (by decide) (by decide) a⟩

theorem aligned (positive : 0<u) (ok : gate (3^d*u)=true) :
    let r := d+4
    let n := start u r
    exitValue u r%4=2 ∧
    ∃ h, (h=2 ∨ h=4) ∧ 0<n/2^h ∧ n/2^h<n ∧
      (collatzStep^[2*r+(28-h)]) n=(collatzStep^[2*(r-h)+28]) (n/2^h) := by
  obtain ⟨odd,h,test,hit⟩ := legal ok
  have v : 3^d*u≠1 := by omega
  have le : h≤4 := by omega
  have left := exit_eq positive (d+4)
  have right := exit_eq positive (d+4-h)
  rw [pow_add, Nat.mul_comm (3^d),Nat.mul_assoc] at left
  rw [show d+4-h=d+(4-h) by omega,pow_add, Nat.mul_comm (3^d),Nat.mul_assoc] at right
  have first : exitValue u (d+4)=3^4*(3^d*u)-1 := by omega
  have second : exitValue u (d+4-h)=3^(4-h)*(3^d*u)-1 := by rw [show d+4-h=d+(4-h) by omega];omega
  have pos : 0<start u (d+4-h) := by
    have tail := start_eq positive (d+4-h)
    by_cases zero : d+4-h=0
    · rw [zero,pow_zero,one_mul] at tail
      rw [show d=0 by omega,pow_zero,one_mul] at v
      rw [zero];omega
    obtain ⟨b,rise⟩ : ∃ b, d+4-h=b+1 := ⟨d+4-h-1,by omega⟩
    rw [rise,pow_succ',Nat.mul_assoc] at tail
    have base : 0<2^b*u := by positivity
    rw [rise];omega
  have away : start u (d+4-h)<start u (d+4) := by
    have a := start_eq positive (d+4-h)
    have b := start_eq positive (d+4)
    have p := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1<2) (show d+4-h<d+4 by omega)) positive
    omega
  have path (k : ℕ) : (collatzStep^[2*k]) (start u k)=exitValue u k := by
    have a := ExitBudget.end_eq (start_eq positive k)
    have b := exit_eq positive k
    unfold ExitBudget.endValue at a
    omega
  dsimp only
  refine ⟨by norm_num at left;omega,h,test,?_⟩
  have eq := drop_bits (k:=d+4-h) (r:=d+4) positive (by omega)
  rw [show d+4-(d+4-h)=h by omega] at eq
  rw [eq]
  refine ⟨pos,away,?_⟩
  conv_lhs => rw [Nat.add_comm,Function.iterate_add_apply,path,first]
  conv_rhs => rw [Nat.add_comm,Function.iterate_add_apply,path,second]
  exact hit

end CollatzMarks.Spectrum
