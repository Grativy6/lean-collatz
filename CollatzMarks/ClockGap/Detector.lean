import CollatzMarks.ClockGap.Outside

/-! An exact test using only the difference between a target
scaled by the remaining halvings and an input scaled by the
remaining odd updates. The final odd move is unpaired. -/
namespace CollatzMarks.ClockGap
open Thin
variable {j a z x v : ℕ}

def scan : ℕ → ℕ → ℕ → Bool
  | 0,a,z => a==0 && z==1
  | j+1,a,z =>
      if z=0 then false
      else if z%2=0 then scan j a (z/2)
      else if a=0 then false
      else scan j (a-1) ((z-3^a)/2)

def ends (x j a v : ℕ) := odds j x=a ∧ 3*((shortcut^[j]) x)+1=v

theorem positive (hit : ends x j a v) : 3^(a+1)*x<2^j*v := by
  obtain ⟨rfl,rfl⟩ := hit
  have h := below j x
  have b := Nat.pow_le_pow_left (by decide : 2≤3) (odds j x)
  rw [Nat.mul_succ] at h
  rw [pow_succ',Nat.mul_assoc,Nat.mul_succ,Nat.mul_left_comm (2^j)]
  have := Nat.two_pow_pos j;omega

theorem scan_zero (j a : ℕ) : scan j a 0=false := by
  cases j <;> simp [scan]

theorem exact (x j a v : ℕ) :
    scan j a (2^j*v-3^(a+1)*x)=true ↔ ends x j a v := by
  induction j generalizing x a with
  | zero =>
    simp only [scan,Bool.and_eq_true,beq_iff_eq,pow_zero,one_mul,ends,
      Function.iterate_zero_apply,show odds 0 x=0 by rfl]
    by_cases zero : a=0
    · subst a;omega
    exact iff_of_false (fun h => zero h.1) (fun h => zero h.1.symm)
  | succ j ih =>
    by_cases none : 2^(j+1)*v≤3^(a+1)*x
    · rw [Nat.sub_eq_zero_of_le none,scan_zero]
      exact iff_of_false (by decide) (fun h => none.not_gt (positive h))
    let d := 2^(j+1)*v-3^(a+1)*x
    have par : d%2=x%2 := by
      have h := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=a+1))
      have parity : (3^(a+1)*x)%2=x%2 := by rw [Nat.mul_mod,h];simp
      have dv : 2∣2^(j+1)*v := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      unfold d;omega
    have src : d+3^(a+1)*x=2*(2^j*v) := by
      unfold d;rw [Nat.sub_add_cancel (by omega),pow_succ',Nat.mul_assoc]
    have live : d≠0 := by unfold d;omega
    change scan (j+1) a d=true ↔ _
    rw [scan,if_neg live,par,ends,Function.iterate_succ_apply,
      show odds (j+1) x=odds j (shortcut x)+oddUpdate x by rfl,oddUpdate]
    by_cases even : x%2=0
    · have hx : x=2*shortcut x := by rw [shortcut,if_pos even];omega
      have twice := congrArg (fun y => 3^(a+1)*y) hx
      rw [Nat.mul_left_comm] at twice
      rw [if_pos even,if_pos even,Nat.add_zero,
        show d/2=2^j*v-3^(a+1)*shortcut x by omega,ih,ends]
    rw [if_neg even,if_neg even]
    cases a with
    | zero => simp
    | succ a =>
      have hx : 3*x+1=2*shortcut x := by rw [shortcut,if_neg even];omega
      have twice : 3^(a+1+1)*x+3^(a+1)=2*(3^(a+1)*shortcut x) := by
        rw [pow_succ 3 (a+1),Nat.mul_assoc,←Nat.mul_succ,Nat.succ_eq_add_one,hx,Nat.mul_left_comm]
      rw [if_neg (by omega : a+1≠0),Nat.add_sub_cancel,
        show (d-3^(a+1))/2=2^j*v-3^(a+1)*shortcut x by omega,ih,ends]
      simp

end CollatzMarks.ClockGap
