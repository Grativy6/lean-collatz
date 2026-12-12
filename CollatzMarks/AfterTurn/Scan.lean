import CollatzMarks.AfterTurn.Near

/-! Lift the double-exit test from the first rise to any later
odd state at most twice the proposed minimum. -/
namespace CollatzMarks.AfterTurn
open ExitBudget IntervalMap

/-- Return true only on seeing the two even inputs. Exhaustion
before the second bit remains uninformative. -/
def double : ℕ → ℕ → Bool
  | 0,_ => false
  | b+1,z => if z%2=0 then b != 0 && z%4 == 0 else double b (shortcut z)

private theorem caught {b z q : ℕ} (ok : double b z=true) :
    ∃ r, 2^r∣2^b*q+z+1 ∧ endValue (2^b*q+z) r%4=0 := by
  induction b generalizing z q with
  | zero => simp [double] at ok
  | succ b ih =>
    rw [double] at ok
    by_cases even : z%2=0
    · simp only [if_pos even,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
      have div : 4∣2^(b+1)*q := dvd_mul_of_dvd_left
        (pow_dvd_pow 2 (by omega : 2≤b+1)) q
      refine ⟨0,by simp,?_⟩
      change (2^(b+1)*q+z)%4=0
      omega
    rw [if_neg even] at ok
    let x := 2^(b+1)*q+z
    have odd : x%2≠0 := by unfold x;rw [pow_succ',Nat.mul_assoc];omega
    have next : shortcut x=2^b*(shortcutGain z*q)+shortcut z := by
      unfold x;rw [pow_succ',shortcut_affine];ring
    obtain ⟨r,run,side⟩ := ih (q:=shortcutGain z*q) ok
    rw [←next] at run side
    have two : 2*(shortcut x+1)=3*(x+1) := by rw [shortcut,if_neg odd];omega
    have div : 2^(r+1)∣x+1 := by
      apply ((by decide : Nat.Coprime 2 3).pow_left _).dvd_of_dvd_mul_left
      rw [←two,pow_succ']
      exact Nat.mul_dvd_mul_left _ run
    refine ⟨r+1,div,?_⟩
    have pair : (collatzStep^[2]) x=shortcut x := by
      simpa only [oddUpdate,if_neg odd] using ordinary_shortcut x
    change endValue x (r+1)%4=0
    rw [endValue,Nat.mul_succ,Function.iterate_add_apply,pair]
    exact side

/-- At depth t the current affine state is 2^b * g * q + z.
The original is A*q+r. A true result excludes the entire cylinder. -/
def scan (A r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | b+1,g,z =>
    (z%2 == 1 && z ≤ 2*r && 2^(b+1)*g ≤ 2*A && double (b+1) z) ||
      scan A r b (shortcutGain z*g) (shortcut z)

variable {A r k q b g z : ℕ}

theorem scan_sound (bad : Minimum k) (start : k=A*q+r)
    (meet : Meet k (2^b*(g*q)+z)) (pos : 0<2^b*(g*q)+z) :
    scan A r b g z=false := by
  induction b generalizing g z with
  | zero => rfl
  | succ b ih =>
    let x := 2^(b+1)*(g*q)+z
    have next : shortcut x=2^b*(shortcutGain z*g*q)+shortcut z := by
      unfold x;rw [pow_succ',shortcut_affine];ring
    obtain ⟨t,hit⟩ := visits_shortcut x
    have link : Meet x (2^b*(shortcutGain z*g*q)+shortcut z) := ⟨t,0,hit.trans next⟩
    have positive : 0<2^b*(shortcutGain z*g*q)+shortcut z :=
      (hit.trans next) ▸ iter_pos pos t
    rw [scan,ih (meet.trans link) positive,Bool.or_false]
    by_contra! yes
    simp only [Bool.not_eq_false,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
    obtain ⟨⟨⟨odd,lo⟩,hi⟩,exit⟩ := yes
    obtain ⟨d,run,side⟩ := caught (q:=g*q) exit
    have long : 0<d := by
      by_contra! no
      have eq : d=0 := by omega
      rw [eq] at side
      change (2^(b+1)*(g*q)+z)%4=0 at side
      rw [pow_succ',Nat.mul_assoc] at side;omega
    have above := close_bound bad pos meet ⟨d,long,run,side⟩
    have lim := Nat.mul_le_mul_right q hi
    rw [Nat.mul_assoc,Nat.mul_assoc 2 A] at lim
    rw [start,Nat.mul_add] at above
    omega

def kept (b : ℕ) := (bits b).filter (fun r => !scan (2^b) r b 1 r)

theorem survives (bad : Minimum k) (b : ℕ) : k%2^b∈kept b := by
  have eq : k=2^b*(k/2^b)+k%2^b := (Nat.div_add_mod _ _).symm
  have yes : scan (2^b) (k%2^b) b 1 (k%2^b)=false := by
    apply scan_sound bad eq
    · rw [one_mul,←eq];exact ⟨0,0,rfl⟩
    rw [one_mul,←eq];exact bad.pos
  rw [kept,List.mem_filter]
  exact ⟨bad.bits b,by rw [yes];rfl⟩

end CollatzMarks.AfterTurn
