import CollatzMarks.Side.Bound

/-! A path with at most one even shortcut either rises throughout
or has one last division preceded and followed by pure rises. -/
namespace CollatzMarks.Side
open Thin
open private count_le from CollatzMarks.Window
open private odds_next from CollatzMarks.Thin
variable {n t p x y r d b : ℕ}

theorem lone (lim : t≤odds t n+1) :
    ∃ d z, 2^d*((shortcut^[t]) n+1)=3^d*(z+1) ∧
      (z=n ∨ (n%2=0 ∧ z=n/2) ∨ z%3=1) := by
  induction t with
  | zero => exact ⟨0,n,by simp,.inl rfl⟩
  | succ t ih =>
    rw [odds_next,oddUpdate] at lim
    rw [Function.iterate_succ_apply']
    by_cases even : (shortcut^[t]) n%2=0
    · rw [if_pos even] at lim
      have cost : odds t n≤t := count_le ..
      refine ⟨0,(shortcut^[t]) n/2,by rw [shortcut,if_pos even];simp,?_⟩
      have eq := straight (by omega : odds t n=t)
      cases t with
      | zero => exact .inr (.inl ⟨even,rfl⟩)
      | succ t =>
        have tri : 3∣3^(t+1)*(n+1) := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
        rw [←eq] at tri
        have := ((by decide : Nat.Coprime 3 2).pow_right (t+1)).dvd_of_dvd_mul_left tri
        exact .inr (.inr (by omega))
    obtain ⟨d,z,eq,good⟩ := ih (by rw [if_neg even] at lim;omega)
    refine ⟨d+1,z,?_,good⟩
    rw [pow_succ 2,Nat.mul_assoc,show 2*(shortcut ((shortcut^[t]) n)+1)=
      3*((shortcut^[t]) n+1) by rw [shortcut,if_neg even];omega,
      Nat.mul_left_comm,eq,pow_succ',Nat.mul_assoc]

theorem last_rise (scale : 3*(2^r*(y+1))=3^r*(x+1)) (tag : x%9=2)
    (z : ℕ) (eq : 2^d*(y+1)=3^d*(z+1)) :
    z%3≠1 ∧ (z%3=2 → x+1≤2*(z+1)) := by
  let u := (x+1)/3
  have src : x+1=3*u := by unfold u;omega
  have rem : u%3=1 := by unfold u;omega
  have bal : 2^r*(y+1)=3^r*u := by
    rw [src,Nat.mul_left_comm (3^r)] at scale
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<3) scale
  have le : d≤r := by
    by_contra! big
    obtain ⟨h,e⟩ := Nat.exists_eq_add_of_le big.le
    have hpos : 0<h := by omega
    rw [e,pow_add,pow_add,Nat.mul_comm (2^r),Nat.mul_assoc,bal,
      Nat.mul_left_comm (2^h),Nat.mul_assoc] at eq
    have cut := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^r) eq
    have div : 3∣2^h*u := cut.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ hpos.ne') _
    have := ((by decide : Nat.Coprime 3 2).pow_right h).dvd_of_dvd_mul_left div
    omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,pow_add,Nat.mul_comm (2^d),Nat.mul_assoc,eq,Nat.mul_left_comm (2^v),
    Nat.mul_assoc] at bal
  have cut := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^d) bal
  cases v with
  | zero => simp only [pow_zero,one_mul] at cut;omega
  | succ v =>
    rw [pow_succ',pow_succ',Nat.mul_assoc,Nat.mul_assoc] at cut
    have div : 3∣2^(v+1)*(z+1) := by
      rw [pow_succ',Nat.mul_assoc,cut]
      exact dvd_mul_right ..
    have := ((by decide : Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left div
    refine ⟨by omega,fun _ => ?_⟩
    rw [src]
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos v)
    rw [Nat.mul_left_comm (2^v) 2,cut,Nat.mul_left_comm (2^v) 3]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))

end CollatzMarks.Side
