import CollatzMarks.LocalFloor.Mass

/-! A single bound loses the difference between 4 and 20
modulo 27. At 4 one can reach the observed value from a
checkpoint. At 20 one more inverse odd step makes the
checkpoint smaller than the observed value itself. -/
namespace CollatzMarks.LocalFloor
open Thin
variable {n x p h : ℕ}

theorem parent (par : p%2=1) (eq : 3*p+1=2^h*x) : Meet x p := by
  refine ⟨0,h+1,?_⟩
  rw [Function.iterate_zero_apply,Function.iterate_succ_apply,collatzStep,
    if_neg (by rw [Nat.even_iff];omega),eq,halve_pow]

private theorem bill (bad : ¬Resolved n) (hit : Meet n x) (live : 0<h)
    (rem : p%12=5) (eq : 3*p+1=2^h*x) : 3*(n+1)≤2^h*(x+1) := by
  have low : n≤p := le_of_not_gt fun lt =>
    bad (.inr ⟨_,lt,rem,hit.trans (parent (by omega) eq)⟩)
  have two : 2≤2^h := Nat.pow_le_pow_right (by decide : 0<2) live
  rw [Nat.mul_succ (2^h)];omega

private theorem one_bill (bad : ¬Resolved n) (hit : Meet n x)
    (rem : x%9=1) : 3*(n+1)≤16*(x+1) :=
  bill (h:=4) (p:=(16*x-1)/3) bad hit (by decide) (by omega) (by omega)

private theorem two_bill (bad : ¬Resolved n) (hit : Meet n x)
    (rem : x%9=2) : 3*(n+1)≤8*(x+1) :=
  bill (h:=3) (p:=(8*x-1)/3) bad hit (by decide) (by omega) (by omega)

private theorem four_bill (bad : ¬Resolved n) (hit : Meet n x)
    (rem : x%9=4) : 3*(n+1)≤4*(x+1) :=
  bill (h:=2) (p:=(4*x-1)/3) bad hit (by decide) (by omega) (by omega)

private theorem eight_bill (bad : ¬Resolved n) (hit : Meet n x)
    (rem : x%9=8) : 9*(n+1)≤64*(x+1) := by
  let y := (2*x-1)/3
  have atY : Meet n y := hit.trans (parent (by unfold y;omega)
    (h:=1) (by unfold y;omega))
  obtain ⟨p,t,tag,go,le⟩ := bounded_ancestor_of_two_mod_three
    (show y%2=1 by unfold y;omega) (by unfold y;omega)
  have large : n≤p := le_of_not_gt fun lt => bad (.inr ⟨p,lt,tag,atY.trans ⟨0,t,go.symm⟩⟩)
  unfold y at le;omega

private theorem seven_bill (bad : ¬Resolved n) (hit : Meet n x)
    (rem : x%9=7) : n+1≤4*(x+1) := by
  by_cases even : x%2=0
  · have small : Meet n (x/2) := hit.trans ⟨1,0,by
      rw [Function.iterate_one,collatzStep,if_pos (Nat.even_iff.mpr even)];rfl⟩
    have := eight_bill bad small (by omega)
    omega
  have large : n≤4*x+1 := le_of_not_gt fun lt =>
    bad (.inr ⟨_,lt,by omega,hit.trans (meets_four_mul_add_one (by omega))⟩)
  omega

private theorem special (bad : ¬Resolved n) (hit : Meet n x) :
    (x%27=5 → 27*(n+1)≤96*(x+1)) ∧
    (x%27=10 → 27*(n+1)≤48*(x+1)) ∧
    (x%27=17 → 27*(n+1)≤48*(x+1)) ∧
    (x%27=20 → 27*(n+1)≤24*(x+1)) ∧
    (x%27=26 → 27*(n+1)≤128*(x+1)) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro rem
  · have := four_bill (x:=(8*x-1)/3) bad
      (hit.trans (parent (h:=3) (by omega) (by omega))) (by omega)
    omega
  · have := four_bill (x:=(4*x-1)/3) bad
      (hit.trans (parent (h:=2) (by omega) (by omega))) (by omega)
    omega
  · have := two_bill (x:=(2*x-1)/3) bad
      (hit.trans (parent (h:=1) (by omega) (by omega))) (by omega)
    omega
  · have := four_bill (x:=(2*x-1)/3) bad
      (hit.trans (parent (h:=1) (by omega) (by omega))) (by omega)
    omega
  have := eight_bill (x:=(2*x-1)/3) bad
    (hit.trans (parent (h:=1) (by omega) (by omega))) (by omega)
  omega

def factor (r : ℕ) : ℕ := match r with
  | 1 | 19 => 144
  | 2 | 11 => 72
  | 4 | 13 | 22 => 36
  | 5 => 96
  | 7 | 16 | 25 => 108
  | 8 => 192
  | 10 | 17 => 48
  | 20 => 24
  | 26 => 128
  | _ => 288

theorem price (bad : ¬Resolved n) (hit : Meet n x) (unit : x%3≠0) :
    27*(n+1)≤factor (x%27)*(x+1) := by
  have direct5 (h : x%9=5) := bill (h:=5) (p:=(32*x-1)/3) bad hit
    (by decide) (by omega) (by omega)
  have a := one_bill bad hit
  have b := two_bill bad hit
  have c := four_bill bad hit
  have d := seven_bill bad hit
  have e := eight_bill bad hit
  obtain ⟨p,q,r,s,t⟩ := special bad hit
  have lo := Nat.mod_lt x (by decide : 0<27)
  generalize eq : x%27=z at *
  interval_cases z <;> norm_num [factor] <;> omega

end CollatzMarks.LocalFloor
