import CollatzMarks.First158.Portals

/-! Through eighty halvings the only possibilities are an older
entrance or one of the four newly isolated affine points. -/
namespace CollatzMarks.First158
open Thin ClockGap
open private count_le from CollatzMarks.Window
open private choice from CollatzMarks.First158.Back
variable {t p x y : ℕ}

def Old (p t y : ℕ) :=
  ∃ i, ((shortcut^[i]) p=2^80*y ∧ odds i p=odds t p) ∨
       (3*((shortcut^[i]) p)+2=2^80*y ∧ odds i p+1=odds t p)

private theorem first_one (mark : p%12=5) (pos : 0<t) : 0<odds t p := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  change 0<odds m (shortcut p)+oddUpdate p
  rw [oddUpdate,if_neg (by omega)];omega

def Fits (t p : ℕ) :=
  4*((2^odds t p*3^158)*2^(t-odds t p))<3*(2^(158+80)*3^odds t p)

private theorem length (unit : p%3≠0) (hit : (shortcut^[t]) p=y)
    (div : 3^159∣2^80*y+1) (cheap : Fits t p) : 80<t := by
  by_contra! low
  have bound : odds t p≤t := count_le ..
  have dv := (pow_dvd_pow 3 (by clear * - bound low;omega : odds t p+1≤159)).trans div
  rw [←hit] at dv
  have lim := short (r:=1) bound low (cost80 unit low dv).1
  have more := too_few (bound.trans low) cheap
  clear * - lim more
  omega

theorem alternatives (mark : p%12=5) (hit : (shortcut^[t]) p=y)
    (div : 3^159∣2^80*y+1) (cost : odds t p≤172) (cheap : Fits t p)
    (bal : 2^158*(2^80*y+1)=3^158*(x+1)) : Old p t y ∨ Portal p x t (odds t p) := by
  have unit : p%3≠0 := by clear * - mark;omega
  have enough := length unit hit div cheap
  obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le' enough.le
  let z := (shortcut^[m]) p
  let a := odds 80 z
  have go : (shortcut^[80]) z=y := by
    unfold z;rw [←Function.iterate_add_apply,Nat.add_comm,←eq,hit]
  have sum : odds m p+a=odds t p := by
    unfold a z;rw [←LocalFloor.score_add,←eq]
  have low : a≤80 := count_le ..
  have dv := (pow_dvd_pow 3 (by clear * - low;omega : a≤159)).trans div
  obtain ⟨c,pos,small,near⟩ := ClockGap.offset (by decide : 0<80) go
    (Nat.add_sub_of_le low) dv
  change 3^a*(z+c)=_ at near
  by_cases one : c=1
  · subst c
    have last : a≤1 := only_one (by decide : 0<80) go near
    exact .inl ⟨m,choice last sum near⟩
  have limit : c<2^80 := small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have bounds := Nat.add_sub_of_le (show odds t p≤t from count_le ..)
  have more : 0<odds m p := first_one mark (by clear * - eq enough;omega)
  have cap : t-odds t p≤87 := few_even (r:=158) (s:=80) (k:=0) cost cheap
  have lowCost : odds t p≤158 → 158+2*(t-odds t p)<odds t p+2*80 :=
    fun h => too_low h cheap
  right
  rw [←sum,eq]
  exact narrow80 unit (by clear * - pos one;omega : 2≤c) (rfl : odds 80 z=a)
    near limit div go (by rw [sum,bounds,←eq]) cap more (by rw [sum];exact cost)
    (by rw [sum];exact lowCost) bal

end CollatzMarks.First158
