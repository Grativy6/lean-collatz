import CollatzMarks.First158.Last

/-! Any putative arrival at the 78th halving either comes
through an inherited entrance or forces an incompatible small
mirror calculation. -/
namespace CollatzMarks.First158
open Thin ClockGap
open private count_le from CollatzMarks.Window
variable {p t e j c v y : ℕ}

theorem holds {x t : ℕ} (hx : x%3≠0) (le : t≤78)
    (dv : 3^(odds t x+1)∣2^78*((shortcut^[t]) x)+1) :
    Covers x t 78 1 (4^78) :=
  guard (d:=78) (c:=1) (b:=4^78) (t:=t) (x:=x) verified hx le dv


theorem drop {f a b z : ℕ} (hit : 3^a*z=y) (div : 3^f∣y) (sum : f=a+b) :
    3^b∣z := by
  subst y
  rw [sum,pow_add] at div
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<3^a) div

theorem tight (unit : p%3≠0) (live : 2≤c)
    (split : odds 78 ((shortcut^[t]) p)=j)
    (reach : 3^j*((shortcut^[t]) p+c)=2^78*y+1)
    (small : c<modulus) (div : 3^159∣2^78*y+1)
    (hit : (shortcut^[78]) ((shortcut^[t]) p)=y)
    (cost : odds t p+j+e=t+78) (cap : e≤85)
    (shortage : odds t p+j≤158 → 158+2*e<odds t p+j+156) : False := by
  have bound : j≤78 := split ▸ (show odds 78 ((shortcut^[t]) p)≤78 from count_le ..)
  have lo : odds t p≤t := count_le ..
  have extra : 3^(158-j+1)∣(shortcut^[t]) p+c :=
    drop reach div (by clear * - bound;omega)
  let k := min (odds t p) (158-j)
  have dv := (pow_dvd_pow 3 (show k+1≤158-j+1 from Nat.succ_le_succ (min_le_right ..))).trans extra
  obtain ⟨a,w,low,le,data,pay,_,_⟩ := lift unit live dv (min_le_left ..)
  have localDiv : 3^(odds 78 ((shortcut^[t]) p)+1)∣2^78*((shortcut^[78]) ((shortcut^[t]) p))+1 := by
    rw [hit,split];exact (pow_dvd_pow _ (by clear * - bound;omega)).trans div
  have atEnd := (holds (SievePath.prime unit t) le_rfl localDiv).2 rfl c
  rw [hit,split] at atEnd
  have total := bill pay (atEnd reach)
  have len : k+w+78≤k+j+e := by clear * - lo le cost;omega
  obtain ⟨necessary,limits⟩ := size low len total
  have high : 158≤odds t p+j := by clear * - necessary shortage k;unfold k at necessary;omega
  have eq : k=158-j := by unfold k;clear * - high;omega
  obtain ⟨before,after,sz⟩ := limits (by rw [eq];clear * - bound;omega) cap
  rw [eq] at data before after
  exact no_small data reach split live small bound before after sz

private theorem choice {a x w m i : ℕ} (last : a≤1) (sum : m+a=i)
    (near : 3^a*(x+1)=w+1) :
    (x=w ∧ m=i) ∨ (3*x+2=w ∧ m+1=i) := by
  interval_cases a <;> norm_num at near <;> omega

theorem reduce (unit : p%3≠0) (hit : (shortcut^[t]) p=y)
    (div : 3^159∣2^78*y+1) (cost : odds t p+e=t) (cap : e≤85)
    (shortage : odds t p≤158 → 158+2*e<odds t p+156) :
    ∃ i, ((shortcut^[i]) p=2^78*y ∧ odds i p=odds t p) ∨
      (3*((shortcut^[i]) p)+2=2^78*y ∧ odds i p+1=odds t p) := by
  have enough : 78≤t := by
    by_contra! low
    have bound : odds t p≤t := count_le ..
    have dv := (pow_dvd_pow 3 (by clear * - bound low;omega : odds t p+1≤159)).trans div
    rw [←hit] at dv
    have lim := short (r:=0) bound low.le (holds unit low.le dv).1
    clear * - lim cost shortage low bound;omega
  obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le' enough
  let z := (shortcut^[m]) p
  let a := odds 78 z
  have go : (shortcut^[78]) z=y := by
    unfold z;rw [←Function.iterate_add_apply,Nat.add_comm,←eq,hit]
  have sum : odds m p+a=odds t p := by
    unfold a z;rw [←LocalFloor.score_add,←eq]
  have low : a≤78 := count_le ..
  have dv := (pow_dvd_pow 3 (by clear * - low;omega : a≤159)).trans div
  obtain ⟨c,pos,small,near⟩ := ClockGap.offset (by decide : 0<78) go
    (Nat.add_sub_of_le low) dv
  change 3^a*(z+c)=_ at near
  by_cases one : c=1
  · subst c
    have last : a≤1 := only_one (by decide : 0<78) go near
    exact ⟨m,choice last sum near⟩
  have limit : c<modulus := small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  exact (tight unit (by clear * - one pos;omega : 2≤c) (rfl : odds 78 z=a) near limit div go
    (by rw [sum,cost,eq]) cap (by rw [sum];exact shortage)).elim

end CollatzMarks.First158
