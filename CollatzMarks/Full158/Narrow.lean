import CollatzMarks.Full158.Window
import CollatzMarks.Full158.Length

/-! Separate the 78 terminal inputs from the visiting path.
Each nontrivial offset would have to pass the finite window.
The two inherited entrances retain the original cost. -/
namespace CollatzMarks.Full158
open Thin ClockGap First158
open private count_le from CollatzMarks.Window
open private choice from CollatzMarks.First158.Back
variable {p t e j c r y : ℕ}

theorem tight (long : 156 ≤ r) (unit : p%3≠0) (live : 2≤c)
    (split : odds 78 ((shortcut^[t]) p)=j)
    (reach : 3^j*((shortcut^[t]) p+c)=2^78*y+1)
    (small : c<modulus) (div : 3^(r+1)∣2^78*y+1)
    (hit : (shortcut^[78]) ((shortcut^[t]) p)=y)
    (cost : odds t p+j+e=t+78) (cap : e≤88)
    (shortage : odds t p+j ≤ r → r+2*e<odds t p+j+156) : False := by
  have bound : j≤78 := split ▸ (show odds 78 ((shortcut^[t]) p)≤78 from count_le ..)
  have lo : odds t p≤t := count_le ..
  have extra : 3^(r-j+1)∣(shortcut^[t]) p+c :=
    drop reach div (by clear * - bound long;omega)
  let k := min (odds t p) (r-j)
  have dv := (pow_dvd_pow 3 (show k+1≤r-j+1 from Nat.succ_le_succ (min_le_right ..))).trans extra
  obtain ⟨a,w,low,le,data,pay,origin,_⟩ := lift unit live dv (min_le_left ..)
  have localDiv : 3^(odds 78 ((shortcut^[t]) p)+1)∣2^78*((shortcut^[78]) ((shortcut^[t]) p))+1 := by
    rw [hit,split];exact (pow_dvd_pow _ (by clear * - bound long;omega)).trans div
  have atEnd := (holds (SievePath.prime unit t) le_rfl localDiv).2 rfl c
  rw [hit,split] at atEnd
  have total := bill pay (atEnd reach)
  have len : k+w+78≤k+j+e := by clear * - lo le cost;omega
  obtain ⟨necessary,_⟩ := size low len total
  have high : r ≤ odds t p+j := by clear * - necessary shortage k long;unfold k at necessary;omega
  have eq : k=r-j := by unfold k;clear * - high;omega
  have exactSteps : k+j=r := by clear * - eq bound long; omega
  have pos : 0 < k := by clear * - eq bound long; omega
  obtain ⟨_,above,odd,free⟩ := origin.resolve_left (fun h => pos.ne' h.1)
  rw [exactSteps] at total
  have endpt : mirror (k+w) a=(r-j,c) := by rw [←eq]; exact data
  exact no_window endpt reach split live small bound above odd free total long
    (by clear * - exactSteps len cap; omega)

theorem reduce (long : 156 ≤ r) (unit : p%3≠0) (hit : (shortcut^[t]) p=y)
    (div : 3^(r+1)∣2^78*y+1) (cost : odds t p+e=t) (cap : e≤88)
    (cheap : 4*((2^odds t p*3^r)*2^e)<3*(2^(r+78)*3^odds t p)) :
    ∃ i, ((shortcut^[i]) p=2^78*y ∧ odds i p=odds t p) ∨
      (3*((shortcut^[i]) p)+2=2^78*y ∧ odds i p+1=odds t p) := by
  have shortage := fun h : odds t p ≤ r => too_low h cheap
  have enough : 78≤t := by
    by_contra! low
    have bound : odds t p≤t := count_le ..
    have dv := (pow_dvd_pow 3 (by clear * - bound low long;omega : odds t p+1 ≤ r+1)).trans div
    rw [←hit] at dv
    have lim := short (r:=0) bound low.le (holds unit low.le dv).1
    have more := too_short long (bound.trans low.le) cheap
    clear * - lim cost more; omega
  obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le' enough
  let z := (shortcut^[m]) p
  let a := odds 78 z
  have go : (shortcut^[78]) z=y := by
    unfold z;rw [←Function.iterate_add_apply,Nat.add_comm,←eq,hit]
  have sum : odds m p+a=odds t p := by
    unfold a z;rw [←LocalFloor.score_add,←eq]
  have low : a≤78 := count_le ..
  have dv := (pow_dvd_pow 3 (by clear * - low long;omega : a ≤ r+1)).trans div
  obtain ⟨c,pos,small,near⟩ := ClockGap.offset (by decide : 0<78) go
    (Nat.add_sub_of_le low) dv
  change 3^a*(z+c)=_ at near
  by_cases one : c=1
  · subst c
    have last : a≤1 := only_one (by decide : 0<78) go near
    exact ⟨m,choice last sum near⟩
  have limit : c<modulus := small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  exact (tight long unit (by clear * - one pos;omega : 2≤c) (rfl : odds 78 z=a) near limit div go
    (by rw [sum,cost,eq]) cap (by rw [sum];exact shortage)).elim

end CollatzMarks.Full158
