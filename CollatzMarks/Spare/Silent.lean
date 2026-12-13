import CollatzMarks.Spare.Decision

/-! A small ternary representative gives a family of misses
for arbitrary allowances. This argument never clips a clock. -/
namespace CollatzMarks.Spare
open Entrance Halving IntervalMap Reverse Thin Incoming
open private loop from CollatzMarks.Second.Silent
open private envelope profile_end from CollatzMarks.Window
variable {n r s i b c d a w L p : ℕ}

theorem barrier (odd : (L*n+w)%2=1) (width : 2≤L) (low : 0<w) (short : w<2*L)
    (tag : n%3^d≤1) : ¬Sender n (L*n+w) d := by
  rintro ⟨p,_,small,j,hit,paid⟩
  obtain ⟨t,go,clock⟩ := Cycle.ordinary_to_short odd hit
  have cost := (profile_bill t p).1
  rw [clock] at cost
  let e := odds t p
  let k := n%3^d
  have le : e≤d := cost.ge.trans paid
  have part : 3^e∣n-k :=
    (pow_dvd_pow 3 le).trans ⟨n/3^d,by unfold k;have := Nat.mod_add_div n (3^d);omega⟩
  obtain ⟨q,eq⟩ := part
  have base : n=3^e*q+k := by have : k≤n := Nat.mod_le ..;omega
  have value : (shortcut^[t]) p=3^e*(L*q)+(L*k+w) := by
    rw [go,base];ring
  obtain ⟨v,pos,shift,prof⟩ := Second.peel (by omega : 0<L*k+w) value (rfl : odds t p=e)
  have step := (envelope t v).1
  rw [←profile_end,prof] at step
  change 3^e*(v+1)≤2^t*(L*k+w+1) at step
  have bound : L*k+w+1≤L*(v+1) := by
    by_cases two : 2≤v
    · have smallK := Nat.mul_le_mul_left L (show k≤1 from tag)
      have largeV := Nat.mul_le_mul_left L (show 3≤v+1 by omega)
      rw [Nat.mul_one] at smallK
      rw [Nat.mul_comm L 3] at largeV
      omega
    have tiny := loop v t (by omega)
    rw [←profile_end,prof] at tiny
    have large := Nat.mul_le_mul width (show 2≤v+1 by omega)
    change L*k+w≤2 at tiny
    omega
  have price : 3^e≤2^t*L := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos v)
    rw [Nat.mul_assoc]
    exact step.trans (Nat.mul_le_mul_left _ bound)
  apply small.not_ge
  rw [base,shift,←Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ price) (tag.trans (by omega))

theorem Shape.guard (h : Shape r i b c a w) (high : 4≤r)
    (tag : n%3^d≤1) : ¬Sender n (gate n b c a w) d := by
  have short := (h.size high).1
  have parity := h.2.1
  have large : 2≤2^(b+c) := by omega
  have div : 2∣2^(b+c) := dvd_pow_self _ (by rintro e;rw [e] at large;omega)
  have even := dvd_mul_of_dvd_left div n
  by_cases plus : a<2^b
  · rw [gate,if_pos plus,Nat.mul_succ,Nat.add_assoc]
    exact barrier (by omega) large (by omega) (by omega) tag
  rw [gate,if_neg plus,Nat.mul_succ,Nat.add_sub_assoc short.le]
  exact barrier (by omega) large (by omega) (by omega) tag

theorem silent (q : Stage n r s) (tag : n%3^d≤1) :
    Extra n r s d ↔ r+s=3 ∨ Double n r s ∧ (r+s≤6 ∨ r≤3) := by
  rw [q.decision,or_iff_right (Second.silent q.turn q.long tag),Rescue]
  by_cases lo : r≤3
  · simp [lo]
  have high : 4≤r := by omega
  have no : ¬Sender n (branch n r s) (r+(s-1)+d) := by
    rw [q.assess high]
    rintro ⟨j,pos,lt,p,live,low,path⟩
    have lane : Lane n r s j := ⟨q,high,pos,lt⟩
    obtain ⟨b,c,a,w,ok,_,pre⟩ := lane.extract low path
    exact ok.guard high tag ⟨p,live,low,pre⟩
  simp [no]

theorem remains (high : 4≤r) (live : 1≤s) (long : 7≤r+s)
    (d B : ℕ) : CollatzTarget ↔ ∀ n>B, Stage n r s → 3^d∣n →
      ¬Extra n r s d → ReachesOne n := by
  constructor
  · exact fun all _ big _ _ _ => all _ (by omega)
  intro test z pos
  obtain ⟨x,big,turn,t,join,run,stop⟩ :=
    Second.prescribed pos (by omega : 2≤r) live d 0 B
  have q : Stage x r s := ⟨turn,by omega,live,run,stop⟩
  have div := Nat.modEq_zero_iff_dvd.mp t
  apply join.reachesOne_iff.mp
  apply test x big q div
  rw [silent q (show x%3^d≤1 by rw [Nat.mod_eq_zero_of_dvd div];omega)]
  omega

end CollatzMarks.Spare
