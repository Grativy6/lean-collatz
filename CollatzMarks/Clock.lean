import CollatzMarks.LinearExit

/-! The 110-step question needs more than an odd modulus and 24 low bits
of the quotient, even though a purely ternary receipt settles the direct
question through fourteen odd updates. -/

namespace CollatzMarks.Reverse.Clock

open private extra_height starts_with_extra from CollatzMarks.Excess
open private first_three from CollatzMarks.RisingPrice

/-- The final eight marks of any visit to the third state at this address
consume at least sixteen halvings. Project the first seven to a small
odd source while preserving the final cut to the even shadow 4. -/
private theorem eight_halvings {x y v : ℕ} {w : List ℕ}
    (h : History 3 x w y) (len : w.length=8) (endpt : y=4+3^8*v) : 16 ≤ w.sum := by
  by_contra! few
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton u a _ =>
    obtain ⟨z,lead,last⟩ := history_append_iff.mp h
    have cut : 3*z+1=2^a*y := by cases last with | cons _ _ e t => cases t; exact e
    have pos := last.cuts_positive a (by simp)
    have len7 : u.length=7 := by simpa using len
    have cap : u.sum+a ≤ 15 := by simpa using (show (u++[a]).sum≤15 by omega)
    let delta := 3^7*(2^a*v)
    have eq : 3*z+1=4*2^a+3*delta := by rw [cut,endpt];dsimp [delta];ring
    let b := z-delta
    have hb : 3*b+1=4*2^a := by dsimp [b];omega
    have high : 4<b := by
      by_cases h1 : a=1
      · rw [h1] at hb; omega
      have hh : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤a)
      omega
    have odd : b%2=1 := by omega
    obtain ⟨m,hm,_⟩ := lower_endpoint lead odd
      (show z=b+3^u.length*(2^a*v) by rw [len7]; change z=b+delta;dsimp [b];omega)
    have small : m<20 := by
      have e := hm.affine
      rw [numerator,len7] at e
      have up : 2^u.sum*(3*b+1) ≤ 4*2^15 := calc
        _ = 4*2^(u.sum+a) := by rw [hb,pow_add];ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) cap)
      rw [Nat.mul_add, Nat.mul_left_comm _ 3] at up
      omega
    have table : ∀ m : Fin 20, ∀ t : Fin 22, oddMoves m.val t.val=7 →
        (collatzStep^[t.val]) m.val ≤ 4 := by decide +kernel
    have low := table ⟨m,small⟩ ⟨u.length+u.sum,by omega⟩ ((history_cost hm).trans len7)
    exact high.not_ge (hm.ordinary ▸ low : b≤4)

/-- In fact the third point costs at least fifteen odd updates. -/
theorem at_three {p k j : ℕ} (hp : p<home k) (hf : p%12=5)
    (hit : (collatzStep^[j]) p=(collatzStep^[3]) (home k)) : 15≤oddMoves p j := by
  let q := 2187+41472*k
  let x := 4+81*q
  have n : home k=5+108*q := by dsimp [q,home];ring
  have hx : x=4+3^8*(27+512*k) := by dsimp [x,q];ring
  have ho : x%2=1 := by omega
  rw [n,Handoff.three_after_seven] at hit
  change (collatzStep^[j]) p=x at hit
  have price := rise_price (q:=q) (d:=4) (s:=0) ⟨27+512*k,by dsimp [q];ring⟩
    (.nil ho) (n ▸ hp) hf hit
  obtain ⟨w,h,len,_⟩ := history_of_visit (by omega) ho hit
  by_contra! low
  let pre := w.take (w.length-8)
  let suf := w.drop (w.length-8)
  have ls : suf.length=8 := by dsimp [suf];rw [List.length_drop];omega
  have lp : pre.length+8=w.length := by dsimp [pre];rw [List.length_take];omega
  have split : pre++suf=w := List.take_append_drop _ _
  obtain ⟨b,h1,h2⟩ := history_append_iff.mp (show History 3 p (pre++suf) x from split.symm ▸ h)
  have tail := eight_halvings h2 ls hx
  have lead := starts_with_extra h1 hf (by intro e;rw [e] at lp;simp at lp;omega)
  have extra : w.length+9≤w.sum := by
    have e := List.sum_append (l₁:=pre) (l₂:=suf)
    rw [split] at e
    omega
  have hw : 512*2^w.length ≤ 2^w.sum := by
    rw [Nat.mul_comm]
    simpa only [pow_add, Nat.reducePow] using (Nat.pow_le_pow_right (by decide : 0<2) extra)
  have bound : 2^w.length*(512*(x+1)) ≤ 3^w.length*(p+512) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos w.sum)
    calc
      _ = 512*(2^w.length*(2^w.sum*(x+1))) := by ring
      _ ≤ 512*(3^w.length*(2^w.length*p+2^w.sum)) := Nat.mul_le_mul_left _ (extra_height h)
      _ = 3^w.length*(512*2^w.length*p+2^w.sum*512) := by ring
      _ ≤ 3^w.length*(2^w.sum*p+2^w.sum*512) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right p hw) _)
      _ = _ := by ring
  have atMax : 2^14*(512*(x+1)) ≤ 3^14*(p+512) := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (by omega : w.length≤14)
    rw [hd,pow_add,pow_add,Nat.mul_right_comm,Nat.mul_right_comm (3^w.length)]
    exact Nat.mul_le_mul bound (Nat.pow_le_pow_left (by decide) d)
  unfold home at hp
  omega


/-- Can a smaller checkpoint reach some observation through time 110
using at most ten odd updates, with arbitrarily many even updates? -/
def WithinTen (k : ℕ) : Prop :=
  ∃ t ≤ 110, ∃ p < home k, p%12=5 ∧ ∃ j,
    (collatzStep^[t]) (home k)=(collatzStep^[j]) p ∧ oddMoves p j ≤ 10

def other := 461188233446

theorem yes_slice {k : ℕ} (h : k%2^57=LinearExit.Example.index) : WithinTen k := by
  obtain ⟨y,_,_,visit,_,p,lower,hf,j,tie,price⟩ := (LinearExit.Example.ten_family h).1
  exact ⟨110,le_rfl,p,lower,hf,j,visit.trans tie.symm,price.le⟩

/-- The ascent through time 110 already forbids this price on one entire
binary residue, including all possible ternary lifts of the index. -/
theorem no_slice {k : ℕ} (h : k%2^46=other) : ¬WithinTen k := by
  rintro ⟨t,ht,p,hp,hf,j,tie,low⟩
  let q := 2187+41472*k
  let v := 43+6561*(k/2^46)
  have hk : k=other+2^46*(k/2^46) := h ▸ (Nat.mod_add_div k (2^46)).symm
  have x : 4+81*q=2^55*v-1 := by
    have first : 5+81*q=2^55*v := by
      dsimp [q,v]
      conv_lhs => rw [hk]
      unfold other
      norm_num
      ring
    omega
  have n : home k=5+108*q := by unfold home q;ring
  obtain ⟨_,_,e1,e2⟩ := first_three (show home k % 12=5 by unfold home;omega)
  have step {i b : ℕ} (even : (collatzStep^[i]) (home k)%2=0)
      (meet : (collatzStep^[i]) (home k)=(collatzStep^[b]) p) :
      (collatzStep^[i+1]) (home k) = (collatzStep^[b+1]) p ∧
        oddMoves p (b+1)=oddMoves p b := by
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',oddMoves,←meet]
    simp [oddUpdate,even]
  by_cases early : t<4
  · interval_cases t
    · have lower := (direct_at_most_fourteen (k:=k) hf hp tie.symm (by omega)).1
      omega
    · obtain ⟨e,price⟩ := step e1 tie
      obtain ⟨endHit,price'⟩ := step e2 e
      have := at_three hp hf endHit.symm
      omega
    · obtain ⟨endHit,price⟩ := step e2 tie
      have := at_three hp hf endHit.symm
      omega
    · have := at_three hp hf tie.symm
      omega
  have run := ones_run 54 v (by dsimp [v];omega)
  rw [←x] at run
  rw [n] at hp tie
  have hd : 3^4 ∣ q := ⟨27+512*k,by dsimp [q];ring⟩
  have := price_through_rise hd run (by omega) hp hf tie
  omega

private theorem both_moduli (m r d z B : ℕ) (hm : Odd m) (small : z<2^d) :
    ∃ k ≥ B, k%2^d=z ∧ k%m=r%m := by
  have co : Nat.Coprime (2^d) m := (Nat.coprime_two_left.mpr hm).pow_left _
  let a := Nat.chineseRemainder co z r
  let k := a.val + (2^d*m)*B
  have pos : 0 < m := Nat.pos_of_ne_zero (by intro h; subst m; simp at hm)
  have large : B≤k := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.two_pow_pos d) pos)).trans
    (Nat.le_add_left _ _)
  have same : k ≡ a.val [MOD 2^d*m] := Nat.add_mul_mod_self_left _ _ _
  have base : k ≡ z [MOD 2^d] := (same.of_dvd (dvd_mul_right _ _)).trans a.property.1
  have extra : k ≡ r [MOD m] := (same.of_dvd (dvd_mul_left _ _)).trans a.property.2
  exact ⟨k,large,(show k%2^d=z%2^d from base).trans (Nat.mod_eq_of_lt small),extra⟩

/-- Fix any remainder modulo any positive odd number. Both answers persist
arbitrarily high with that remainder and identical 24 low binary digits. -/
theorem collision {m : ℕ} (hm : Odd m) (r B : ℕ) :
    ∃ k ≥ B, ∃ l ≥ B, k%m=r%m ∧ l%m=r%m ∧ k%2^24=l%2^24 ∧ WithinTen k ∧ ¬WithinTen l := by
  obtain ⟨k,hk,yes,h1⟩ := both_moduli m r 57 LinearExit.Example.index B hm (by decide)
  obtain ⟨l,hl,no,h2⟩ := both_moduli m r 46 other B hm (by decide)
  have same : k%2^24=l%2^24 := by
    rw [← Nat.mod_mod_of_dvd k (by decide : 2^24 ∣ 2^57),
      ← Nat.mod_mod_of_dvd l (by decide : 2^24 ∣ 2^46),yes,no]
    decide +kernel
  exact ⟨k,hk,l,hl,h1,h2,same,yes_slice yes,no_slice no⟩

theorem no_decoder {m : ℕ} (hm : Odd m) (B : ℕ) :
    ¬∃ f : ℕ → ℕ → Prop, ∀ k ≥ B, WithinTen k ↔ f (k%2^24) (k%m) := by
  rintro ⟨f,correct⟩
  obtain ⟨k,hk,l,hl,h1,h2,same,yes,no⟩ := collision hm 0 B
  have h := (correct k hk).mp yes
  rw [same,h1,←h2] at h
  exact no ((correct l hl).mpr h)

end CollatzMarks.Reverse.Clock
