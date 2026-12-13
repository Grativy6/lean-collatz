import CollatzMarks.PairArrival.Word

/-! One more odd update can expose one smaller sender. Its residue
prevents that sender from changing the marked answer. -/
namespace CollatzMarks.PairArrival
open IntervalMap AfterTurn ExitBudget Reverse Incoming
open private short_meeting profile_shift profile_end from CollatzMarks.Window

variable {k r v p j n q H : ℕ}

/-- A smaller sender entering the top of a long rise with only one
extra odd update has exactly one extra shortcut. -/
private theorem one_extra {t : ℕ} (pos : 0<v) (rise : 2^r∣3*v+2+1)
    (small : p<3*v+2)
    (hit : (shortcut^[r]) (3*v+2)=(shortcut^[t+r]) p)
    (fee : (shortcutProfile (t+r) p).1≤r+1) : t=1 := by
  obtain ⟨e,rel,lower,upper⟩ := band rise hit
  have le : (shortcutProfile t p).1≤e+1 := by omega
  have div : 3^(shortcutProfile t p).1∣3^e*3*v := by
    rw [←pow_succ]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 le) _
  obtain ⟨x,z,eq,price,lo,_⟩ := reduce div lower upper
  have live : 0<x := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,from_zero] at lo
    exact (show 0<3^e*2 by positivity).not_ge lo
  rw [eq,profile_shift] at le
  have bound : v≤z := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^e*3)
    rw [←price]
    apply Nat.mul_le_mul_right
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) le
  have len : t≤1 := by
    by_contra! more
    have h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2)
      (show 2≤t by omega)) bound
    norm_num at h
    omega
  by_contra no
  exact small.not_ge (short_meeting rise (by omega) hit)

theorem entry_only (pos : 0<r) (rise : 2^r∣k+1) (res : k%3=2) (large : 2<k)
    (small : p<k) (hit : (collatzStep^[j]) p=endValue k r) (fee : oddMoves p j≤r+1) :
    3*p+1=2*k := by
  obtain ⟨u,eq⟩ := rise
  have phase : endValue k r%3≠1 := by
    have h := end_eq eq
    have := dvd_mul_of_dvd_left (dvd_pow_self 3 pos.ne') u
    omega
  obtain ⟨s,len,go⟩ := finish phase hit
  have cost := (profile_bill s p).1
  unfold Thin.odds at cost
  rw [len] at cost
  have same := (end_rise (show 2^r∣k+1 from ⟨u,eq⟩)).trans go.symm
  have long : r<s := lt_of_not_ge fun le =>
    small.not_ge (short_meeting ⟨u,eq⟩ le same)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' long.le
  obtain ⟨v,rfl⟩ : ∃ v, k=3*v+2 := ⟨k/3,by omega⟩
  have t1 := one_extra (by omega : 0<v) ⟨u,eq⟩ small same (by omega)
  subst t
  obtain ⟨e,_,lower,upper⟩ := band ⟨u,eq⟩ same
  rw [profile_end,Function.iterate_one] at lower upper
  have first : shortcut p=3*v+2 := by
    cases e with
    | zero => norm_num at lower upper;omega
    | succ e =>
      have a := Nat.mul_le_mul_right (3*v+2) (Nat.pow_le_pow_right
        (by decide : 0<3) (Nat.succ_le_succ (Nat.zero_le e)))
      rw [pow_one] at a
      have impossible := a.trans lower
      rw [shortcut] at impossible
      split at impossible <;> omega
  rw [shortcut] at first
  split at first
  · omega
  rename_i odd
  omega

end CollatzMarks.PairArrival
