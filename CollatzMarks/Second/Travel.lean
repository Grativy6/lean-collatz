import CollatzMarks.Second.Portable

/-! Once the surplus d is fixed, every possible new side entrance
is represented by a finite record. The number of halvings on an
incoming path is still unrestricted. -/
namespace CollatzMarks.Second
open IntervalMap PairArrival Entrance
variable {x y n d r s b c i w : ℕ}

def Opportunity (n r d : ℕ) := ∃ i b c a B w,
  2 ≤ i ∧ 2^i∣halfway n r+1 ∧ Shape r i b c a B w ∧ Pays d b c ∧ trits n d b c w=true

theorem two_runs (t : Turn n r) (long : 2≤r) (size : 6^d≤n) :
    Later n r d ↔ Has n r d ∨ Opportunity n r d := by
  constructor
  · rintro ⟨s,len,run,p,lo,lt,hit⟩
    rcases (into_rise t long len run lt).mp hit with yes|⟨i,live,le,side⟩
    · exact .inl ⟨p,lo,lt,yes⟩
    have starts := (pow_dvd_pow 2 le).trans run
    obtain ⟨b,c,a,B,w,shape,pay,go⟩ := extract ⟨t,long,live,starts⟩ lt side
    exact .inr ⟨i,b,c,a,B,w,live,starts,shape,pay,(sender_test shape size).mp ⟨p,lo,lt,go⟩⟩
  rintro (yes|⟨i,b,c,a,B,w,live,run,shape,_,receipt⟩)
  · exact initial t long _ yes
  obtain ⟨p,lo,lt,go⟩ := (sender_test shape size).mpr receipt
  have side := lift ⟨t,long,live,run⟩ shape go
  have pos : 1 ≤ i := by omega
  exact ⟨i,pos,run,p,lo,lt,(into_rise t long pos run lt).mpr (.inr ⟨_,live,le_rfl,side⟩)⟩

theorem carry_tag (same : x ≡ y [MOD 3^d]) :
    trits x d b c w=trits y d b c w := by
  have transfer : target x b c w%3^d=target y b c w%3^d :=
    ((same.add_right 1).mul_left _).add_right _
  rw [trits,trits,transfer]

private theorem order (t : Turn x r) (u : Turn y s) (le : r<s) :
    ¬x ≡ y [MOD 2^(r+1)] := by
  intro eq
  have run : 2^(r+1)∣y+1 := (pow_dvd_pow 2 le).trans ⟨_,u.choose_spec.1⟩
  have same : (x+1)%2^(r+1)=(y+1)%2^(r+1) := eq.add_right 1
  have bad : 2^(r+1)∣x+1 := Nat.dvd_of_mod_eq_zero (same.trans (Nat.mod_eq_zero_of_dvd run))
  obtain ⟨k,start,odd,_⟩ := t
  rw [start,pow_succ] at bad
  have := (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos r)).mp bad
  omega

theorem length_eq (t : Turn x r) (u : Turn y s) (short : r<b)
    (bits : x ≡ y [MOD 2^b]) : s=r := by
  rcases lt_trichotomy r s with lt|e|gt
  · exact (order t u lt (bits.of_dvd (pow_dvd_pow 2 short))).elim
  · exact e.symm
  exact (order u t gt (bits.symm.of_dvd (pow_dvd_pow 2 (by omega)))).elim

theorem second_bits (t : Turn x r) (u : Turn y r) (long : 2≤r)
    (eq : x ≡ y [MOD 2^(r+(i+1))]) :
    halfway x r ≡ halfway y r [MOD 2^i] := by
  have a := Mirror.row (r:=r) (w:=x) ⟨_,t.choose_spec.1⟩
  have b := Mirror.row (r:=r) (w:=y) ⟨_,u.choose_spec.1⟩
  have h := (eq.add_right 1).mul_left (3^r)
  rw [←a,←b,pow_add 2 r] at h
  have common := Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos r).ne' h
  have pre : ExitBudget.endValue x r ≡ ExitBudget.endValue y r [MOD 2^(i+1)] :=
    common.add_right_cancel' 1
  rw [(sizes t long).2.2.1,(sizes u long).2.2.1,pow_succ'] at pre
  exact Nat.ModEq.mul_left_cancel' (by decide : 2≠0) pre

end CollatzMarks.Second
