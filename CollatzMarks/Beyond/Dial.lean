import CollatzMarks.Beyond.Bit

/-! An arithmetic reader. After testing the power of two it
only needs the quotient modulo sixteen and a power of 243. -/
namespace CollatzMarks.Beyond
open IntervalMap
variable {n t d x : ℕ}

def dial (n t : ℕ) := 243^t*(code n/2^(7*t+1))%16

private theorem last_digit {v y b : ℕ} (eq : code x=2*v) (obs : code y%32=2*b%32) :
    v ≡ b [MOD 16] ↔ x ≡ y [MOD 32] := by
  constructor
  · intro seen
    have left : code x ≡ code y [MOD 32] :=
      (show code x ≡ 2*b [MOD 32] by rw [eq];exact seen.mul_left' 2).trans
        (show 2*b ≡ code y [MOD 32] from obs.symm)
    exact (left.add_right_cancel' 227).cancel_left_of_coprime (by decide)
  intro same
  have h : code x ≡ code y [MOD 32] := (same.mul_left 115).add_right 227
  rw [eq] at h
  exact Nat.ModEq.mul_left_cancel' (by decide : 2≠0)
    (show 2*v ≡ 2*b [MOD 2*16] from (show 2*v%32=code y%32 from h).trans obs)

theorem dial_spec (chain : Chain n (pairs t) x) :
    (dial n t=1 ↔ x%32=5) ∧ (dial n t=9 ↔ x%32=21) := by
  obtain ⟨v,eq⟩ := chain_div chain
  have same : code x=2*(243^t*v) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (7*t))
    rw [scale chain,eq,pow_succ];ring
  rw [dial,eq,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  exact ⟨last_digit (b:=1) (y:=5) same (by decide),
    last_digit (b:=9) (y:=21) same (by decide)⟩

theorem entry_iff :
    Window n t d ↔ n%3^d≤1 ∧ 2^(7*t+1)∣code n ∧ (dial n t=1 ∨ dial n t=9) := by
  constructor
  · rintro ⟨pass,tag⟩
    obtain ⟨y,chain,rem⟩ := (label_iff (by decide : 5%2=1) (by decide : 0<4)).mp pass
    have eq : y%16=5 := rem
    rw [(dial_spec chain).1,(dial_spec chain).2]
    exact ⟨tag,chain_div chain,by omega⟩
  rintro ⟨tag,pass,test⟩
  obtain ⟨y,chain⟩ := recognize.mpr pass
  rw [(dial_spec chain).1,(dial_spec chain).2] at test
  have rem : y%16=5 := by omega
  exact ⟨(label_iff (by decide : 5%2=1) (by decide : 0<4)).mpr ⟨y,chain,rem⟩,tag⟩

theorem dial_read (w : Window n (t+3) d) :
    ¬Clear n d (firstTime (t+3)) ↔ dial n (t+3)=9 := by
  obtain ⟨y,chain,_,ok⟩ := w.spec
  exact ok.trans (dial_spec chain).2.symm

theorem escape (pass : 2^(7*(t+3)+1)∣code n) (nine : dial n (t+3)=9) :
    ¬Minimum n := by
  obtain ⟨y,chain⟩ := recognize.mpr pass
  exact eliminates chain ((dial_spec chain).2.mp nine)

/-- Any new ternary allowance and any number of blocks are
possible simultaneously within one explicit finite period. -/
theorem bounded (t d : ℕ) :
    ∃ n>0, n<2^(7*(t+3)+5)*3^d ∧ 3^d∣n ∧ Window n (t+3) d ∧
      dial n (t+3)=9 ∧ ∀ j, Clear n d j ↔ j<firstTime (t+3) := by
  obtain ⟨x,_,yes,tag,_⟩ := prescribe (by decide : 0<1) (t+3) 5 21 d 0 0
  let P := 2^(7*(t+3)+5)*3^d
  let n := x%P
  have short : n ≡ x [MOD P] := Nat.mod_modEq x P
  have aim := yes.carry (short.of_dvd (dvd_mul_right ..))
  obtain ⟨y,chain,rem⟩ := (label_iff (by decide : 21%2=1) (by decide : 0<5)).mp aim
  have last : y%32=21 := rem
  have div := Nat.modEq_zero_iff_dvd.mp ((short.of_dvd (dvd_mul_left ..)).trans tag)
  have digits : n%3^d≤1 := by rw [Nat.mod_eq_zero_of_dvd div];omega
  have nine := (dial_spec chain).2.mpr last
  exact ⟨n,by have := chain.head;omega,Nat.mod_lt _ (by positivity),div,
    entry_iff.mpr ⟨digits,chain_div chain,.inr nine⟩,nine,first_hit chain digits last⟩

end CollatzMarks.Beyond
