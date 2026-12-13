import CollatzMarks.Beyond.Powers

/-! Prescribe an arbitrarily late first contact even when
the visitor may use floor(log₃ n) extra odd moves. Every
constructed start is above the prescribed floor. -/
namespace CollatzMarks.Beyond
open IntervalMap Entrance Reverse
variable {n t d x : ℕ}

theorem full_price (high : 2≤d) (chain : Chain (3^d+6) (pairs (t+3)) x)
    (yes : x%32=21) (j : ℕ) :
    Clear (3^d+6) (Nat.log 3 (3^d+6)) j ↔ j<firstTime (t+3) := by
  let n := 3^d+6
  have div : 3∣n := dvd_add (dvd_pow_self _ (by omega : d≠0)) (by decide)
  have band : Band n n d 8 8 := six.start (q:=1) (by rw [Nat.mul_one]) chain.head div
  have earlier := four_band chain band (by omega)
  rw [price high]
  constructor
  · intro empty
    by_contra! late
    obtain ⟨pos,lt,_,hit,bill⟩ := schedule chain yes
    exact empty _ pos lt ⟨_,late,_,hit,by omega⟩
  intro bound
  exact earlier.earlier (by unfold firstTime at bound;omega)

theorem choose (t B : ℕ) :
    ∃ d>B, 2≤d ∧ ∃ x, Chain (3^d+6) (pairs (t+3)) x ∧ x%32=21 := by
  obtain ⟨z,_,label,_,_⟩ := prescribe (by decide : 0<1) (t+3) 5 21 0 0 0
  obtain ⟨v,chain,_⟩ := (label_iff (by decide : 21%2=1) (by decide : 0<5)).mp label
  have first : z%8=7 := by
    have big := (pow_dvd_pow 2 (by omega : 3≤7*(t+3)+1)).trans (chain_div chain)
    have tiny : 8∣115*z+227 := big
    omega
  obtain ⟨d,big,same⟩ := aim_bits first (by omega : 3≤7*(t+3)+5) (B+1)
  obtain ⟨x,walk,rem⟩ := (label_iff (by decide : 21%2=1) (by decide : 0<5)).mp (label.carry same)
  exact ⟨d,by omega,by omega,x,walk,rem⟩

theorem late (k B : ℕ) :
    ∃ n>B, (∀ j, Clear n (Nat.log 3 n) j ↔ j<12*k+41) ∧
      (∀ j≤12*k+41, n≤(collatzStep^[j]) n) ∧
      0<partner n ∧ partner n<n ∧
      (collatzStep^[12*k+12]) (partner n)=(collatzStep^[12*k+41]) n ∧
      oddMoves (partner n) (12*k+12)+11=oddMoves n (12*k+41) := by
  obtain ⟨d,big,hi,x,chain,yes⟩ := choose k B
  have size : d<3^d := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) d)
  have eq : firstTime (k+3)=12*k+41 := by unfold firstTime;omega
  have old : x%16=5 := by omega
  have claim := schedule chain yes
  dsimp only at claim
  rw [eq,show 12*k+41-29=12*k+12 by omega] at claim
  obtain ⟨pos,lt,_,join,bill⟩ := claim
  exact ⟨_,(by omega : B<3^d+6),fun j => by rw [←eq];exact full_price hi chain yes j,
    fun j low => no_drop chain old (by omega),pos,lt,join,bill⟩

theorem no_fixed_window (H : ℕ → ℕ) (B : ℕ)
    (fixed : ∃ M, ∀ n, H n≤M) :
    ∃ n>B, Clear n (Nat.log 3 n) (H n) ∧
      ∃ p>0, p<n ∧ Meet n p := by
  obtain ⟨M,bound⟩ := fixed
  obtain ⟨n,large,empty,_,pos,lt,join,_⟩ := late M B
  exact ⟨n,large,(empty _).mpr (by have := bound n;omega),_,pos,lt,_,_,join.symm⟩

end CollatzMarks.Beyond
