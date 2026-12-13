import CollatzMarks.FiveExit.Catch

/-! Compare every visitor to the two ordinary clocks. The
eight extra moves delay the first admissible meeting exactly
when the outgoing branch was wide enough. -/
namespace CollatzMarks.FiveExit
open Beyond Reverse Entrance IntervalMap
variable {n k x d : ℕ}

theorem clear (chain : Chain n (pairs k) x) (high : 9≤k)
    (tag : x%2048=1477) (band : Band n n d 8 8) :
    Clear n d (12*k+12) := by
  obtain ⟨hit,paid⟩ := reach chain tag
  rw [clear_iff,hit,paid]
  exact (scene chain high tag).denied band

theorem first (chain : Chain n (pairs k) x) (high : 9≤k)
    (tag : x%2048=1477) (band : Band n n d 8 8) (j : ℕ) :
    Clear n d j ↔ j<12*k+13 := by
  have prior := clear chain high tag band
  constructor
  · intro missing
    by_contra! far
    obtain ⟨m,rfl⟩ : ∃ m, k=m+3 := ⟨k-3,by omega⟩
    obtain ⟨pos,low,join,fee⟩ := clocks chain tag
    exact missing _ pos low ⟨_,by omega,_,join,by omega⟩
  intro short
  exact prior.earlier (by omega)

theorem rules_out (chain : Chain n (pairs k) x) (large : 3≤k)
    (tag : x%2048=1477) : ¬Minimum n := by
  obtain ⟨m,rfl⟩ : ∃ m, k=m+3 := ⟨k-3,by omega⟩
  obtain ⟨pos,low,join,_⟩ := clocks chain tag
  exact fun bad => low.not_ge (bad.floor pos ⟨_,_,join.symm⟩)

theorem through (chain : Chain n (pairs k) x) (high : 9≤k)
    (tag : x%2048=1477) (rem : n%3^d≤1) (j : ℕ) :
    Clear n d j ↔ j<12*k+13 :=
  first chain high tag (initial chain.head rem (by decide)) j

theorem power (chain : Chain (3^d+6) (pairs k) x) (high : 9≤k)
    (tag : x%2048=1477) (lo : 2≤d) (j : ℕ) :
    Clear (3^d+6) (Nat.log 3 (3^d+6)) j ↔ j<12*k+13 := by
  have div : 3∣3^d+6 := dvd_add (dvd_pow_self _ (by omega : d≠0)) (by decide)
  rw [price lo]
  exact first chain high tag (six.start (q:=1) (by rw [Nat.mul_one]) chain.head div) j

theorem later (k B : ℕ) :
    ∃ n>B, (∀ j, Clear n (Nat.log 3 n) j ↔ j<12*k+121) ∧
      0<partner n ∧ partner n<n ∧
      (collatzStep^[12*k+92]) (partner n)=(collatzStep^[12*k+121]) n ∧
      oddMoves (partner n) (12*k+92)+11=oddMoves n (12*k+121) := by
  obtain ⟨z,_,pass,_,_⟩ := prescribe (by decide : 0<1) (k+9) 11 1477 0 0 0
  obtain ⟨v,chain,_⟩ := (label_iff (by decide : 1477%2=1) (by decide : 0<11)).mp pass
  have rem : z%8=7 := by
    have h := (pow_dvd_pow 2 (by omega : 3≤7*(k+9)+1)).trans (chain_div chain)
    have little : 8∣115*z+227 := h
    omega
  obtain ⟨d,large,same⟩ := aim_bits rem (by omega : 3≤7*(k+9)+11) (B+1)
  obtain ⟨x,walk,tag⟩ :=
    (label_iff (by decide : 1477%2=1) (by decide : 0<11)).mp (pass.carry same)
  have hold : x%2048=1477 := tag
  have size : d<3^d := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) d)
  have win := clocks (k:=k+6) walk hold
  rw [show 12*(k+6)+20=12*k+92 by omega,show 12*(k+6)+49=12*k+121 by omega] at win
  refine ⟨_,(by omega : B<3^d+6),?_,win⟩
  intro j
  rw [power walk (by omega) hold (by omega),show 12*(k+9)+13=12*k+121 by omega]

end CollatzMarks.FiveExit
