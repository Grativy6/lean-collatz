import CollatzMarks.First158.Bit

/-! A complete public statement of the checkpoint query. The
deadline restriction is on the original path only. -/
namespace CollatzMarks.First158
open ClockGap Reverse
variable {t p i j d : ℕ}

theorem record (row : t%2^238=index) :
    visitor t<Side.home t ∧ visitor t%12=5 ∧
    (collatzStep^[430]) (visitor t)=(collatzStep^[415]) (Side.home t) ∧
    oddMoves (Side.home t) 415=166 ∧ oddMoves (visitor t) 430=172 := by
  have seg := (full_class t).mpr row
  have hit := (clock seg).1
  have a : oddMoves (Side.home t) 415=166 := (fall_at (previous seg)).2
  exact ⟨(smaller t).1,(smaller t).2,hit.1,a,hit.2.trans (congrArg (·+6) a)⟩

theorem complete (prefixBits : t%2^237=index%2^237)
    (lt : p<Side.home t) (mark : p%12=5) (le : i≤415)
    (cap : oddMoves p j≤oddMoves (Side.home t) i+6) :
    (collatzStep^[j]) p=(collatzStep^[i]) (Side.home t) ↔
      t%2^238=index ∧ p=visitor t ∧ i=415 ∧ j=430 := by
  constructor
  · intro hit
    have yes : Side.By t 6 415 := ⟨p,lt,mark,i,le,j,hit,cap⟩
    have seg := (last ((short_class t).mpr prefixBits)).mp yes
    obtain ⟨who,left,right,_⟩ := only seg lt mark le cap hit
    exact ⟨(full_class _).mp seg,who,left,right⟩
  rintro ⟨row,rfl,rfl,rfl⟩
  exact (record row).2.2.1

theorem first_at (row : t%2^238=index) (h : ℕ) : Side.By t 6 h ↔ 415≤h :=
  early ((full_class _).mpr row)

theorem charge (row : t%2^238=index) (d : ℕ) : Side.By t d 415 ↔ 6≤d :=
  price_at_first ((full_class _).mpr row)

theorem choice (prefixBits : t%2^237=index%2^237) :
    Side.By t 6 415 ↔ t%2^238=index := by
  rw [last ((short_class t).mpr prefixBits),full_class]

theorem selected_first {k : ℕ} (pick : Side.selected 158 k t) :
    (∀ h, Side.By t 6 h ↔ 415≤h) ∧ (∀ d, Side.By t d 415 ↔ 6≤d) := by
  have law := (full_class t).mp (restrict pick (by decide : 80≤Side.width 158))
  exact ⟨first_at law,charge law⟩

theorem same_parities (prefixBits : t%2^237=index%2^237) :
    Carry.Same 249 (Side.home t) (Side.home index) := by
  rw [Carry.same_iff]
  have same : t ≡ index [MOD 2^237] := prefixBits
  have high : 8957952*t ≡ 8957952*index [MOD 2^249] := by
    have both := same.mul_left' 8957952
    exact both.of_dvd (by decide +kernel)
  exact high.add_left _

theorem odd_half (u : ℕ) : ¬Side.By (index+2^237*(2*u+1)) 6 415 := by
  rw [decide_bit];omega

end CollatzMarks.First158
