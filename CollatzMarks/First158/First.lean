import CollatzMarks.First158.Cut
import CollatzMarks.ClockGap.LastBit

/-! At 158 rises and allowance six, no competing smaller
checkpoint arrives before ordinary step 415. The upper witness
is the previously established 9257 visitor. -/
namespace CollatzMarks.First158
open ClockGap Entrance
variable {p t k h : ℕ}

theorem narrow (mark : p%12=5) : Narrow 158 78 p := by
  have unit : p%3≠0 := by omega
  intro b e y hit div cost cap low
  exact reduce unit hit div cost cap low

theorem lower (seg : segmentAt 158 78 t) : ¬Side.By t 6 414 := by
  rintro ⟨p,lt,mark,hit⟩
  exact silence seg (by decide) (by decide) lt mark (narrow mark) hit

theorem first (pick : Side.selected 158 k t) : Side.By t 6 h ↔ 415≤h := by
  constructor
  · intro yes
    have no := lower (restrict pick (by decide : 78≤Side.width 158))
    by_contra! early
    exact no (by_later (by omega) yes)
  exact fun late => by_later late (at_158 pick).2.1

theorem clock (seg : segmentAt 158 80 t) :
    fresh (Side.home t) (visitor t) 415 := by
  have earlier : segmentAt 158 79 t :=
    ⟨seg.1,(pow_dvd_pow 2 (by decide : 79≤80)).trans seg.2⟩
  have read : reads 158 79=true := by decide +kernel
  exact (last_bit (by decide) (by decide) earlier).mpr ⟨read,seg⟩

theorem early (seg : segmentAt 158 80 t) : Side.By t 6 h ↔ 415≤h := by
  constructor
  · intro yes
    have pre : segmentAt 158 78 t :=
      ⟨seg.1,(pow_dvd_pow 2 (by decide : 78≤80)).trans seg.2⟩
    by_contra! small
    exact lower pre (by_later (by omega) yes)
  intro late
  have hit := (clock seg).1
  exact ⟨_,(smaller t).1,(smaller t).2,415,late,430,hit.1,hit.2.le⟩

end CollatzMarks.First158
