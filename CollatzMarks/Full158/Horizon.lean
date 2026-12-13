import CollatzMarks.Full158.Fall

/-! A growing transfer interval without a ternary condition.
The 78-halving result gives a second, sharper interval on long
rises when the falling segment is known. -/
namespace CollatzMarks.Full158
open ClockGap Entrance
variable {t p r d s h : ℕ}

theorem varying (seg : segmentAt r s t) (long : 3*s+18 ≤ r) (even : Even s)
    (dl : d ≤ 11) (lt : p < Side.home t) (mark : p%12=5) :
    Seen p (Side.home t) d (whenAt r s) ↔ Seen p (Side.home t) d 20 := by
  by_cases zero : s=0
  · subst s; exact climb seg.1 lt mark (by omega : d ≤ 12)
  have steps : 2 ≤ s := by obtain ⟨m,hm⟩ := even; omega
  apply transfer seg (by omega) even _ (by omega : d ≤ 12) lt mark
  intro b go cost
  have dst := (fall_at seg).1
  have rise : 2^r ≤ Side.turn t+1 := Nat.le_of_dvd (Nat.succ_pos _) seg.1
  have gap : 8*p < 5*(Side.turn t+1) := by
    clear * - lt; unfold Side.home at lt; unfold Side.turn; omega
  unfold Inherited
  rw [dst]
  exact routes (k:=5) (by omega) (by omega : 3*s+2*5+8 ≤ r) steps
    go (First158.top_div seg.1 dst) (by omega : Thin.odds b p ≤ r+14+5) rise gap (height_bound seg.1 dst)

def early (t d h : ℕ) :=
  d=11 ∧ ((t%243=53 ∧ 3 ≤ h) ∨ (t%243=150 ∧ 19 ≤ h))

theorem classification {n : ℕ} (dl : d ≤ 11)
    (reduce : ∀ p < Side.home t, p%12=5 → Seen p (Side.home t) d n →
      Seen p (Side.home t) d 20) (le : h ≤ n) :
    Side.By t d h ↔ early t d h := by
  rcases le_total h 20 with before|after
  · exact Allowance.early dl before
  have eq : Side.By t d h ↔ Side.By t d 20 := by
    constructor
    · rintro ⟨p,lt,mark,hit⟩
      exact ⟨p,lt,mark,reduce p lt mark (hit.extend le)⟩
    exact by_later after
  rw [eq,Allowance.early dl le_rfl]
  unfold early; omega

theorem rise_answers (rise : 2^r ∣ Side.turn t+1) (dl : d ≤ 11) (le : h ≤ 20+2*r) :
    Side.By t d h ↔ early t d h :=
  classification dl
    (fun _ lt mark => (climb rise lt mark (by omega : d ≤ 12)).mp) le

theorem growing_answers (seg : segmentAt r s t) (long : 3*s+18 ≤ r) (even : Even s)
    (dl : d ≤ 11) (le : h ≤ whenAt r s) :
    Side.By t d h ↔ early t d h :=
  classification dl
    (fun _ lt mark => (varying seg long even dl lt mark).mp) le

theorem fall_answers (seg : segmentAt r 78 t) (long : 156 ≤ r)
    (dl : d ≤ 11) (le : h ≤ whenAt r 78) :
    Side.By t d h ↔ early t d h :=
  classification dl
    (fun _ lt mark => (through_78 seg long (by omega : d ≤ 12) lt mark).mp) le

end CollatzMarks.Full158
