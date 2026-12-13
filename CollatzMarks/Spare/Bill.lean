import CollatzMarks.Spare.Change
import CollatzMarks.Spare.Slope

/-! At the five labels nothing arrived earlier, even with ten
extra odd moves. The ninth move is the precise threshold when
a qualifying spare edge is open. -/
namespace CollatzMarks.Spare
open Entrance Halving
open Second (Later)
variable {n r s d : ℕ}

def tags : List ℕ := [10456,12301,14454,16530,19221]

theorem Gain.member (g : Gain n r s) : n%19683 ∈ tags := by
  rw [labels] at g
  simp [tags] at *
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7000 in
private theorem negative_table : ∀ x ∈ tags, ∀ j ∈ List.range 3,
    flags 10 17 (x+19683*j)=false := by decide +kernel

theorem absent (q : Stage n r s) (member : n%19683 ∈ tags) (cap : d≤10) :
    ¬Later n r d := by
  have high : 564≤n := by
    have bound : ∀ x∈tags, 564≤x := by decide
    exact (bound _ member).trans (Nat.mod_le _ _)
  let u := n%59049
  have lo : u%19683=n%19683 := Nat.mod_mod_of_dvd _ (by decide)
  have eq : u=n%19683+19683*(u/19683) := by rw [←lo];exact (Nat.mod_add_div ..).symm
  have small : u/19683 < 3 := by
    have : u<59049 := Nat.mod_lt _ (by decide)
    omega
  have test := negative_table _ member _ (List.mem_range.mpr small)
  rw [←eq] at test
  have same : flags 10 17 n=flags 10 17 u := by
    unfold flags
    rw [show 3^10=59049 by decide];unfold u;rw [Nat.mod_mod]
  intro yes
  have old := ((earlier q cap).mp yes).more cap
  have seen := (low_floor q high (by decide)).mp old
  rw [same,test] at seen
  contradiction

theorem exactly (q : Stage n r s) (high : 4≤r) (long : 7≤r+s) (cap : d≤10) :
    (Extra n r s d ∧ ¬Later n r d) ↔ 9≤d ∧ Double n r s ∧ Gain n r s := by
  rw [change q cap]
  constructor
  · rintro ⟨old|drop|⟨both,near|short|⟨enough,g⟩⟩,miss⟩
    · exact (miss old).elim
    · omega
    · omega
    · omega
    exact ⟨enough,both,g⟩
  rintro ⟨enough,both,g⟩
  exact ⟨.inr (.inr ⟨both,.inr (.inr ⟨enough,g⟩)⟩),absent q g.member cap⟩

theorem bill (q : Stage n r s) (high : 4≤r) (long : 7≤r+s)
    (g : Gain n r s) (cap : d≤10) :
    Extra n r s d ↔ 9≤d ∧ Double n r s := by
  simpa only [and_iff_left (absent q g.member cap),and_iff_left g] using exactly q high long cap

theorem Extra_mono (hit : Extra n r s d) {e : ℕ} (le : d≤e) : Extra n r s e := by
  obtain ⟨p,pos,lt,j,b,t,go,paid⟩ := hit
  exact ⟨p,pos,lt,j,b,t,go,by omega⟩

theorem minimum (q : Stage n r s) (high : 4≤r) (long : 7≤r+s)
    (g : Gain n r s) (both : Double n r s) (d : ℕ) :
    Extra n r s d ↔ 9≤d := by
  constructor
  · intro hit
    by_contra! low
    exact low.not_ge ((bill q high long g (by omega : d≤10)).mp hit).1
  exact Extra_mono ((bill q high long g (by decide : 9≤10)).mpr ⟨le_rfl,both⟩)

theorem seven (q : Stage n 7 s) (live : 2≤s) (tag : n%19683=12301)
    (both : Double n 7 s) (d : ℕ) : Extra n 7 s d ↔ 9≤d :=
  minimum q (by decide) (by omega) (labels.mpr (.inr (.inr (.inr ⟨rfl,live,tag⟩)))) both d

end CollatzMarks.Spare
