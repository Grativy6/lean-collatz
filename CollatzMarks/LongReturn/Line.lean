import CollatzMarks.LongReturn.Preserve

/-! The line and the cheaper partners each carry all positive
orbit components. A meeting transfers the remaining question. -/
namespace CollatzMarks.LongReturn
open Mirror

structure Line (r R : ℕ) where
  v : ℕ
  p : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  time : ℕ
  paths : ∀ i, Return (v+2^a*3^b*i) r R (p+3*2^c*i) time

namespace Line
variable {r R : ℕ} (l : Line r R)

def parameter (i : ℕ) := l.v+2^l.a*3^l.b*i
def original (i : ℕ) := start (l.parameter i)
def partner (i : ℕ) := l.p+3*2^l.c*i

theorem ticket (i : ℕ) :
    Return (l.parameter i) r R (l.partner i) l.time := l.paths i

theorem formula (i : ℕ) :
    l.original i=start l.v+2^(l.a+12)*3^l.b*i := by
  unfold original parameter start
  rw [pow_add];ring

theorem transfer (i : ℕ) : Meet (l.original i) (l.partner i) :=
  ⟨_,_,(l.paths i).fresh.1⟩

theorem same_tail (i : ℕ) : ReachesOne (l.original i) ↔ ReachesOne (l.partner i) :=
  (l.transfer i).reachesOne_iff

/-- After any fixed starting index, every positive orbit still
has a representative among the certified partners and originals. -/
theorem carries {x : ℕ} (pos : 0<x) (B : ℕ) :
    ∃ i≥B, Meet (l.original i) x ∧ Meet (l.partner i) x := by
  obtain ⟨i,le,_,hit⟩ := Progression.meets_every_address pos (l.a+12) l.b (start l.v) B
  rw [←l.formula] at hit
  exact ⟨i,le,hit,(l.transfer i).symm.trans hit⟩

theorem complete (B : ℕ) : CollatzTarget ↔ ∀ i≥B, ReachesOne (l.partner i) := by
  constructor
  · intro all i _
    have := (l.ticket i).mark
    exact all _ (by omega)
  intro check x pos
  obtain ⟨i,le,_,hit⟩ := l.carries pos B
  exact hit.reachesOne_iff.mp (check i le)

/-- Arbitrarily fine, fixed low digits of the index can be held
constant. The selected subline still visits every component. -/
theorem refine_index {x : ℕ} (pos : 0<x) (i k h B : ℕ) :
    ∃ j≥B, Meet (l.original (i+2^k*3^h*j)) x := by
  obtain ⟨j,le,_,hit⟩ := Progression.meets_every_address pos (l.a+12+k) (l.b+h)
    (l.original i) B
  refine ⟨j,le,?_⟩
  have eq : l.original (i+2^k*3^h*j)=l.original i+2^(l.a+12+k)*3^(l.b+h)*j := by
    rw [formula,formula,pow_add 2 (l.a+12) k,pow_add 3];ring
  rwa [eq]

end Line

/-- Every finite mixed address compatible with the requested rise
contains a complete line. There is no common upper bound on the
number represented by the displayed digits. -/
theorem within {v r : ℕ} (pos : 0<r) (rise : 2^r∣raised v+1) (b d B : ℕ) :
    ∃ l : Line r (r+d), ∀ i, B<l.original i ∧
      l.parameter i ≡ v [MOD 2^b*3^(d+8)] ∧ 2^r∣raised (l.parameter i)+1 := by
  obtain ⟨w,p,a,hi,_,ok⟩ := preserve pos rise b d B
  let l : Line r (r+d) := ⟨w,p,max r b,prefixLen (r+d)+d+10,
    prefixLen (r+d)+(a+(max r b-r+4))+2,duration (r+d) a,fun i => (ok i).2.2⟩
  refine ⟨l,fun i => ⟨?_,(ok i).1,(ok i).2.1⟩⟩
  rw [Line.formula]
  exact hi.trans_le (Nat.le_add_right ..)

end CollatzMarks.LongReturn
