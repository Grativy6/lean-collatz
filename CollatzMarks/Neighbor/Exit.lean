import CollatzMarks.Neighbor.Totals

/-! Every eliminated address is handled independently of its
higher digits. The remaining statement still quantifies over all
natural indices and is equivalent to ordinary Collatz. -/
namespace CollatzMarks.Neighbor
open LocalFloor Across Thin Finset
variable {a t n : ℕ}

theorem active (x : Label) : x∈Neighbor.remaining ↔ x∈live ∧ ¬picked x := by
  rw [Neighbor.remaining,mem_sdiff,taken,mem_filter]
  exact ⟨fun h => ⟨h.1,fun y => h.2 ⟨h.1,y⟩⟩,fun h => ⟨h.1,fun y => h.2 y.2⟩⟩

theorem only_open (n : ℕ) : label n∈openCells ↔ key n∈Neighbor.remaining ∧ ¬MovingCut.By n 7 := by
  have sm : suffix n∈range 729 := mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [openCells,mem_sdiff,Seventh.survives,Neighbor.remaining,mem_sdiff,clipped,mem_product]
  change (_ ∧ ¬ (key n∈taken ∧ suffix n∈range 729)) ↔ _
  rw [and_iff_left sm]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem least (bad : LeastFailingReturn n) : label n∈openCells := by
  obtain ⟨m,no⟩ := (Seventh.survives n).mp (Seventh.least bad)
  refine (only_open n).mpr ⟨(active _).mpr ⟨m,?_⟩,no⟩
  intro hit
  obtain ⟨p,low,tag,there⟩ := resolve bad.at_five hit
  exact bad.no_smaller_meeting low tag there

theorem busiest (t : ℕ) :
    let n := start 231413 t
    ∃ p<n, p%12=5 ∧ (8*p+13=n ∨ 2*p=n+5) ∧ Meet n p :=
  odd_line (by unfold start;omega)

theorem every_depth (low : a < 4478976) (ok : key a∈Neighbor.remaining) (d : ℕ) :
    ∃ k < 729*2^d, label (start a k)∈openCells ∧
      start a (k%2^d) ∈ ClockGap.remainingCells d := by
  obtain ⟨k,small,⟨pass,_⟩,early⟩ := Seventh.any_depth low ((active _).mp ok).1 d
  have old := (Seventh.survives _).mp pass
  exact ⟨_,small,(only_open _).mpr ⟨by rwa [fixed],old.2⟩,early⟩

def remains (a d t : ℕ) :=
  label (start a t)∈openCells ∧ start a (t%2^d) ∈ ClockGap.remainingCells d

theorem coverage : CollatzTarget ↔ ∀ a < 4478976, key a∈Neighbor.remaining →
    ∀ t, ∃ d, ¬remains a d t := by
  constructor
  · intro all a small ok t
    obtain ⟨d,out⟩ := ClockGap.coverage.mp all a small ((active _).mp ok).1 t
    exact ⟨d,fun yes => out yes.2⟩
  intro leave
  apply SievePath.conclude
  intro a small t cand _
  by_cases old : covered (start a t)
  · exact .inr (LocalFloor.smaller old)
  have liveA := (LocalFloor.read _).mpr ⟨cand,old⟩
  by_cases test : picked (key (start a t))
  · exact .inr (resolve (marked liveA) test)
  have keep := (active _).mpr ⟨liveA,test⟩
  by_cases hit : MovingCut.By (start a t) 7
  · obtain ⟨p,lt,m,i,_,j,go,_⟩ := hit
    exact .inr ⟨p,lt,m,i,j,go.symm⟩
  have mem := (only_open _).mpr ⟨keep,hit⟩
  rw [fixed] at keep
  obtain ⟨d,no⟩ := leave a small keep t
  exact Across.wins_early (d:=d) small ((active _).mp keep).1 (fun yes => no ⟨mem,yes.2⟩)

end CollatzMarks.Neighbor
