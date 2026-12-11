import CollatzMarks.Route
import CollatzMarks.MarkSieve
import Mathlib.Data.List.Sort

/-! Replayable witnesses and the surviving Cartesian residue grid.
F is a forward shortcut, E its even predecessor, and O its odd predecessor. -/
namespace CollatzMarks.Route

def families : List Family := [
  ⟨8, 9, 53, "FFFOEO"⟩,
  ⟨8, 27, 149, "FFFOEOEO"⟩,
  ⟨128, 3, 113, "FFFFFFFOEEEEO"⟩,
  ⟨128, 3, 161, "FFFFF"⟩,
  ⟨128, 3, 305, "FFFFFFFEEO"⟩,
  ⟨128, 3, 329, "FFFFFFFOEO"⟩,
  ⟨8, 81, 437, "FFFOEOEOEO"⟩,
  ⟨256, 3, 89, "FFFFFFFFEEO"⟩,
  ⟨256, 3, 209, "FFFFFF"⟩,
  ⟨256, 3, 617, "FFFFFFFFOEO"⟩,
  ⟨256, 3, 665, "FFFFFF"⟩,
  ⟨4, 243, 161, "OOOEEO"⟩,
  ⟨4, 243, 449, "OOEOEO"⟩,
  ⟨512, 3, 65, "FFFFFFFFFEEO"⟩,
  ⟨512, 3, 593, "FFFFFFF"⟩,
  ⟨512, 3, 833, "FFFFFFFFFOEEO"⟩,
  ⟨512, 3, 893, "FFFFFFFFFOEO"⟩,
  ⟨512, 3, 1049, "FFFFFFF"⟩,
  ⟨512, 3, 1121, "FFFFFFFFFOEO"⟩,
  ⟨512, 3, 1217, "FFFFFFF"⟩,
  ⟨512, 3, 1409, "FFFFFFF"⟩,
  ⟨8, 243, 1025, "FFFEEOOOOOEO"⟩,
  ⟨8, 243, 1301, "FFFOEOEOEOEO"⟩,
  ⟨4, 729, 2429, "OOOOEEO"⟩,
  ⟨4, 729, 2861, "OOOEOEO"⟩,
  ⟨1024, 3, 281, "FFFFFFFF"⟩,
  ⟨1024, 3, 473, "FFFFFFFFFFEEO"⟩,
  ⟨1024, 3, 953, "FFFFFFFFFFEEO"⟩,
  ⟨1024, 3, 1277, "FFFFFFFFFFOEO"⟩,
  ⟨1024, 3, 1505, "FFFFFFFFFFOEO"⟩,
  ⟨1024, 3, 1721, "FFFFFFFF"⟩,
  ⟨1024, 3, 1985, "FFFFFFFF"⟩,
  ⟨1024, 3, 2009, "FFFFFFFFFFOOEEEEO"⟩,
  ⟨1024, 3, 2177, "FFFFFFFF"⟩,
  ⟨1024, 3, 2489, "FFFFFFFFFFOEEEEO"⟩,
  ⟨1024, 3, 2681, "FFFFFFFFFFOEO"⟩,
  ⟨1024, 3, 2777, "FFFFFFFF"⟩,
  ⟨1024, 3, 2873, "FFFFFFFF"⟩,
  ⟨1024, 3, 2897, "FFFFFFFF"⟩,
  ⟨8, 729, 809, "FFFEEOOOOOOEO"⟩,
  ⟨2048, 3, 185, "FFFFFFFFF"⟩,
  ⟨2048, 3, 257, "FFFFFFFFF"⟩,
  ⟨2048, 3, 521, "FFFFFFFFFFFOEEEEO"⟩,
  ⟨2048, 3, 761, "FFFFFFFFFFFEEO"⟩,
  ⟨2048, 3, 1241, "FFFFFFFFF"⟩,
  ⟨2048, 3, 1793, "FFFFFFFFFFFOOEO"⟩,
  ⟨2048, 3, 1913, "FFFFFFFFFFFOEO"⟩,
  ⟨2048, 3, 2057, "FFFFFFFFF"⟩,
  ⟨2048, 3, 2561, "FFFFFFFFF"⟩,
  ⟨2048, 3, 3521, "FFFFFFFFF"⟩,
  ⟨2048, 3, 3581, "FFFFFFFFFFFOEO"⟩,
  ⟨2048, 3, 3593, "FFFFFFFFFFFEEO"⟩,
  ⟨2048, 3, 3809, "FFFFFFFFFFFOEO"⟩,
  ⟨2048, 3, 4097, "FFFFFFFFFFFEEO"⟩,
  ⟨2048, 3, 4745, "FFFFFFFFFFFOEO"⟩,
  ⟨2048, 3, 4865, "FFFFFFFFFFFEEO"⟩,
  ⟨2048, 3, 5369, "FFFFFFFFF"⟩,
  ⟨4, 2187, 917, "OOOEOEOEO"⟩,
  ⟨4, 2187, 1457, "OOOOOEEO"⟩,
  ⟨4, 2187, 4025, "OEOEOOOEO"⟩,
  ⟨4, 2187, 6317, "OOOOEEOEO"⟩,
  ⟨64, 243, 11957, "FFFFFFEEEEOEOOOOEO"⟩,
  ⟨8, 2187, 3401, "FFFEEOOOOOOOEO"⟩,
  ⟨8, 2187, 4709, "FFFOEEEOEOOOOEO"⟩,
  ⟨8, 2187, 5801, "FFFEEOOOEOOOOEO"⟩,
  ⟨8, 2187, 7289, "FFFEEOOOOOOOEEO"⟩,
  ⟨8, 2187, 7853, "FFFOEEEOOEOOOEO"⟩,
  ⟨8, 2187, 8945, "FFFEEOOOOEOOOEO"⟩,
  ⟨8, 2187, 16361, "FFFEEOOOOOOEOEO"⟩,
  ⟨64, 729, 29237, "FFFFFFEEEEOEOOOOOEO"⟩,
  ⟨512, 243, 30425, "FFFFFFFFFEEEEOEOOEOOOOEO"⟩,
  ⟨64, 2187, 44789, "FFFFFFEEEEOEOOOOOEOEO"⟩,
  ⟨64, 2187, 70709, "FFFFFFEEEEOEOOOOOOEEO"⟩,
  ⟨64, 2187, 101813, "FFFFFFEEEEOEOOOOOOEO"⟩,
  ⟨64, 2187, 132917, "FFFFFFEEEEEEOOOOOOOEO"⟩,
  ⟨1024, 243, 230657, "FFFFFFFFFFEEEEOEOOOEOOOOEO"⟩,
  ⟨512, 729, 265433, "FFFFFFFFFEEEEOEOOEOOOOOEO"⟩]

theorem all_families_valid : ∀ f ∈ families, f.valid := by
  have checked : families.all (fun f ↦ decide f.valid) = true := by decide +kernel
  exact fun f hf ↦ of_decide_eq_true (List.all_eq_true.mp checked f hf)

private def Family.column (f : Family) : ℕ × ℕ := (f.ternary, f.residue % f.ternary)

/-- Ternary tests belonging to a fixed binary residue. Ordering and
deduplication allow rows with the same constraints to share their count. -/
def rowColumns (d : ℕ) : List (ℕ × ℕ) :=
  let selected := families.filter (fun f ↦ d % f.binary == f.residue % f.binary)
  (selected.map Family.column).dedup.insertionSort (fun a b ↦
    a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

private theorem member_row {d : ℕ} {c : ℕ × ℕ} (h : c ∈ rowColumns d) :
    ∃ f ∈ families, d % f.binary = f.residue % f.binary ∧ f.column = c := by
  simp only [rowColumns, List.mem_insertionSort, List.mem_dedup, List.mem_map, List.mem_filter,
    beq_iff_eq] at h
  obtain ⟨f, ⟨hf, hd⟩, rfl⟩ := h
  exact ⟨f, hf, hd, rfl⟩

def survivingColumn (row : List (ℕ × ℕ)) (t : ℕ) : Bool :=
  decide (TernaryCandidate t) && !(row.any (fun r ↦ t % r.1 == r.2))

def Survivor (n : ℕ) : Prop :=
  DyadicCandidate (n % 2048) ∧ survivingColumn (rowColumns (n % 2048)) (n % 2187) = true

theorem least_survives {n : ℕ} (h : LeastFailingReturn n) : Survivor n := by
  refine ⟨(dyadic_period n).mpr h.dyadic_candidate, ?_⟩
  have ht := (ternary_period n).mpr h.ternary_candidate
  simp only [survivingColumn, decide_eq_true ht, Bool.true_and, Bool.not_eq_true',
    List.any_eq_false]
  intro c hc he
  obtain ⟨f, hf, hb, rfl⟩ := member_row hc
  exact (f.excludes (all_families_valid f hf) hb (eq_of_beq he)) h

/-- The remaining global obligation can still be met by hitting one or
joining the orbit of a smaller checkpoint. -/
theorem collatz_iff_surviving_meetings : CollatzTarget ↔
    ∀ n, Survivor n → ReachesOne n ∨ ∃ p < n, p % 12 = 5 ∧ Meet n p := by
  constructor
  · intro h n hs
    have ht : TernaryCandidate (n % 2187) :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp hs.2).1
    have h3 := ((ternary_period n).mp ht).1
    exact Or.inl (h n (by omega))
  · intro h
    apply collatz_of_no_least_failing_return
    intro n hf
    obtain ⟨t, ht⟩ | ⟨p, hp, h5, hm⟩ := h n (least_survives hf)
    · exact hf.avoids_one t ht
    · exact hf.no_smaller_meeting hp h5 hm

/-- Number of surviving ternary coordinates in this row. -/
def columnCount (r : List (ℕ × ℕ)) := (List.range 2187).countP (survivingColumn r)

/-- The count sums over all eligible binary coordinates. Each passing pair
is one address in the common period by `unique_paired_residue`. -/
def countGrid (row : ℕ → List (ℕ × ℕ)) : ℕ :=
  let rows := ((List.range 2048).filter (fun d ↦ decide (DyadicCandidate d))).map row
  (rows.map columnCount).sum

def addressCount : ℕ := countGrid rowColumns

/-- Representatives of the nine row patterns, with their verified widths.
Using the shared width avoids replaying the same 2,187 tests for each row. -/
private def widths : List (ℕ × ℕ) :=
  [(1,0), (41,566), (125,285), (217,554), (253,0), (257,0), (729,0), (1281,557), (2037,269)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem checked_widths : ∀ e ∈ widths, columnCount (rowColumns e.1) = e.2 := by
  intro e he
  simp only [widths, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h | h | h | h | h | h | h
  all_goals subst e; as_aux_lemma => decide +kernel

def cachedWidth (row : ℕ → List (ℕ × ℕ)) (entries : List (ℕ × ℕ)) (r : List (ℕ × ℕ)) : ℕ :=
  match entries.find? (fun e ↦ row e.1 == r) with
  | some e => e.2
  | none => columnCount r

/-- Apply a cache of previously verified column counts to any refinement
on the same binary and ternary periods. Unlisted rows are counted directly. -/
theorem countGrid_cached {row : ℕ → List (ℕ × ℕ)} {entries : List (ℕ × ℕ)}
    (checked : ∀ e ∈ entries, columnCount (row e.1) = e.2) :
    countGrid row = ((((List.range 2048).filter (fun d ↦ decide (DyadicCandidate d))).map row).map
      (cachedWidth row entries)).sum := by
  have eq (r : List (ℕ × ℕ)) : cachedWidth row entries r = columnCount r := by
    unfold cachedWidth
    split
    · next e he =>
        have hr : row e.1 = r := eq_of_beq (List.find?_some (p := fun f : ℕ × ℕ ↦ row f.1 == r) he)
        rw [← hr]
        exact (checked e (List.mem_of_find?_eq_some he)).symm
    · rfl
  unfold countGrid
  rw [show cachedWidth row entries = columnCount from funext eq]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem surviving_address_count : addressCount = 44697 := by
  rw [addressCount, countGrid_cached checked_widths]
  decide +kernel

end CollatzMarks.Route
