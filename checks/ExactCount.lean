import CollatzMarks.Thin

/-! An executable version of the binomial count. The recurrence needs only
the current binomial coefficient and a running total. -/

namespace CollatzMarks.Thin

open Finset
open private count_le from CollatzMarks.Window
open private widths widths_correct from CollatzMarks.SplitCover

private def accumulate (n cut first : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | j+1 =>
    let (c,a) := accumulate n cut first j
    (c*(n-j)/(j+1), a + if cut≤first+j then c else 0)

private theorem accumulate_spec (n cut first j : ℕ) :
    accumulate n cut first j =
      (n.choose j, ∑ i ∈ Finset.range j, if cut≤first+i then n.choose i else 0) := by
  induction j with
  | zero => simp [accumulate]
  | succ j ih =>
    rw [accumulate,ih,Finset.sum_range_succ]
    simp only [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]

def width (r i : ℕ) := (accumulate (8*r) (5*r+5) i (8*r+1)).2

theorem width_exact (r a : ℕ) : width r (odds 11 a) = (remaining a r).card := by
  rw [width,accumulate_spec,remaining_exact]

private theorem lookup (a : ℕ) :
    Route.cachedWidth Refined.row widths (Refined.row a) = Route.columnCount (Refined.row a) := by
  unfold Route.cachedWidth
  split
  · next e he =>
    have hr : Refined.row e.1 = Refined.row a := eq_of_beq (List.find?_some
      (p := fun f : ℕ × ℕ ↦ Refined.row f.1 == Refined.row a) he)
    rw [←hr]
    exact (widths_correct e (List.mem_of_find?_eq_some he)).symm
  · rfl

def fast (r : ℕ) :=
  (((List.range 2048).filter (fun d => decide (DyadicCandidate d))).map
    (fun d => Route.cachedWidth Refined.row widths (Refined.row d) * width r (odds 11 d))).sum

theorem fast_exact (r : ℕ) : fast r = children r := by
  unfold fast children
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  rw [lookup,width_exact]

/-- Every retained cell in round 44, counted with integer arithmetic. -/
def total44 : ℕ :=
  2463128543635093067173222597881339880710172747502140913954690477190604506650413212601770467757582327305708

private def weights : List ℕ := [
  901873630189794582393665264258049470016065496816255899586863429900712615173935152741322513527052232,
  1609324412193418604581007550452962777298925532483036560800931378342727735764214711549674951787574882,
  2837766080168703728379183303225525419402496447129229336862568746180025309502374565604488487991893282,
  4945016018310923594586823248366152105472468093022313868106762077162466532145525699867745553942377922,
  8516080798979418329686793231734237023850587981482350249299211844170878375098041362512349131354649602,
  14494908954492579969513258128130803440226076582616199039022934560147083051556419858303692999597922642,
  24384699888424125539151019610892041121448689306296249668641122511385917854720654964123961052331156242,
  40547865668506278373111241735703317630312511593504690623017116252589685182280113831098876750454873842,
  66648385224490791838321081907620786363144461657293136016009461701348361311227980742213925803721321522,
  108294067163083728764427959240753806326560146685543817268063424660029484252269797798919555543124403482,
  173954412409332446837705955620000027582748380014756570191009818813862495604569304983214563015467948762,
  276251327104575014850421674616651749105070627592877888150672679270921172711412740089181422483249559162]

private def at44 (a : ℕ) := weights[a]?.getD 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prices : ∀ i : Fin 12, width 44 i.val = at44 i.val := by
  intro i
  fin_cases i <;> as_aux_lemma => decide +kernel

private def compressed :=
  (((List.range 2048).filter (fun d => decide (DyadicCandidate d))).map
    (fun d => Route.cachedWidth Refined.row widths (Refined.row d) * at44 (odds 11 d))).sum

private theorem compressed_exact : fast 44 = compressed := by
  unfold fast compressed
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  have cap := count_le 11 d
  exact congrArg (fun z => Route.cachedWidth Refined.row widths (Refined.row d) * z)
    (prices ⟨_, Nat.lt_succ_of_le cap⟩)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem exact_total : children 44 = total44 := by
  rw [← fast_exact,compressed_exact]
  decide +kernel

theorem parent_share :
    26849 * 2^352 < 100000 * children 44 ∧ 100000 * children 44 < 26850 * 2^352 := by
  rw [exact_total]
  decide +kernel

#print axioms exact_total
#print axioms parent_share

end CollatzMarks.Thin
