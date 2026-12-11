import CollatzMarks.RouteData

/-! Extra digits select the route within an address. A parent is excluded
only when every child reaches a smaller five-modulo-twelve checkpoint. -/
namespace CollatzMarks.Refined
open Route

structure Cover where
  binary : ℕ
  ternary : ℕ
  residue : ℕ
  routes : List String
deriving Repr

def Cover.modulus (f : Cover) := f.binary * f.ternary

def Cover.child (f : Cover) (j : Fin f.routes.length) : Line :=
  ⟨f.modulus*f.routes.length, f.residue+f.modulus*j.val⟩

private def childOK (f : Cover) (j : Fin f.routes.length) : Bool :=
  let l := f.child j
  match walk l f.routes[j].toList with
  | none => false
  | some d => decide (d.stride ≤ l.stride ∧ d.start < l.start ∧ d.stride%12=0 ∧ d.start%12=5)

def Cover.valid (f : Cover) : Prop :=
  f.binary ∣ 2048 ∧ f.ternary ∣ 2187 ∧ Nat.Coprime f.binary f.ternary ∧
  f.residue < f.modulus ∧ 0 < f.routes.length ∧ ∀ j : Fin f.routes.length, childOK f j = true

instance (f : Cover) : Decidable f.valid := by unfold Cover.valid; infer_instance

theorem Cover.smaller_checkpoint {f : Cover} (h : f.valid) (q : ℕ) :
    ∃ p < f.modulus*q+f.residue, p%12=5 ∧ Meet (f.modulus*q+f.residue) p := by
  let j : Fin f.routes.length := ⟨q%f.routes.length, Nat.mod_lt _ h.2.2.2.2.1⟩
  let t := q/f.routes.length
  have read := h.2.2.2.2.2 j
  have he : (f.child j).value t = f.modulus*q+f.residue := by
    change f.modulus*f.routes.length*t+(f.residue+f.modulus*(q%f.routes.length)) = _
    have hq : q%f.routes.length+f.routes.length*t=q := Nat.mod_add_div _ _
    calc _ = f.modulus*(q%f.routes.length+f.routes.length*t)+f.residue := by ring
         _ = _ := by rw [hq]
  simp only [childOK] at read
  cases hr : walk (f.child j) f.routes[j].toList with
  | none => rw [hr] at read; contradiction
  | some d =>
    rw [hr] at read
    obtain ⟨hscale,hbase,hd,hb⟩ := of_decide_eq_true read
    exact he ▸ smaller_of_walk hr hscale hbase hd hb t

theorem Cover.excludes {f : Cover} (h : f.valid) {n : ℕ}
    (hb : n%2048%f.binary = f.residue%f.binary)
    (ht : n%2187%f.ternary = f.residue%f.ternary) : ¬LeastFailingReturn n := by
  intro hf
  rw [Nat.mod_mod_of_dvd _ h.1] at hb
  rw [Nat.mod_mod_of_dvd _ h.2.1] at ht
  have hm : n ≡ f.residue [MOD f.modulus] :=
    (Nat.modEq_and_modEq_iff_modEq_mul h.2.2.1).mp ⟨hb,ht⟩
  have ha := (show n%f.modulus=f.residue%f.modulus from hm).trans (Nat.mod_eq_of_lt h.2.2.2.1)
  have hdiv := Nat.mod_add_div n f.modulus
  have he : f.modulus*(n/f.modulus)+f.residue=n := by omega
  obtain ⟨p,hp,h5,hmeet⟩ := f.smaller_checkpoint h (n/f.modulus)
  exact hf.no_smaller_meeting (he ▸ hp) h5 (he ▸ hmeet)

def covers : List Cover := [
  ⟨2048,3,2105,["FFFFFFFFFFFFOEEO","FFFFFFFFFFFFEEO"]⟩,
  ⟨64,2187,24053,["FFFFFFEEEEOEOOOOOOOEEO","FFFOEEEOOEOOEOOEO","FFFFFFEEEEEEOOOOOOOOEEO"]⟩,
  ⟨2048,243,360785,["FFFFFFFFFFFFOEO","FFFFFFFFFFFFEEOOOOOOEEOOEOOOEO"]⟩,
  ⟨2048,243,489209,["FFFFFFFFFFFFFEEO","FFFFFFFFFFFFEEEEOEOOEOOEOOOOEO","FFFFFFFFFFFFFOOEEEEO","FFFFFFFFFFF"]⟩,
  ⟨1024,729,341249,["FFFFFFFFFFEEEEOEOOOEOOOOOEO"]⟩,
  ⟨512,2187,58073,["FFFFFFFFFEEEEOEOOEOOOOOOEO"]⟩,
  ⟨512,2187,81113,["FFFFFFFFFEEEEOEOOEOOOEOOOEO"]⟩,
  ⟨512,2187,141017,["FFFFFFFFFEEEEOEOOEOOOOOEOEO"]⟩,
  ⟨512,2187,306905,["FFFFFFFFFEEEEOEOOEOOOOOOEEO"]⟩,
  ⟨512,2187,573053,["FFFFFFFFFEEOOOOOEEOEOOOOOEO"]⟩,
  ⟨512,2187,928985,["FFFFFFFFFEEEEOEOEEOOOOOOOEO"]⟩,
  ⟨2048,729,102137,["FFFFFFFFFFFFEEEEOEOOEOOEOOOOOEO","FFFFFFFFFFFFFEEO","FFFFFFFFFFF","FFFFFFFFFFFFFOOEEEEO"]⟩,
  ⟨2048,729,471377,["FFFFFFFFFFFFOEO","FFFFFFFFFFFFEEOOOOOOEEOOEOOOOEO"]⟩,
  ⟨1024,2187,9473,["FFFFFFFFFFEEEEOEOOOEOOOOOOEEO"]⟩,
  ⟨1024,2187,903425,["FFFFFFFFFFEEEEOEOOOEOOOEOOOEO"]⟩,
  ⟨1024,2187,1412861,["FFFFFFFFFFEEOOOOOOEEOEOOOOOEO"]⟩,
  ⟨1024,2187,1751297,["FFFFFFFFFFEEEEOEOOEEOOOOOOOEO"]⟩,
  ⟨1024,2187,2000129,["FFFFFFFFFFEEEEOEOOOEOOOOOOEO"]⟩,
  ⟨1024,2187,2083073,["FFFFFFFFFFEEEEOEOOOEOOOOOEOEO"]⟩,
  ⟨2048,2187,4433,["FFFFFFFFFFFFOEO","FFFFFFFFFFFFEEOOOOOOOEEEOEOOOOOEO"]⟩,
  ⟨2048,2187,139601,["FFFFFFFFFFFFOEO","FFFFFFFFFFFFEEOOOOOOEEOOEOOOOOEEO"]⟩,
  ⟨2048,2187,268025,["FFFFFFFFFFFFFEEO","FFFFFFFFFFFFEEEEOEOOEOOEOOOOOOEO","FFFFFFFFFFFFFOOEEEEO","FFFFFFFFFFF"]⟩,
  ⟨2048,2187,1410809,["FFFFFFFFFFFFFOOEEEEO","FFFFFFFFFFF","FFFFFFFFFFFFFEEO","FFFFFFFFFFFFEEEEOEOOEOOEOOOEOOOEO"]⟩,
  ⟨2048,2187,1586177,["FFFFFFFFFFFFFOOEO","FFFFFFFFFFF","FFFFFFFFFFFFFEEO","FFFFFFFFFFFFEEEEOEOOEEOOEOOOOOOEO"]⟩,
  ⟨2048,2187,1972733,["FFFFFFFFFFFEEOOOOOOOEEOEOOOOOEO"]⟩,
  ⟨2048,2187,2062673,["FFFFFFFFFFFFEEOOOOOOEEOOEOEOOOOEO","FFFFFFFFFFFFOEO"]⟩,
  ⟨2048,2187,2130257,["FFFFFFFFFFFFOEO","FFFFFFFFFFFFEEOOOOOOEEOOEOOOOOEO"]⟩,
  ⟨2048,2187,2258681,["FFFFFFFFFFFFFEEO","FFFFFFFFFFFFEEEEOEOOEOEEOOOOOOOEO","FFFFFFFFFFFFFOOEEEEO","FFFFFFFFFFF"]⟩,
  ⟨2048,2187,2590457,["FFFFFFFFFFFFFOOEEEEO","FFFFFFFFFFF","FFFFFFFFFFFFFEEO","FFFFFFFFFFFFEEEEOEOOEOOEOOOOOEOEO"]⟩,
  ⟨2048,2187,2756345,["FFFFFFFFFFFFEEEEOEOOEOOEOOOOOOEEO","FFFFFFFFFFFFFOOEEEEO","FFFFFFFFFFF","FFFFFFFFFFFFFEEO"]⟩,
  ⟨2048,2187,4120913,["FFFFFFFFFFFFOEO","FFFFFFFFFFFFEEOOOOOOEEOEEOOOOOOEO"]⟩,
  ⟨2048,2187,4452689,["FFFFFFFFFFFFOEO","FFFFFFFFFFFFEEOOOOOOEEOOEOOOOEOEO"]⟩]

theorem covers_valid : ∀ f ∈ covers, f.valid := by
  have checked : covers.all (fun f ↦ decide f.valid) = true := by decide +kernel
  exact fun f hf ↦ of_decide_eq_true (List.all_eq_true.mp checked f hf)

private def Cover.column (f : Cover) := (f.ternary, f.residue%f.ternary)

/-- The classifier still takes one binary and one ternary coordinate from
the original period, irrespective of how many routes proved each removal. -/
def row (d : ℕ) : List (ℕ × ℕ) :=
  let extra := covers.filter (fun f ↦ d%f.binary == f.residue%f.binary)
  (rowColumns d ++ extra.map Cover.column).dedup.insertionSort (fun a b ↦
    a.1 < b.1 ∨ (a.1=b.1 ∧ a.2≤b.2))

def Candidate (n : ℕ) : Prop :=
  DyadicCandidate (n%2048) ∧ survivingColumn (row (n%2048)) (n%2187) = true

theorem least_is_candidate {n : ℕ} (h : LeastFailingReturn n) : Candidate n := by
  obtain ⟨hd,ht⟩ := Route.least_survives h
  have ok := (Bool.and_eq_true_iff.mp ht).1
  have prior := (Bool.and_eq_true_iff.mp ht).2
  refine ⟨hd, Bool.and_eq_true_iff.mpr ⟨ok,?_⟩⟩
  simp only [Bool.not_eq_true',List.any_eq_false] at prior ⊢
  intro c hc
  simp only [row,List.mem_insertionSort,List.mem_dedup,List.mem_append,List.mem_map,
    List.mem_filter,beq_iff_eq] at hc
  obtain hold | ⟨f,⟨hf,hb⟩,rfl⟩ := hc
  · exact prior c hold
  · intro bad
    exact f.excludes (covers_valid f hf) hb (eq_of_beq bad) h

theorem collatz_iff_refined_meetings : CollatzTarget ↔
    ∀ n, Candidate n → ReachesOne n ∨ ∃ p < n, p%12=5 ∧ Meet n p := by
  constructor
  · intro h n hc
    have ht : TernaryCandidate (n%2187) := of_decide_eq_true (Bool.and_eq_true_iff.mp hc.2).1
    have h3 := ((ternary_period n).mp ht).1
    exact Or.inl (h n (by omega))
  · intro h
    apply collatz_of_no_least_failing_return
    intro n hf
    obtain ⟨j,hj⟩ | ⟨p,hp,h5,hm⟩ := h n (least_is_candidate hf)
    · exact hf.avoids_one j hj
    · exact hf.no_smaller_meeting hp h5 hm

private def widths : List (ℕ × ℕ) :=
  [(1,0), (41,566), (125,284), (217,549), (253,0), (257,0), (337,548), (1021,285), (1025,565), (2037,268)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem widths_correct : ∀ e ∈ widths, columnCount (row e.1)=e.2 := by
  intro e he
  simp only [widths,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h | h | h | h | h | h | h | h | h | h
  all_goals subst e; as_aux_lemma => decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem remaining_addresses : countGrid row = 44074 := by
  rw [countGrid_cached widths_correct]
  decide +kernel

theorem cleared_addresses : Route.addressCount - countGrid row = 623 := by
  rw [Route.surviving_address_count,remaining_addresses]

/-- Address 236201 remains in the refined table, including every translate
by the original common period. -/
theorem candidate_at_236201 {n : ℕ} (h : n%4478976=236201) : Candidate n := by
  have hd : n%2048 = 236201%2048 := by
    rw [← h,Nat.mod_mod_of_dvd _ (by decide : 2048∣4478976)]
  have ht : n%2187 = 236201%2187 := by
    rw [← h,Nat.mod_mod_of_dvd _ (by decide : 2187∣4478976)]
  unfold Candidate
  rw [hd,ht]
  decide +kernel

end CollatzMarks.Refined
