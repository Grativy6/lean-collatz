import NoShortWindow

/-! For the first representatives of the 6561 quotient classes, prove
a common forward meeting clock. The terminal companion proof is independent
of the separately computed lower bounds at k=592 and k=2565. -/
namespace CollatzMarks.Reverse.RoomA

private def finish (n y : ℕ) : Bool := y == 1 || (y < n && y % 12 == 5)
private def scan (n : ℕ) : ℕ → ℕ → Bool
  | 0, y => finish n y
  | fuel+1, y =>
    if finish n y then true
    else scan n fuel (if y % 2 == 0 then y/2 else 3*y+1)

private theorem sound {n fuel y : ℕ} (check : scan n fuel y = true) :
    ∃ i ≤ fuel, finish n ((collatzStep^[i]) y) = true := by
  induction fuel generalizing y with
  | zero => exact ⟨0,le_rfl,check⟩
  | succ k ih =>
    simp only [scan] at check
    split at check
    · next found => exact ⟨0,Nat.zero_le _,found⟩
    next =>
      have check' : scan n k (collatzStep y) = true := by
        simpa only [collatzStep,Nat.even_iff,beq_iff_eq] using check
      obtain ⟨i,hi,ok⟩ := ih check'
      exact ⟨i+1,Nat.succ_le_succ hi,by rw [Function.iterate_succ_apply]; exact ok⟩

private def ordinaryCase (k : ℕ) : Bool :=
  k == 592 || k == 2565 || scan (home k) 347 (home k)

private def row (b : ℕ) : Bool := (List.range 81).all fun j ↦ ordinaryCase (81*b+j)

private theorem short {k : ℕ} (hk : k<6561) (a : k≠592) (b : k≠2565)
    (allRows : ∀ i : Fin 81, row i.val = true) : byTime (home k) 347 := by
  have read := List.all_eq_true.mp (allRows ⟨k/81,by omega⟩) (k%81)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have ok : scan (home k) 347 (home k) = true := by
    simpa [ordinaryCase,show 81*(k/81)+k%81=k by omega,a,b] using read
  obtain ⟨i,hi,done⟩ := sound ok
  simp only [finish,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at done
  refine ⟨i,hi,?_⟩
  rcases done with h|⟨lt,mark⟩
  · exact one_gives_meeting k i h
  · exact ⟨_,lt,mark,0,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem long_examples :
    (collatzStep^[396]) (home 592) = 11244843224 ∧
    (collatzStep^[397]) (home 592) = (collatzStep^[4]) 2498854049 ∧
    (collatzStep^[405]) (home 2565) = 20552899580 ∧
    (collatzStep^[406]) (home 2565) = (collatzStep^[4]) 4567311017 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem rows (b : Fin 81) : row b.val = true := by
  fin_cases b <;> as_aux_lemma => decide +kernel

theorem rest_by_347 {k : ℕ} (hk : k<6561) (a : k≠592) (b : k≠2565) :
    byTime (home k) 347 := short hk a b rows

theorem first_grid_upper (k : ℕ) (hk : k < 6561) : byTime (home k) 406 := by
  by_cases a : k=592
  · subst k
    exact ⟨397,by decide,2498854049,by decide,by decide,4,long_examples.2.1⟩
  by_cases b : k=2565
  · subst k
    exact ⟨406,le_rfl,4567311017,by decide,by decide,4,long_examples.2.2.2⟩
  obtain ⟨i,hi,hit⟩ := rest_by_347 hk a b
  exact ⟨i,by omega,hit⟩

theorem same_clock_406 (k : ℕ) (hk : k < 6561) : atTime (home k) 406 :=
  (byTime_iff_atEnd _ _).1 (first_grid_upper k hk)

#print axioms long_examples
#print axioms rest_by_347
#print axioms first_grid_upper
#print axioms same_clock_406

end CollatzMarks.Reverse.RoomA
