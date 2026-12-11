import CollatzMarks.Handoff

/-! Four most recent exact odd marks suffice to recover the doubling phase
of the endpoint. Three can give distinct answers on a single trajectory. -/
namespace CollatzMarks.Handoff

/-- Residue after four observed marks. All powers in the reader have exponent
at most 54 even when the input marks are very large. -/
def fourMarkResidue (i j k l : ℕ) : ℕ :=
  let inv := 54 - (i+j+k+l)%54
  let c := 27 + 9*2^(i%54) + 3*2^((i+j)%54) + 2^((i+j+k)%54)
  (2^inv*c)%81

theorem read_four_marks {u y i j k l : ℕ} (h : History 3 u [i,j,k,l] y) :
    y%81 = fourMarkResidue i j k l := by
  let K := i+j+k+l
  let inv := 54-K%54
  let c := 27+9*2^(i%54)+3*2^((i+j)%54)+2^((i+j+k)%54)
  have hK : [i,j,k,l].sum = K := by simp [K,Nat.add_assoc]
  have off : offset 3 [i,j,k,l] = 27+9*2^i+3*2^(i+j)+2^(i+j+k) := by
    simp [offset,pow_add]; ring
  have he := h.affine
  rw [numerator,hK,off] at he
  change 2^K*y = 81*u+(27+9*2^i+3*2^(i+j)+2^(i+j+k)) at he
  have hoff : 27+9*2^i+3*2^(i+j)+2^(i+j+k) ≡ c [MOD 81] :=
    (((two_pow_mod_81 i).mul_left 9 |>.add_left 27).add ((two_pow_mod_81 (i+j)).mul_left 3)).add (two_pow_mod_81 (i+j+k))
  have hc : 2^K*y ≡ c [MOD 81] := by
    rw [he]
    exact (show 81*u+(27+9*2^i+3*2^(i+j)+2^(i+j+k)) ≡ _ [MOD 81] from
      by change _%81=_%81; rw [Nat.add_comm, Nat.add_mul_mod_self_left]).trans hoff
  have hi : 2^inv*2^K ≡ 1 [MOD 81] := calc
    _ ≡ 2^inv*2^(K%54) [MOD 81] := (two_pow_mod_81 K).mul_left _
    _ = 2^54 := by rw [← pow_add, show inv+K%54=54 by dsimp [inv]; omega]
    _ ≡ 1 [MOD 81] := by decide
  have hh : y ≡ 2^inv*c [MOD 81] := calc
    y = 1*y := (Nat.one_mul _).symm
    _ ≡ (2^inv*2^K)*y [MOD 81] := hi.symm.mul_right y
    _ = 2^inv*(2^K*y) := Nat.mul_assoc _ _ _
    _ ≡ 2^inv*c [MOD 81] := hc.mul_left _
  exact hh

theorem phase_from_last_four {u y i j k l : ℕ} (h : History 3 u [i,j,k,l] y) :
    alignmentPhase y = alignmentPhase (fourMarkResidue i j k l) := by
  have hr := read_four_marks h
  unfold alignmentPhase
  have hm : fourMarkResidue i j k l % 81 = fourMarkResidue i j k l := by
    unfold fourMarkResidue; rw [Nat.mod_mod]
  rw [hr,hm]

/-- Both readings occur after the seven-step drop from index two. The
same three marks lead to different phases on that one actual orbit. -/
theorem three_marks_are_ambiguous :
    ∃ t s : ℕ, (collatzStep^[t]) (5+108*2) = 71 ∧ (collatzStep^[s]) (5+108*2) = 103 ∧
    History 3 71 [1,1,2] 121 ∧ History 3 103 [1,1,2] 175 ∧
    alignmentPhase 121 = some 30 ∧ alignmentPhase 175 = some 48 := by
  refine ⟨12, 27, ?_, ?_, replay_iff.mp (by decide), replay_iff.mp (by decide), by decide, by decide⟩ <;> decide +kernel

/-- In this whole family the smaller ten-step endpoint is visited directly,
even before all halvings following the next odd update have been spent. -/
theorem eight_to_six (t : ℕ) : (collatzStep^[6]) (5+108*(8*t)) =
    (collatzStep^[10]) (17+384*(6*t)) := by
  rw [show 6=3+3 by decide,Function.iterate_add_apply,three_after_seven,Progression.seventeen_after_ten]
  have h0 : 4+81*(8*t) = 4*(1+162*t) := by ring
  have hodd : (1+162*t)%2=1 := by omega
  rw [h0, show 3=1+2 by decide, Function.iterate_add_apply, show 4=2^2 by decide, halve_pow,
    Function.iterate_one]
  simp [collatzStep, Nat.even_iff, show (1+162*t)%2≠0 by omega]
  ring

end CollatzMarks.Handoff
