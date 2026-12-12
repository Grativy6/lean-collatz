import CollatzMarks.Shift.Targets
import CollatzMarks.NewTests

/-! A second target on every single-even exit. For double-even exits
the earlier, smaller companion from RunPair is still available. -/
namespace CollatzMarks.ShiftPrice
open Origin TernaryPrice Reverse Finset

private theorem together {x r : ℕ} (up : RunPair.Rising x r) :
    (collatzStep^[2*r]) x=(shortcut^[r]) x ∧
    (collatzStep^[2*r]) (2*x+1)=2*(shortcut^[r]) x+1 := by
  induction r with
  | zero => simp
  | succ k ih =>
    obtain ⟨a,b⟩ := ih fun i hi ↦ up i (by omega)
    have odd := up k (by omega)
    rw [Nat.mul_succ, Nat.add_comm (2*k),Function.iterate_add_apply,
      Function.iterate_add_apply collatzStep _ _ (2*x+1),a,b,
      Function.iterate_succ_apply' shortcut k]
    generalize (shortcut^[k]) x=y at *
    have rule (z : ℕ) (hz : z%2=1) : (collatzStep^[2]) z=(3*z+1)/2 := by
      change collatzStep (collatzStep z)=_
      simp [collatzStep,Nat.even_iff,hz,show (3*z+1)%2=0 by omega]
    rw [rule y odd,rule (2*y+1) (by omega)]
    simp [shortcut,odd]
    omega

/-- If the original begins with r odd shortcuts and exactly one even,
the two ordinary clocks differ by one at this meeting. -/
theorem single_even {n r : ℕ} (up : RunPair.Rising n r)
    (exit : (shortcut^[r]) n%4=2) :
    (collatzStep^[2*r+2]) n=(collatzStep^[2*r+3]) (2*n+1) := by
  obtain ⟨a,b⟩ := together up
  rw [Nat.add_comm (2*r),Nat.add_comm (2*r),Function.iterate_add_apply,
    Function.iterate_add_apply collatzStep _ _ (2*n+1),a,b]
  generalize (shortcut^[r]) n=y at *
  change collatzStep (collatzStep y)=collatzStep (collatzStep (collatzStep (2*y+1)))
  simp only [collatzStep,Nat.even_iff]
  split_ifs <;> omega

theorem target_meeting {n q r : ℕ} (src : Source q n r) :
    (collatzStep^[2*r+6]) n=(collatzStep^[2*r+7]) (2*n+1) := by
  obtain ⟨_,run,eq⟩ := source_iff.mp src
  rw [show 2*r+6=2*(r+2)+2 by omega,show 2*r+7=2*(r+2)+3 by omega]
  exact single_even run (by omega)

theorem attach {n z i j R : ℕ} (meet : (collatzStep^[i]) n=(collatzStep^[j]) z)
    (cheap : Reach n z R) : RunPair.Settled n := by
  obtain ⟨p,lt,u,b,hit,_⟩ := cheap
  exact .inr ⟨p,lt,u,i,j+b,by rw [Function.iterate_add_apply,hit,meet]⟩

def cut (n : ℕ) := mirror4 n ∨ mirror6 n
instance (n : ℕ) : Decidable (cut n) := by unfold cut mirror4 mirror6;infer_instance

theorem cut_iff {n : ℕ} (odd : n%2=1) (big : 4478976<n) (ok : n%27 ∈ Guards.ternary) :
    Reach n (2*n+1) 6 ↔ cut n := by
  rw [mirror odd big ok 6 le_rfl,cut,mirror4,mirror6]
  simp

theorem cut_mod (n : ℕ) : cut (n%6561) ↔ cut n := by
  unfold cut mirror4 mirror6
  rw [Nat.mod_mod_of_dvd _ (by decide : 243∣6561),
    Nat.mod_mod_of_dvd _ (by decide : 2187∣6561)]

/-- This filter does not require a swap or any 71-bit assumption. -/
theorem no_cut {n : ℕ} (fail : LeastUnitFailure n) : ¬cut n := by
  intro yes
  obtain ⟨q,same,all,_⟩ := Exit.obstruction fail
  have h := all 0
  have src := (Origin.exact_source _ _ _).mp (Exit.read_source h)
  have ok := h.2.2.2.1
  rw [same] at src ok
  have odd : n%2=1 := by have := fail.mod_four;omega
  rcases attach (target_meeting src)
      ((cut_iff odd (fail.above CollatzMarks.Cycle.checked_floor) ok).mpr yes) with
      done|⟨x,lt,un,meet⟩
  · exact fail.bad done
  · exact fail.no_meeting lt un meet

/-- The ordinary clock for the actual smaller peer, not for 2n+1. -/
theorem entry_four {n q r : ℕ} (src : Source q n r) (big : 4478976<n)
    (ok : n%27 ∈ Guards.ternary) (hit : mirror4 n) :
    ∃ p<n, p%3≠0 ∧ (collatzStep^[2*r+6]) n=(collatzStep^[2*r+16]) p ∧
      (collatzStep^[9]) p=2*n+1 ∧ oddMoves p 9=4 := by
  have odd : n%2=1 := by have := src.1;unfold phase at this;omega
  have law := mirror odd big ok
  have first : First n (2*n+1) 4 := by
    refine ⟨(law 4 (by decide)).mpr (.inl ⟨le_rfl,hit⟩),?_⟩
    intro j lt h
    have := (law j (by omega)).mp h
    omega
  have band : Band n (2*n+1) 1 := ⟨odd,by omega,by omega,by omega,by omega⟩
  obtain ⟨p,small,unit,_,land,cost⟩ := (first_both band (by omega) big gap_small first
    (by decide : 4≤7620)).2.1
  rw [show time 4-1=9 by decide] at land cost
  refine ⟨p,small,unit,?_,land,cost⟩
  rw [show 2*r+16=2*r+7+9 by omega,Function.iterate_add_apply collatzStep _ 9 p,
    land,target_meeting src]

def pool := kept.filter (fun n ↦ ¬cut n)

theorem equivalent (d : ℕ) : CollatzTarget ↔ ∀ n : ℕ, 4478976<n →
    n%2^d ∈ Guards.accepted 8 d → n%6561 ∈ pool → RunPair.Settled n := by
  constructor
  · intro all n big _ _
    exact .inl (all _ (by omega))
  intro tests
  apply LeastUnitFailure.iff_none.mpr
  intro n fail
  have binary := Guards.accepted_iff.mpr (Guards.unconditional fail d)
  have old : n%27 ∈ Guards.ternary :=
    (Guards.ternary_iff n).mpr ⟨by have := fail.phases;omega,
      fun h ↦ (RunPair.surviving_parent fail h).1⟩
  have tern : n%6561 ∈ pool := by
    rw [pool,mem_filter,kept,mem_filter,mem_range,cut_mod,extra_mod,
      Nat.mod_mod_of_dvd _ (by decide : 27∣6561)]
    exact ⟨⟨Nat.mod_lt _ (by decide),old,no_extra fail⟩,no_cut fail⟩
  rcases tests _ (fail.above CollatzMarks.Cycle.checked_floor) binary tern with
    done|⟨p,lt,u,h⟩
  · exact fail.bad done
  · exact fail.no_meeting lt u h

end CollatzMarks.ShiftPrice
