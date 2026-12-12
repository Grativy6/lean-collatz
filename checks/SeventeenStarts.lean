import CollatzMarks.PairMap.Origin
import CollatzMarks.Returns.SixReturns
import CollatzMarks.Frontier

/-! A concrete 17-start certificate. The checkpoint is more than
17 times smaller. Every clock and count is for the ordinary rule. -/
namespace SeventeenStarts
open CollatzMarks hiding replay
open CollatzMarks.Reverse CollatzMarks.SixReturns
open private walk replay from CollatzMarks.PairMap.Origin
open private time_sound from CollatzMarks.Returns.SixReturns
open private orbit_one from CollatzMarks.Frontier

def start : ℕ := 22428096353886412459190868738065
def checkpoint : ℕ := 700878011058950389349714648069
def common : ℕ := 8711602659558239590451

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

private theorem at_common {x i : ℕ} (pass : walk i x 0=(common,44)) :
    (collatzStep^[i]) x=common ∧ oddMoves x i=44 := by
  simpa only [replay,zero_add,Prod.mk.injEq] using pass

theorem address : start%384=17 ∧ checkpoint%12=5 ∧ 17*checkpoint<start := by decide

theorem entry (k : ℕ) (le : k<17) :
    (collatzStep^[145]) (start+k)=common ∧ oddMoves (start+k) 145=44 := by
  interval_cases k <;> apply at_common <;> decide +kernel

theorem point : (collatzStep^[140]) checkpoint=common ∧ oddMoves checkpoint 140=44 :=
  at_common (by decide +kernel)

private theorem tail : FirstOne common 510 ∧ oddMoves common 510=169 := by
  have ok : walk 510 common 0=(1,169) := by decide +kernel
  rw [replay,zero_add,Prod.mk.injEq] at ok
  exact ⟨time_sound (by decide +kernel),ok.2⟩

private theorem finish {x i : ℕ} (hit : (collatzStep^[i]) x=common ∧ oddMoves x i=44) :
    FirstOne x (i+510) ∧ oddMoves x (i+510)=213 := by
  refine ⟨⟨by rw [Nat.add_comm,Function.iterate_add_apply,hit.1,tail.1.1],?_⟩,
    by rw [oddMoves_add,hit.1,hit.2,tail.2]⟩
  intro k lt one
  rcases le_total k i with before|after
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le before
    have eq := hit.1
    rw [Nat.add_comm,Function.iterate_add_apply,one] at eq
    have := orbit_one j
    unfold common at eq
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le after
  rw [Nat.add_comm,Function.iterate_add_apply,hit.1] at one
  exact tail.1.2 j (by omega) one

theorem block (k : ℕ) (le : k<17) : FirstOne (start+k) 655 ∧ oddMoves (start+k) 655=213 :=
  finish (entry k le)

theorem smaller : FirstOne checkpoint 650 ∧ oddMoves checkpoint 650=213 := finish point

#print axioms address
#print axioms block
#print axioms smaller

end SeventeenStarts
