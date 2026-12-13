import CollatzMarks.First158.Verdict

/-! A separate receiver. The positive class is much larger than
the original 478-bit family, and no clock is imposed on visitors. -/
namespace First158Client
open CollatzMarks First158 ClockGap

def sample : ℕ :=
  354524122737659544555506003247190216336467639315498940855120220681153582557217773215129967711731685834476912126802636759305140201435286382103573

theorem exact_time (h : ℕ) : Side.By sample 6 h ↔ 415≤h :=
  first_at (by unfold sample index;decide +kernel) h

theorem price_switch :
    ¬Side.By sample 5 415 ∧ Side.By sample 6 415 ∧ ¬Side.By sample 6 414 := by
  have eq : sample%2^238=index := by unfold sample index;decide +kernel
  rw [charge eq,exact_time,exact_time];decide

theorem every_lift (u : ℕ) :
    let t := index+2^238*u
    visitor t<Side.home t ∧ visitor t%12=5 ∧
    (collatzStep^[430]) (visitor t)=(collatzStep^[415]) (Side.home t) ∧
    Reverse.oddMoves (Side.home t) 415=166 ∧ Reverse.oddMoves (visitor t) 430=172 := by
  intro t
  refine record ?_
  rw [show t=index+2^238*u by rfl,Nat.add_mul_mod_self_left];unfold index;decide +kernel

theorem comparison :
    Carry.Same 249 (Side.home (index+2^237)) (Side.home index) ∧
    ¬Side.By (index+2^237) 6 415 ∧ Side.By index 6 415 := by
  refine ⟨same_parities (Nat.add_mod_right ..),?_,(first_at (by unfold index;decide +kernel) _).mpr le_rfl⟩
  simpa only [Nat.mul_zero,Nat.zero_add,Nat.mul_one] using odd_half 0

theorem only_one {i j p : ℕ} (small : p<Side.home sample) (mark : p%12=5)
    (le : i≤415) (budget : Reverse.oddMoves p j≤Reverse.oddMoves (Side.home sample) i+6)
    (hit : (collatzStep^[j]) p=(collatzStep^[i]) (Side.home sample)) :
    p=visitor sample ∧ i=415 ∧ j=430 :=
  ((First158.complete (by unfold sample index;decide +kernel) small mark le budget).mp hit).2

#print axioms First158Client.price_switch
#print axioms First158Client.comparison
#print axioms First158Client.only_one
#print axioms First158Client.every_lift
#print axioms CollatzMarks.First158.selected_first

end First158Client
