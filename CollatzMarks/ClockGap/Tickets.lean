import CollatzMarks.ClockGap.Wide

/-! The odd half and the six shorter receipts for the even half
sit on distinct branches. Record their exact entry states. -/
namespace CollatzMarks.ClockGap
open Thin LocalFloor
variable {x y n d : ℕ}

structure Ticket where
  depth : ℕ
  index : ℕ
  phase : ℕ
  score : ℕ
  deriving DecidableEq

def tickets : List Ticket := [
  ⟨1,1,20,9⟩,
  ⟨18,206890,8,19⟩,
  ⟨24,3840042,2,23⟩,
  ⟨26,45455402,2,25⟩,
  ⟨39,202277754922,17,34⟩,
  ⟨40,95843096618,17,35⟩,
  ⟨239,681723935258504345716063605016156330170475195486437465949523259004393514,2,166⟩]

def site (g : Ticket) := start 852989 g.index

def valid (g : Ticket) :=
  0<g.depth ∧ site g<period g.depth ∧ passes g.depth (site g) ∧
    digit (11+g.depth) (site g)=g.phase ∧ odds (11+g.depth) (site g)=g.score ∧
    (g.index%2=1 ∨ ∃ l∈lanes, g.depth=l.bits+1 ∧
      (g.index/2)%2^l.bits=l.residue)

instance (g : Ticket) : Decidable (valid g) := by unfold valid;infer_instance

def apart (g h : Ticket) :=
    g=h ∨ (g.depth≤h.depth ∧ site h%period g.depth≠site g) ∨
      (h.depth≤g.depth ∧ site g%period h.depth≠site h)
instance (g h : Ticket) : Decidable (apart g h) := by unfold apart;infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem valid_tickets : ∀ g∈tickets, valid g := by decide +kernel

theorem separate : ∀ g∈tickets, ∀ h∈tickets, apart g h := by decide +kernel

theorem current : key 852989∈live := by rw [read];unfold Refined.Candidate;decide +kernel

theorem divisible (le : x≤y) : period x∣period y :=
  Nat.mul_dvd_mul_left _ (pow_dvd_pow _ le)

def paid (d n : ℕ) := ∃ g∈tickets, g.depth≤d ∧ n%period g.depth=site g

instance : Decidable (paid d n) := by unfold paid;infer_instance

theorem paid_period (d n : ℕ) : paid d (n%period d) ↔ paid d n := by
  unfold paid
  apply exists_congr
  intro g
  by_cases small : g.depth≤d
  · rw [Nat.mod_mod_of_dvd _ (divisible small)]
  simp [small]

theorem unique_ticket {g h : Ticket} (a : g∈tickets) (b : h∈tickets)
    (l : n%period g.depth=site g) (r : n%period h.depth=site h) : g=h := by
  rcases separate g a h b with same|⟨le,bad⟩|⟨le,bad⟩
  · exact same
  · exact False.elim (bad (by rw [←r,Nat.mod_mod_of_dvd _ (divisible le),l]))
  exact False.elim (bad (by rw [←l,Nat.mod_mod_of_dvd _ (divisible le),r]))

end CollatzMarks.ClockGap
