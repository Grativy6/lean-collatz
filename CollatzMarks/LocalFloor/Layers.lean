import CollatzMarks.LocalFloor.Test

/-! All representatives of one full period at a given depth.
The intermediate set keeps both children, before their new test. -/
namespace CollatzMarks.LocalFloor
open Finset Thin
variable {a d n : ℕ}

noncomputable section
def stays (d n : ℕ) := key n∈live ∧ passes d n
instance : Decidable (stays d n) := by unfold stays;infer_instance

def grid (d : ℕ) := (range (period d)).filter (stays d)
def stage (d : ℕ) := (range (period (d+1))).filter (stays d)

theorem both (d n : ℕ) : stays d (period d+n) ↔ stays d n := by
  have eq := fixed n (2^d)
  rw [start,Nat.add_comm] at eq
  unfold stays
  rw [show key (period d+n)=key n from eq,rotate]

theorem widen (d : ℕ) :
    grid (d+1)=(stage d).filter (fun n => bar (d+1) (digit (11+d+1) n)≤odds (11+d+1) n) := by
  ext n
  simp only [grid,stage,stays,mem_filter,Nat.add_assoc]
  constructor
  · rintro ⟨le,keep,ok⟩
    exact ⟨⟨le,keep,fun j lj => ok _ (by omega)⟩,ok _ le_rfl⟩
  rintro ⟨⟨le,keep,ok⟩,more⟩
  refine ⟨le,keep,?_⟩
  intro j lj
  rcases lj.eq_or_lt with rfl|lt
  · exact more
  exact ok _ (by omega)

theorem fork (F : ℕ → ℕ → ℕ) (d : ℕ) :
    (∑ n∈stage d, F (digit (11+d+1) n) (odds (11+d+1) n)) =
    ∑ n∈grid d, (F (evenR (digit (11+d) n)) (odds (11+d) n) +
      F (oddR (digit (11+d) n)) (odds (11+d) n+1)) := by
  rw [stage,grid,sum_filter,sum_filter,grow,sum_range_add,←sum_add_distrib]
  apply sum_congr rfl
  intro n _
  simp only [both]
  by_cases ok : stays d n
  · simp only [if_pos ok,children]
  simp [ok]

theorem layer (a k d : ℕ) (small : a<4478976) :
    start a (k%2^d) ∈ grid d ↔ stays d (start a k) := by
  have lt : start a (k%2^d)<period d := by
    unfold start period
    have high := Nat.mul_le_mul_left 4478976 (Nat.mod_lt k (Nat.two_pow_pos d))
    change 4478976*(k%2^d+1)≤_ at high
    omega
  rw [grid,mem_filter,mem_range,and_iff_right lt,stays,stays,fixed,fixed,mod_shift]

theorem bound (d : ℕ) : period d < 2^(d+23) := by
  rw [Nat.add_comm d,pow_add,period]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
end
end CollatzMarks.LocalFloor
