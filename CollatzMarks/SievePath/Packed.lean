import CollatzMarks.SievePath.Barrier

/-! Put one count in each base-B digit. If the whole population
is smaller than B, dropping low digits removes exactly the
requested scores. Modulo B−1 recovers the number of survivors. -/
namespace CollatzMarks.SievePath
open Finset
variable {B : ℕ}

def trim (B h value : ℕ) := B^h*(value/B^h)

theorem truncate (s : Finset ℕ) (f : ℕ → ℕ) (less : s.card<B) (h : ℕ) :
    (∑ k ∈ s with h≤f k, B^f k) = trim B h (∑ k ∈ s, B^f k) := by
  have live : 0<B := by omega
  cases h with
  | zero => simp [trim]
  | succ h =>
    let yes := s.filter (fun k => h+1≤f k)
    let no := s.filter (fun k => ¬h+1≤f k)
    have high : B^(h+1) ∣ ∑ k ∈ yes, B^f k :=
      Finset.dvd_sum fun k hk => pow_dvd_pow B (Finset.mem_filter.mp hk).2
    have low : (∑ k ∈ no, B^f k)<B^(h+1) := by
      have count : no.card≤s.card := Finset.card_filter_le ..
      calc
        _ ≤ no.card • B^h := Finset.sum_le_card_nsmul no _ _ fun k hk =>
          Nat.pow_le_pow_right live (by have := (Finset.mem_filter.mp hk).2;omega)
        _ = no.card * B^h := by simp
        _ < _ := by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    have split : (∑ k ∈ yes, B^f k)+(∑ k ∈ no, B^f k)=∑ k ∈ s, B^f k :=
      sum_filter_add_sum_filter_not s (fun k => h+1≤f k) _
    rw [trim,←split]
    obtain ⟨q,eq⟩ := high
    change (∑ k ∈ yes, B^f k)=_
    rw [eq,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt low,add_zero]

private theorem residue (s : Finset ℕ) (f : ℕ → ℕ) (live : 1<B) :
    (∑ k ∈ s, B^f k) ≡ s.card [MOD B-1] := by
  have one : B ≡ 1 [MOD B-1] := by
    have h := Nat.add_modEq_right (a:=1) (n:=B-1)
    rwa [show 1+(B-1)=B by omega] at h
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert k s h ih =>
    rw [sum_insert h,card_insert_of_notMem h,Nat.add_comm s.card]
    exact ((one.pow (f k)).trans (by rw [one_pow])).add ih

theorem unpacked (s : Finset ℕ) (f : ℕ → ℕ) (low : s.card<B-1) :
    (∑ k ∈ s, B^f k)%(B-1)=s.card :=
  (show _=s.card%(B-1) from residue s f (by omega : 1<B)).trans (Nat.mod_eq_of_lt low)

end CollatzMarks.SievePath
