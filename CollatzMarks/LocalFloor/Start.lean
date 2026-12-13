import CollatzMarks.LocalFloor.Rising

/-! Obtain the initial state counts from the checked CRT grid.
At shortcut eleven the state modulo 27 already depends only on
the binary row, since every retained start has at least five odd updates. -/
namespace CollatzMarks.LocalFloor
open Finset Thin SievePath
variable {n B r : ℕ}

theorem begin_sum (f : ℕ → ℕ) :
    (∑ n∈grid 0, f (n%2048))=∑ x∈live, f x.1 := by
  apply sum_bij (fun n _ => key n)
  · exact fun _ h => (mem_filter.mp h).2.1
  · intro n hn m hm eq
    exact (unique n (mem_range.mp (mem_filter.mp hn).1) m
      (mem_range.mp (mem_filter.mp hm).1)).mp eq
  · intro x hx
    obtain ⟨n,⟨low,eq⟩,_⟩ := coordinates (mem_sdiff.mp hx).1
    have yes : key n ∈ live := eq.symm ▸ hx
    exact ⟨n,mem_filter.mpr ⟨mem_range.mpr low,yes,opening yes⟩,eq⟩
  · exact fun _ _ => rfl

def sum_rows (f : ℕ → ℕ) :=
  (rows.map fun i => weight i * f i).sum - (f 217 + (f 1281 + (f 337 + f 1785)))

theorem row_total (f : ℕ → ℕ) : (∑ x∈live, f x.1)=sum_rows f := by
  have total := sum_sdiff (f:=fun x : Label => f x.1) included
  rw [oldSum,deleted,sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_singleton] at total
  unfold sum_rows
  simp_rw [lookup]
  exact Nat.eq_sub_of_add_eq total

def boot (B r : ℕ) :=
  sum_rows (fun i => if digit 11 i=r then B^odds 11 i else 0)

theorem begin_bucket (B r : ℕ) : bucket B 11 (grid 0) r=boot B r := by
  rw [boot,←row_total,←begin_sum (fun i => if digit 11 i=r then B^odds 11 i else 0),
    bucket,sum_filter]
  apply sum_congr rfl
  intro n h
  have keep := (mem_filter.mp h).2.1
  rw [initial n, first_digit ((read _).mp keep).1]

end CollatzMarks.LocalFloor
