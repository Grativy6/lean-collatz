import CollatzMarks.HistoryPrice.Threshold

/-! After screening, any pair of incoming returns has one of
two last letters. The sum of the intermediate excess and the
threshold is a constant for each ordered pair. -/
namespace CollatzMarks.Receiver
open Origin Wide Cluster Roll

def Clean (n : ℕ) := Clear n ∧ n%6561≠2512 ∧ 4478976<n

theorem clean {q d : ℕ} (live : TernaryPrice.Ray.retain d q) : Clean (Exit.start q) := by
  refine ⟨clear_of_screen live.1.2.2.2.1 live.2,?_,live.1.2.1⟩
  intro h
  have e := live.2
  rw [←TernaryPrice.extra_mod,h] at e
  exact (by decide +kernel : TernaryPrice.extra 2512 ≠ false) e

/-- Rows A and D are the final swap. The column is the earlier
swap, in order A through F. The other rows are never consulted. -/
def cutoff (i j : Fin 6) : ℕ :=
  match j with
  | 0 => if i.val=0 then 12 else 14
  | 1 => if i.val=0 then 10 else 12
  | 3 => if i.val=0 then 14 else 15
  | 4 => if i.val=0 then 11 else 12
  | 2 => if i.val=0 then 12 else 13
  | 5 => if i.val=0 then 12 else 13

theorem last_letter {i : Fin 6} {a m s : ℕ}
    (ok : Clean ((shape i).old a)) (src : Source ((shape i).start a) m s) :
    (i=0 ∨ i=3) ∧ s≤4 := by
  obtain ⟨ph,u,raw,eq⟩ := src
  have low : ((shape i).start a)%3≠1 := by
    have yes : Origin.decode ((shape i).start a)≠none := by
      rw [Origin.unique (show Source ((shape i).start a) m s from ⟨ph,u,raw,eq⟩)]
      simp
    exact mt (no_source _).mpr yes
  have rise : 5≤s → 243∣4*(shape i).start a+3 := by
    intro ge
    rw [raw]
    exact (show 3^5 ∣ 3^s from pow_dvd_pow _ ge).trans (dvd_mul_right _ _)
  obtain ⟨⟨a1,a2,a3,a4,a5,a6⟩,a7,_⟩ := ok
  clear raw eq ph
  fin_cases i
  · exact ⟨.inl rfl,by norm_num [shape,Shape.old,Shape.start] at rise a4;omega⟩
  · norm_num [shape,Shape.old] at a1;omega
  · norm_num [shape,Shape.old] at a2;omega
  · exact ⟨.inr rfl,by norm_num [shape,Shape.old,Shape.start] at rise a7;omega⟩
  · norm_num [shape,Shape.old,Shape.start] at a3 a4 low;omega
  · norm_num [shape,Shape.old] at a1;omega

set_option maxHeartbeats 1800000 in
private theorem table (i j : Fin 6) (a b s : ℕ) (last : i=0 ∨ i=3) (cap : s≤4)
    (large : 4478976 < (shape i).old a)
    (link : 3^s*((shape j).old b+1)=2^(s+2)*(4*(shape i).start a+3)) :
    Threshold ((shape i).old a) ((shape j).start b) (cutoff i j-s) := by
  rcases last with rfl|rfl <;> fin_cases j <;> interval_cases s <;>
    norm_num [cutoff,Threshold,saves,shape,Shape.old,Shape.start] at large link ⊢ <;> omega

theorem threshold {i j : Fin 6} {a b s : ℕ} (ok : Clean ((shape i).old a))
    (src : Source ((shape i).start a) ((shape j).old b) s) :
    Threshold ((shape i).old a) ((shape j).start b) (cutoff i j-s) := by
  obtain ⟨last,cap⟩ := last_letter ok src
  obtain ⟨_,u,p,q⟩ := src
  apply table _ _ _ _ _ last cap ok.2.2
  rw [q,p]
  ring

end CollatzMarks.Receiver
