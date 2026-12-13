import CollatzMarks.Across.Slope

/-! Replaying a direct arrival on a different target preserves
the full word of halving counts. Translation upward needs the
strict slope comparison. Translation downward uses projection. -/
namespace CollatzMarks.Across
open Reverse Entrance
variable {x y j h k p n m v : ℕ}

/-- Both clocks are part of the observation. -/
def Visit (n h j : ℕ) := ∃ p < n, p%12=5 ∧ (collatzStep^[j]) p=n ∧ oddMoves p j=h

def Direct (n k : ℕ) := ∃ p < n, p%12=5 ∧ AtCost p n k

theorem rise (target : n%12=5) (cap : h ≤ 12) (ok : Visit n h j) (v : ℕ) :
    Visit (n+4*3^(h+1)*v) h j := by
  obtain ⟨p,lt,mark,hit,rfl⟩ := ok
  obtain ⟨w,path,price,time⟩ := history_of_visit (by omega) (by omega) hit
  obtain ⟨s,duration,_,_,gain⟩ := short mark target lt hit cap
  have len : s=w.sum := by omega
  rw [len,←price] at gain
  have tr := path.translate (by decide) (6*v)
  have path_eq : n+4*3^(oddMoves p j+1)*v = n+2*3^w.length*(6*v) := by
    rw [←price,pow_succ]; ring
  rw [path_eq]
  refine ⟨p+2^(w.sum+1)*(6*v),?_,?_,?_,?_⟩
  · apply Nat.add_lt_add_of_lt_of_le lt
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 gain.le)
  · rw [pow_succ' 2,show 2*2^w.sum*(6*v) = 12*(2^w.sum*v) by ring,Nat.add_mul_mod_self_left,mark]
  · exact time ▸ tr.ordinary
  have cost := history_cost tr
  rwa [time,price] at cost

theorem lower (start : n%12=5) (target : m%12=5)
    (eq : m=n+4*3^(h+1)*v) (ok : Visit m h j) : Visit n h j := by
  obtain ⟨p,lt,mark,hit,rfl⟩ := ok
  obtain ⟨w,path,price,time⟩ := history_of_visit (by omega) (by omega) hit
  have back : m=n+3^w.length*(12*v) := by rw [eq,price,pow_succ]; ring
  obtain ⟨q,small,rem,tr⟩ := project_smaller path mark lt start back (by omega)
  have cost := history_cost tr
  rw [time,price] at cost
  exact ⟨q,small,rem,time ▸ tr.ordinary,cost⟩

theorem on_line (start : n%12=5) (target : m%12=5) (cap : h ≤ 12)
    (le : n ≤ m) (eq : n ≡ m [MOD 3^(h+1)]) :
    Visit n h j ↔ Visit m h j := by
  have bin : n ≡ m [MOD 4] := by unfold Nat.ModEq; omega
  have both := (Nat.modEq_and_modEq_iff_modEq_mul
    ((by decide : Nat.Coprime 4 3).pow_right (h+1))).mp ⟨bin,eq⟩
  obtain ⟨v,add⟩ := (Nat.modEq_iff_dvd' le).mp both
  have shift : m=n+4*3^(h+1)*v := by omega
  exact ⟨fun ok => shift.symm ▸ rise start cap ok v,lower start target shift⟩

theorem transport (start : n%12=5) (target : m%12=5) (cap : h ≤ 12)
    (eq : n ≡ m [MOD 3^(h+1)]) :
    Visit n h j ↔ Visit m h j := by
  rcases le_total n m with le|le
  · exact on_line start target cap le eq
  exact (on_line target start cap le eq.symm).symm

theorem direct_iff (n k : ℕ) : Direct n k ↔ ∃ h ≤ k, ∃ j, Visit n h j := by
  constructor
  · rintro ⟨p,lt,mark,j,hit,cap⟩
    exact ⟨_,cap,j,p,lt,mark,hit,rfl⟩
  rintro ⟨h,le,j,p,lt,mark,hit,eq⟩
  exact ⟨p,lt,mark,j,hit,eq.trans_le le⟩

theorem visible (start : n%12=5) (target : m%12=5) (cap : k ≤ 12)
    (eq : n ≡ m [MOD 3^(k+1)]) :
    Direct n k ↔ Direct m k := by
  rw [direct_iff,direct_iff]
  exact exists_congr fun _ => and_congr_right fun le =>
    exists_congr fun _ => transport start target (le.trans cap)
      (eq.of_dvd (pow_dvd_pow 3 (Nat.succ_le_succ le)))

end CollatzMarks.Across
