import CollatzMarks.Mixed.Rows

/-! Splitting both lifts of each retained address. Each child
gets its own list of certificates. The split is performed on the
binary residue of k, where 2k is the first consecutive failure. -/
namespace CollatzMarks.Mixed.Split
open IntervalMap

def both (b : ℕ) (rs : List ℕ) := rs.flatMap fun r => [r,2^b+r]

variable {b d h inv k : ℕ} {ws : List Block} {rs : List ℕ}

theorem lift (old : k%2^b ∈ rs) : k%2^(b+1) ∈ both b rs := by
  let u := k%2^(b+1)
  have first : u%2^b=k%2^b :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ b))
  have bound : u<2^b*2 := by
    rw [←pow_succ]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  refine List.mem_flatMap.mpr ⟨_,old,?_⟩
  rw [←first]
  change u ∈ [u%2^b,2^b+u%2^b]
  by_cases low : u<2^b
  · simp [Nat.mod_eq_of_lt low]
  have eq : u%2^b=u-2^b := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  simp only [List.mem_cons, List.not_mem_nil,or_false,eq]
  omega

def allowed (b d h : ℕ) (ws : List Block) (n : ℕ) :=
  n%2=0 ∧ (n/2%2^(b+1),n/2%3^d) ∈
    pairs (PairArrival.addresses d h) (both b (PairArrival.rows b)) ws

instance (b d h : ℕ) (ws : List Block) (n : ℕ) : Decidable (allowed b d h ws n) := by
  unfold allowed;infer_instance

def cells (b d h : ℕ) (ws : List Block) :=
  (Finset.range (period (b+1) d)).filter (allowed b d h ws)

theorem periodic (b d h n : ℕ) (ws : List Block) :
    allowed b d h ws (n%period (b+1) d) ↔ allowed b d h ws n := by
  unfold allowed period
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right ..),Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_mul_right ..),Nat.mod_mod_of_dvd _ (dvd_mul_left ..)]

theorem limit (b : ℕ) (ok : ∀ w ∈ ws, priced (PairArrival.addresses d h) w) :
    (cells b d h ws).card ≤ capacity ws := by
  apply count_pool (rs:=both b (PairArrival.rows b)) (b+1) _ ok
  intro n hn
  obtain ⟨lt,pass⟩ := Finset.mem_filter.mp hn
  exact ⟨Finset.mem_range.mp lt,pass⟩

theorem required {n : ℕ} (bad : First n)
    (valid : aligned (b+1) d inv (both b (PairArrival.rows b)) ws=true) (h : ℕ) :
    allowed b d h ws n := by
  obtain ⟨u,fail,rfl⟩ := first_minimum.mp bad
  rw [allowed,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  exact ⟨by omega, keeps fail valid (lift (PairArrival.binary fail b)) (PairArrival.survives fail d h)⟩

theorem sufficient (valid : aligned (b+1) d inv (both b (PairArrival.rows b)) ws=true)
    (h : ℕ) : CollatzTarget ↔ ∀ n>8957952, allowed b d h ws n → Good n := by
  refine ⟨fun all n hn _ => .inl (all _ (by omega)),?_⟩
  intro rule
  apply first_iff.mpr
  intro n least
  obtain ⟨x,fail,rfl⟩ := first_minimum.mp least
  exact least.bad (rule _ (by have := fail.large;omega) (required least valid h))

end CollatzMarks.Mixed.Split
