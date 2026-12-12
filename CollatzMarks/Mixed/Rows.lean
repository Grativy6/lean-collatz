import CollatzMarks.Mixed.Relay

/-! A compressed list of proposals. The checker charges for the
labels remaining in each row, so that overlaps cost only once. -/
namespace CollatzMarks.Mixed
open IntervalMap PairArrival

/-- The requested budget on a row and a list of proposed exclusions. -/
structure Block where
  cap : ℕ
  routes : List Hint

def Block.left (w : Block) (ts : List ℕ) :=
  ts.filter fun u => w.routes.all fun path => !path.accepts u

def Block.fits (b d inv r : ℕ) (w : Block) :=
  w.routes.all (Hint.valid b d inv r)

/-- Missing, extra or invalid proposals all cause the check to fail. -/
def aligned (b d inv : ℕ) : List ℕ → List Block → Bool
  | [], [] => true
  | r :: rs, w :: ws => w.fits b d inv r && aligned b d inv rs ws
  | _, _ => false

def pairs (ts : List ℕ) : List ℕ → List Block → List (ℕ × ℕ)
  | r :: rs, w :: ws => ((w.left ts).map fun u => (r,u)) ++ pairs ts rs ws
  | _, _ => []

def capacity (ws : List Block) := (ws.map Block.cap).sum

def priced (ts : List ℕ) (w : Block) := (w.left ts).length ≤ w.cap
instance (ts : List ℕ) (w : Block) : Decidable (priced ts w) := by unfold priced;infer_instance

variable {k b d h inv : ℕ} {rs ts : List ℕ} {ws : List Block}

theorem cost (ok : ∀ w ∈ ws, priced ts w) :
    (pairs ts rs ws).length ≤ capacity ws := by
  induction rs generalizing ws with
  | nil => simp [pairs]
  | cons r rs ih =>
    cases ws with
    | nil => simp [pairs]
    | cons w ws =>
      rw [pairs,List.length_append,List.length_map]
      exact Nat.add_le_add (ok w (by simp)) (ih (fun c mem => ok c (by simp [mem])))

theorem keeps (bad : Minimum k) (valid : aligned b d inv rs ws=true)
    (row : k%2^b ∈ rs) (column : k%3^d ∈ ts) :
    (k%2^b,k%3^d) ∈ pairs ts rs ws := by
  induction rs generalizing ws with
  | nil => simp at row
  | cons r rs ih =>
    cases ws with
    | nil => simp [aligned] at valid
    | cons w ws =>
      rw [aligned,Bool.and_eq_true] at valid
      rw [pairs,List.mem_append]
      rcases List.mem_cons.mp row with same|later
      · subst r
        left
        refine List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨column,List.all_eq_true.mpr ?_⟩,rfl⟩
        intro path used
        have yes := List.all_eq_true.mp valid.1 path used
        rw [Hint.misses bad yes];rfl
      exact .inr (ih valid.2 later)

def allowed (b d h : ℕ) (ws : List Block) (n : ℕ) :=
  n%2=0 ∧ (n/2%2^b,n/2%3^d) ∈ pairs (addresses d h) (rows b) ws

instance (b d h : ℕ) (ws : List Block) (n : ℕ) : Decidable (allowed b d h ws n) := by
  unfold allowed;infer_instance

def cells (b d h : ℕ) (ws : List Block) :=
  (Finset.range (period b d)).filter (allowed b d h ws)

theorem periodic (b d h : ℕ) (ws : List Block) (n : ℕ) :
    allowed b d h ws (n%period b d) ↔ allowed b d h ws n := by
  unfold allowed period
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right ..),Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_mul_right ..),Nat.mod_mod_of_dvd _ (dvd_mul_left ..)]

/-- The count only needs the candidate pool to lie in one period
and each half-label to be covered. The binary rows may themselves
be refinements of a shorter checked list. -/
theorem count_pool (b : ℕ) (pool : Finset ℕ)
    (ok : ∀ w ∈ ws, priced (addresses d h) w)
    (covered : ∀ n ∈ pool, n<period b d ∧ n%2=0 ∧
      (n/2%2^b,n/2%3^d) ∈ pairs (addresses d h) rs ws) :
    pool.card ≤ capacity ws := by
  let f := fun n : ℕ => (n/2%2^b,n/2%3^d)
  have mem (n : ℕ) (hn : n∈pool) :
      f n ∈ (pairs (addresses d h) rs ws).toFinset :=
    List.mem_toFinset.mpr (covered n hn).2.2
  have inj : Set.InjOn f (↑pool) := by
    intro n hn m hm eq
    obtain ⟨ln,en,_⟩ := covered n hn
    obtain ⟨lm,em,_⟩ := covered m hm
    have cop := ((by decide : Nat.Coprime 2 3).pow_left b).pow_right d
    have same := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      (show n/2 ≡ m/2 [MOD 2^b] ∧ n/2 ≡ m/2 [MOD 3^d] from Prod.mk.inj eq)
    unfold period at ln lm
    have := same.eq_of_lt_of_lt (by omega) (by omega)
    omega
  exact (Finset.card_le_card_of_injOn f mem inj).trans ((List.toFinset_card_le _).trans (cost ok))

theorem size (b : ℕ) (ok : ∀ w ∈ ws, priced (addresses d h) w) :
    (cells b d h ws).card ≤ capacity ws := by
  apply count_pool (rs:=rows b) b _ ok
  intro n hn
  obtain ⟨lt,pass⟩ := Finset.mem_filter.mp hn
  exact ⟨Finset.mem_range.mp lt,pass⟩

theorem necessary {n : ℕ} (bad : First n) (valid : aligned b d inv (rows b) ws=true)
    (h : ℕ) : allowed b d h ws n := by
  obtain ⟨u,fail,rfl⟩ := first_minimum.mp bad
  rw [allowed,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  exact ⟨by omega,keeps fail valid (binary fail b) (PairArrival.survives fail d h)⟩

theorem reduction (valid : aligned b d inv (rows b) ws=true) (h : ℕ) :
    CollatzTarget ↔ ∀ n>8957952, allowed b d h ws n → Good n := by
  refine ⟨fun all n pos _ => .inl (all _ (by omega)),?_⟩
  intro rule
  apply first_iff.mpr
  intro n least
  apply least.bad
  apply rule n _ (necessary least valid h)
  obtain ⟨k,bad,rfl⟩ := first_minimum.mp least
  have := bad.large
  omega

end CollatzMarks.Mixed
