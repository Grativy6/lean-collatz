import CollatzMarks.Guards.GuardCount

/-! Use the same three ternary columns as CollatzMarks.UnitMinimum.
The binary projection is bounded by the new test in each strip separately.
No independence or disjointness between the two rejection rules is assumed.
-/
namespace CollatzMarks.Guards
open Mode Finset CollatzMarks.Cycle
open private split_card from CollatzMarks.UnitMinimum

/-- Restrict precisely the existing least-unit test. -/
noncomputable def pending : Finset ℕ := RunPair.remaining.filter fun n ↦ read 9 n 68≠out

theorem pending_iff {x : ℕ} :
    x ∈ pending ↔ RunPair.Eligible x ∧ read 9 x 68≠out := by
  rw [pending,mem_filter,RunPair.mem_remaining]

theorem accepted_iff {x d q : ℕ} : x%2^d ∈ accepted q d ↔ read q x d≠out := by
  rw [accepted,mem_filter,mem_range,read_equal q (Nat.mod_modEq _ _)]
  exact and_iff_right (Nat.mod_lt _ (Nat.two_pow_pos d))

/-- An unconditional reduction for all positive starts. Here the companion
must be prime to three. Each retained residue still contains unboundedly
many numbers. -/
theorem target_iff (d : ℕ) : CollatzTarget ↔
    ∀ n : ℕ, 4478976<n → (n%12=7 ∨ n%36=23) → (n%9=4 → n%27=4) →
      n%2^d ∈ accepted 8 d → RunPair.Settled n := by
  constructor
  · intro all n big _ _ _
    exact .inl (all _ (by omega))
  · intro tests
    apply LeastUnitFailure.iff_none.mpr
    intro n fail
    have rem := fun h ↦ (RunPair.surviving_parent fail h).1
    have keep := accepted_iff.mpr (unconditional fail d)
    rcases tests n (fail.above checked_floor) fail.phases rem keep with finish|⟨y,lt,unit,meet⟩
    · exact fail.bad finish
    · exact fail.no_meeting lt unit meet

theorem from_tests (floor : Floor (2^71))
    (tests : ∀ x ∈ pending, RunPair.Settled x) {n p : ℕ}
    (hn : 2<n) (hp : 0<p) (cycle : (shortcut^[p]) n=n) : 217976794617 ≤ p := by
  by_contra! short
  obtain ⟨x,hx,fail⟩ := RunPair.locate floor hn hp cycle short
  have allowed := RunPair.mem_remaining.mp hx
  have keep := live (q:=9) fail (.inr ⟨rfl,floor,allowed.1.2.1⟩) 68
  rcases tests x (pending_iff.mpr ⟨allowed,keep⟩) with finish | ⟨y,lt,unit,meet⟩
  · exact fail.bad finish
  · exact fail.no_meeting lt unit meet

theorem previous_live {x d b q : ℕ} (le : b≤d) (live : read q x d≠out) : read q x b≠out := by
  induction le with
  | refl => exact live
  | step _ ih =>
    apply ih
    intro e
    apply live
    rw [read,e,step.eq_def,if_pos (.inl rfl)]

/-- A common binary prefix and a single odd-modulus column suffice for
one integer per strip. No global enumeration of the integers is required. -/
private theorem strip {S : Finset ℕ} {d m z B : ℕ}
    (co : Nat.Coprime (2^d) m) (dep : d≤68)
    (h : ∀ x ∈ S, x ∈ pending ∧ x%m=z ∧ B<x ∧ x≤B+2^d*m) :
    S.card ≤ (accepted 9 d).card := by
  apply card_le_card_of_injOn (fun x ↦ x%2^d)
  · intro x hx
    have prior := previous_live dep (pending_iff.mp (h x hx).1).2
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
    rwa [read_equal 9 (Nat.mod_modEq x (2^d))]
  intro x hx y hy same
  obtain ⟨_,a,lx,ux⟩ := h x hx
  obtain ⟨_,b,ly,uy⟩ := h y hy
  have eq : x ≡ y [MOD 2^d*m] :=
    (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨same,a.trans b.symm⟩
  have sub := Nat.ModEq.sub_right (by omega : B+1≤x) (by omega : B+1≤y) eq
  have := sub.eq_of_lt_of_lt (by omega) (by omega)
  omega

private abbrev first := 2^71+2^66*9
private abbrev second := first+2^63*9

private theorem column {S : Finset ℕ} {z : ℕ}
    (h : ∀ x ∈ S, x ∈ pending ∧ x%9=z) :
    S.card ≤ (accepted 9 66).card + ((accepted 9 63).card + (accepted 9 62).card) := by
  apply split_card S (fun x ↦ x≤first)
  · apply strip (d:=66) (m:=9) (z:=z) (B:=2^71) (by decide) (by decide)
    intro x hx
    obtain ⟨mem,le⟩ := mem_filter.mp hx
    obtain ⟨ok,res⟩ := h x mem
    exact ⟨ok,res,(pending_iff.mp ok).1.1.1,le⟩
  · apply split_card _ (fun x ↦ x≤second)
    · apply strip (d:=63) (m:=9) (z:=z) (B:=first) (by decide) (by decide)
      intro x hx
      obtain ⟨prev,le⟩ := mem_filter.mp hx
      obtain ⟨mem,gt⟩ := mem_filter.mp prev
      obtain ⟨ok,res⟩ := h x mem
      exact ⟨ok,res,lt_of_not_ge gt,le⟩
    · apply strip (d:=62) (m:=9) (z:=z) (B:=second) (by decide) (by decide)
      intro x hx
      obtain ⟨prev,gt⟩ := mem_filter.mp hx
      obtain ⟨ok,res⟩ := h x (mem_filter.mp prev).1
      exact ⟨ok,res,lt_of_not_ge gt,(pending_iff.mp ok).1.1.2.1.trans (by decide)⟩

theorem column_bound : pending.card ≤
    (accepted 9 66).card + ((accepted 9 63).card + (accepted 9 62).card) +
    ((accepted 9 66).card + ((accepted 9 63).card + (accepted 9 62).card) + (accepted 9 64).card) := by
  apply split_card pending (fun x ↦ x%9=1)
  · apply column (z:=1)
    intro x hx
    exact mem_filter.mp hx
  · apply split_card _ (fun x ↦ x%9=7)
    · apply column (z:=7)
      intro x hx
      obtain ⟨prev,res⟩ := mem_filter.mp hx
      exact ⟨(mem_filter.mp prev).1,res⟩
    · apply strip (d:=64) (m:=27) (z:=4) (B:=9*2^68) (by decide) (by decide)
      intro x hx
      obtain ⟨mem,no7⟩ := mem_filter.mp hx
      obtain ⟨ok,no1⟩ := mem_filter.mp mem
      have e := (pending_iff.mp ok).1
      obtain ⟨r,lower⟩ := (e.2.2.resolve_left no1).resolve_left no7
      exact ⟨ok,r,by omega,e.1.2.1.trans (by decide)⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem universal_size : (accepted 8 68).card=256810311720898939 := by
  rw [accepted_count]
  decide +kernel

theorem binary_size : (accepted 9 68).card=244228617507493854 := by
  rw [accepted_count]
  decide +kernel

theorem strip_size : (accepted 9 66).card=67322484065593101 ∧
    (accepted 9 63).card=10125538294613144 ∧ (accepted 9 62).card=5158532213491089 ∧
    (accepted 9 64).card=19097344319004255 := by
  simp only [accepted_count]
  decide +kernel

theorem pending_size : pending.card ≤ 184310453466398923 := by
  have bound := column_bound
  obtain ⟨a,b,c,d⟩ := strip_size
  have part := Nat.add_le_add a.le (Nat.add_le_add b.le c.le)
  exact bound.trans (Nat.add_le_add part (Nat.add_le_add part d.le))

end CollatzMarks.Guards
