import CollatzMarks.ExitBudget.Grid
import CollatzMarks.ExitBudget.Twins

/-! At any requested run length the same two columns of the ternary grid
are realized in every orbit component. Even one column of the surviving
part still carries the full convergence question. -/

namespace CollatzMarks.ExitBudget
open Mirror Mirror.Seventeen Finset

/-- A window allows either clock on the partner and any original
observation up to the stated horizon. -/
def Within (n t b : ℕ) := ∃ i≤t, Touch n i b

theorem within_iff {n t b : ℕ} : Within n t b ↔ Touch n t b :=
  ⟨fun ⟨_,le,h⟩ => h.advance le,fun h => ⟨t,le_rfl,h⟩⟩

theorem run_exists (j : ℕ) :
    ∃ r u, 17≤r ∧ source j+1=2^r*u ∧ u%2=1 := by
  have pos : 0<quotient j := by unfold quotient;omega
  obtain ⟨e,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  exact ⟨17+e,u,Nat.le_add_right ..,by rw [given,eq,pow_zero,mul_one,pow_add,Nat.mul_assoc],
    Nat.odd_iff.mp odd⟩

def results := range 729 ×ˢ ({1} : Finset ℕ) ∪ region ×ˢ ({3} : Finset ℕ)

theorem result_count : results.card=1241 := by
  have disj : Disjoint (range 729 ×ˢ ({1} : Finset ℕ)) (region ×ˢ ({3} : Finset ℕ)) := by
    simp only [Finset.disjoint_left,mem_product,mem_singleton]
    intro z a b
    omega
  rw [results,card_union_of_disjoint disj,card_product,card_product,
    card_singleton,card_singleton,card_range,region,combined]

theorem result_iff {j r u b : ℕ} (late : 17≤r) (start : source j+1=2^r*u)
    (odd : u%2=1) (lo : 36≤b) (hi : b≤37) :
    Within (source j) (2*r+3) b ↔ (j%729,(3^r*u)%4)∈results := by
  have par : 3^r%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  have even : (3^r*u)%2=1 := by rw [Nat.mul_mod,par,odd]
  rw [within_iff,next_pair late start odd lo hi,results,mem_union,mem_product,mem_product,
    mem_singleton,mem_singleton,mem_range]
  have low := Nat.mod_lt j (by decide : 0<729)
  have side : (3^r*u)%4=1 ∨ (3^r*u)%4=3 := by omega
  clear * - side low
  generalize (j%729∈region)=A
  tauto

theorem remove {j r u : ℕ} (late : 17≤r) (start : source j+1=2^r*u)
    (odd : u%2=1) (success : j%729∈region ∨ (3^r*u)%4=1) :
    ¬LeastUnitFailure (source j) :=
  ((next_pair late start odd le_rfl (by decide)).mpr success).removes

theorem filter_size : ((range 729) \ region).card=217 := by
  have sub : region ⊆ range 729 := union_subset (filter_subset ..) (filter_subset ..)
  rw [card_sdiff_of_subset sub,card_range,region,combined]

/-- Both outcomes occur at arbitrary size and in every component.
The turn that survives has no witness in the entire window. -/
theorem both {z j : ℕ} (pos : 0<z) (missing : j%729∉region) (e B : ℕ) :
    let r := 17+e
    ∃ i k u v, B < i ∧ B<k ∧ i ≡ j [MOD 729] ∧ k ≡ j [MOD 729] ∧
      Meet (source i) z ∧ Meet (source k) z ∧
      source i+1=2^r*u ∧ source k+1=2^r*v ∧ u%2=1 ∧ v%2=1 ∧
      Within (source i) (2*r+1) 36 ∧ ¬Within (source k) (2*r+3) 37 := by
  obtain ⟨i,u,large,ie,im,ix,io,one⟩ := realize pos e j 6 B (.inl rfl)
  obtain ⟨k,v,big,ke,km,kx,ko,three⟩ := realize pos e j 6 B (.inr rfl)
  refine ⟨i,k,u,v,large,big,ie,ke,im,km,ix,kx,io,ko,?_,?_⟩
  · exact within_iff.mpr ((exit_iff (Nat.le_add_right ..) ix io le_rfl (by decide)).mpr (.inr one))
  intro ok
  have alt := (next_pair (Nat.le_add_right ..) kx ko (by decide : 36≤37) le_rfl).mp
    (within_iff.mp ok)
  have mem := alt.resolve_right (by omega)
  rw [show k%729=j%729 from ke] at mem
  exact missing mem

/-- Even if one fixes the exact initial run and one missed residue,
convergence on its silent members above any cutoff is equivalent to
the ordinary positive Collatz statement. -/
theorem silent_target {j : ℕ} (missing : j%729∉region) (e B : ℕ) :
    CollatzTarget ↔ ∀ k u, B<k → k ≡ j [MOD 729] →
      source k+1=2^(17+e)*u → u%2=1 →
      ¬Within (source k) (2*(17+e)+3) 37 → ReachesOne (source k) := by
  constructor
  · intro ok k u _ _ _ _ _
    exact ok _ (by rw [line];omega)
  intro rule z pos
  obtain ⟨_,k,_,v,_,big,_,ke,_,km,_,kx,_,ko,_,miss⟩ := both pos missing e B
  exact km.reachesOne_iff.mp (rule k v big ke kx ko miss)

end CollatzMarks.ExitBudget
