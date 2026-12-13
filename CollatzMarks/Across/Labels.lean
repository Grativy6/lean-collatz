import CollatzMarks.Across.Grid

/-! A grid cell names actual starts. Each original label splits
into 729 equally spaced classes, even inside a fixed finite
binary prefix. -/
namespace CollatzMarks.Across
open Finset LocalFloor Thin
open private affine from CollatzMarks.Beyond.Label
variable {n a x t j k d : ℕ}

def label (n : ℕ) := (key n, suffix n)

theorem marked (ok : key n ∈ live) : n%12=5 := by
  have base := ((LocalFloor.read _).mp ok).1
  have binary := base.1
  have ternary : TernaryCandidate (n%2187) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp base.2).1
  have residue := ternary.1
  unfold DyadicCandidate at binary
  omega

theorem grid_iff (n : ℕ) : label n ∈ grid ↔ key n ∈ live := by
  rw [grid,label,mem_product,mem_range]
  exact and_iff_left (Nat.mod_lt _ (by decide : 0<729))

theorem direct (n : ℕ) :
    label n ∈ removed ↔ key n ∈ live ∧ Direct n 12 := by
  rw [removed,mem_filter,grid_iff]
  exact and_congr_right (fun h => represents (marked h))

theorem keep (n : ℕ) :
    label n ∈ remaining ↔ key n ∈ live ∧ ¬Direct n 12 := by
  rw [remaining,mem_sdiff,direct,grid_iff]; tauto

theorem suffix_at (a t : ℕ) : suffix (start a t) = (512*t+a/8748)%729 := by
  rw [suffix,Nat.div_div_eq_div_mul,start,
    show 4478976*t=12*729*(512*t) by ring,Nat.add_mul_div_left _ _ (by decide : 0<12*729)]
  rw [Nat.add_comm]

theorem permute (a t d u : ℕ) (small : u < 729) :
    ∃! j, j < 729 ∧ suffix (start a (t+2^d*j))=u := by
  have unit : Nat.Coprime 729 (512*2^d) :=
    (by decide : Nat.Coprime 729 512).mul_right ((by decide : Nat.Coprime 729 2).pow_right d)
  let f := fun i => 512*2^d*i+(512*t+a/8748)
  have localEq (i : ℕ) : suffix (start a (t+2^d*i))=f i%729 := by
    rw [suffix_at]; unfold f; congr 1; ring
  obtain ⟨q,hit⟩ := affine unit (by decide) (by positivity) (512*t+a/8748) u
  have eq : f (q%729) ≡ u [MOD 729] :=
    (((show q%729 ≡ q [MOD 729] from Nat.mod_mod ..).mul_left _).add_right _).trans hit
  refine ⟨q%729,⟨Nat.mod_lt _ (by decide),?_⟩,?_⟩
  · rw [localEq]; exact (show f (q%729)%729=u%729 from eq).trans (Nat.mod_eq_of_lt small)
  rintro i ⟨lo,yes⟩
  rw [localEq] at yes
  have same : f i ≡ f (q%729) [MOD 729] :=
    (show f i ≡ u [MOD 729] from yes.trans (Nat.mod_eq_of_lt small).symm).trans eq.symm
  exact ((same.add_right_cancel' _).cancel_left_of_coprime unit).eq_of_lt_of_lt lo
    (Nat.mod_lt _ (by decide))

theorem realised {x : Label} (ok : (x,k) ∈ grid) :
    ∃! n, n < 4478976*729 ∧ label n=(x,k) := by
  obtain ⟨mem,small⟩ := mem_product.mp ok
  obtain ⟨a,⟨lo,eq⟩,only⟩ := coordinates (mem_sdiff.mp mem).1
  obtain ⟨j,⟨bound,tag⟩,unique⟩ := permute a 0 0 k (mem_range.mp small)
  simp only [pow_zero,one_mul,Nat.zero_add] at tag unique
  refine ⟨start a j, ⟨by unfold start; omega,by rw [label,fixed,eq,tag]⟩,?_⟩
  rintro n ⟨under,hit⟩
  obtain ⟨hk,hs⟩ := Prod.mk.inj hit
  have base : n%4478976=a := by
    apply only
    exact ⟨Nat.mod_lt _ (by decide),
      by rw [←fixed _ (n/4478976),show start (n%4478976) (n/4478976)=n from Nat.mod_add_div ..,hk]⟩
  have rep : start a (n/4478976)=n := by rw [←base]; exact Nat.mod_add_div ..
  have who := unique (n/4478976) ⟨by omega,by rw [rep]; exact hs⟩
  rw [who] at rep; exact rep.symm

end CollatzMarks.Across
