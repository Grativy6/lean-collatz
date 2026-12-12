import CollatzMarks.ExitBudget.Choice

/-! The first two decisions at fixed ordinary times. The residue modulo
four distinguishes arrival at the exit from a continuation of the rise. -/
namespace CollatzMarks.ExitBudget
open Reverse Mirror Mirror.Seventeen Finset

variable {j b : ℕ}

private theorem digit (j : ℕ) : quotient j ≡ 1+3*j [MOD 4] := by
  exact (show 172282403051149 ≡ 1 [MOD 4] by decide).add
    ((show 3^31 ≡ 3 [MOD 4] by decide +kernel).mul_right j)

private theorem half (j : ℕ) : quotient j%2=(1+3*j)%2 :=
  (digit j).of_dvd (by decide : 2∣4)

private theorem turns (j : ℕ) : (3^17*quotient j)%4=1 ↔ j%4=2 := by
  have h := (show 3^17 ≡ 3 [MOD 4] by decide +kernel).mul (digit j)
  rw [show (3^17*quotient j)%4=(3*(1+3*j))%4 from h];omega

private theorem next_pair_given (odd : ¬quotient j%2=1) : 2^18∣source j+1 := by
  rw [given,pow_zero,mul_one,show (2:ℕ)^18=2^17*2 by rfl]
  exact Nat.mul_dvd_mul_left _ (by omega : 2∣quotient j)

theorem fixed35 (lo : 36≤b) (hi : b≤37) :
    Touch (source j) 35 b ↔ j%729∈At53.units ∨ j%4=2 := by
  have base : source j+1=2^17*quotient j := by rw [given,pow_zero,mul_one]
  by_cases odd : quotient j%2=1
  · have eq := exit_iff (by decide : 17≤17) base odd lo hi
    have same : (3^17*quotient j)%4=1 ↔ j%4=2 := turns j
    rw [same] at eq
    exact eq
  have long : 2^18∣source j+1 := next_pair_given odd
  rw [anywhere (i:=35) (by decide) (by decide) long lo hi]
  have no : j%4≠2 := by have := half j;omega
  exact (or_iff_left no).symm

theorem fixed36 (lo : 36≤b) (hi : b≤37) :
    Touch (source j) 36 b ↔ j%729∈At53.units ∨ j%4=2 ∨ (j%4=0 ∧ j%729∈alternatives) := by
  have base : source j+1=2^17*quotient j := by rw [given,pow_zero,mul_one]
  by_cases odd : quotient j%2=1
  · have eq := next_iff (by decide : 17≤17) base odd lo hi
    have same : (3^17*quotient j)%4=1 ↔ j%4=2 := turns j
    have choices : j%4=0 ∨ j%4=2 := by have := half j;omega
    rw [same,region,mem_union] at eq
    change Touch (source j) 36 b ↔ _ at eq
    rw [eq]
    clear * - choices
    generalize (j%729∈At53.units)=A, (j%729∈alternatives)=B
    tauto
  have long : 2^18∣source j+1 := next_pair_given odd
  rw [anywhere (i:=36) (by decide) (by decide) long lo hi]
  have no : j%4≠2 ∧ j%4≠0 := by have := half j;omega
  exact (or_iff_left (by rintro (a|⟨a,_⟩);exact no.1 a;exact no.2 a)).symm

/-- Columns are ternary residues. Each of four binary rows has its own
set of answers. At time 36 only row zero gets an additional option. -/
def cells (zero : Finset ℕ) :=
  ({0} : Finset ℕ) ×ˢ zero ∪ {1,3} ×ˢ At53.units ∪ {2} ×ˢ range 729

private theorem in_range (i : ℕ) : i%729∈range 729 := mem_range.mpr (Nat.mod_lt _ (by decide))

theorem cells35 (lo : 36≤b) (hi : b≤37) :
    Touch (source j) 35 b ↔ (j%4,j%729) ∈ cells At53.units := by
  rw [fixed35 lo hi,cells]
  simp only [mem_union,mem_product,mem_singleton,mem_insert,in_range,and_true]
  have : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  generalize (j%729∈At53.units)=A
  tauto

theorem cells36 (lo : 36≤b) (hi : b≤37) :
    Touch (source j) 36 b ↔ (j%4,j%729) ∈ cells region := by
  rw [fixed36 lo hi,cells,region]
  simp only [mem_union,mem_product,mem_singleton,mem_insert,in_range,and_true]
  have : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  generalize (j%729∈At53.units)=A, (j%729∈alternatives)=B
  tauto

private theorem size (a : Finset ℕ) :
    (cells a).card=a.card+2*At53.units.card+729 := by
  have disj : Disjoint (({0} : Finset ℕ) ×ˢ a) ({1,3} ×ˢ At53.units) := by
    simp only [Finset.disjoint_left,mem_product,mem_singleton,mem_insert]
    rintro ⟨x,y⟩ ⟨one,_⟩ ⟨alt,_⟩;simp at one alt;omega
  have last : Disjoint (({0} : Finset ℕ) ×ˢ a ∪ {1,3} ×ˢ At53.units) ({2} ×ˢ range 729) := by
    simp only [Finset.disjoint_left,mem_union,mem_product,mem_singleton,mem_insert]
    rintro ⟨x,y⟩ before ⟨two,_⟩
    simp at before two
    rcases before with h|h <;> omega
  rw [cells,card_union_of_disjoint last,card_union_of_disjoint disj]
  simp

theorem fixed_counts : (cells At53.units).card=2229 ∧ (cells region).card=2241 := by
  rw [size,size,At53.unit_count,region,combined];decide

/-- The grid really is one period of the supplied indices. -/
theorem representatives {a d : ℕ} (ha : a<4) (hd : d<729) :
    ∃! i : ℕ, i < 2916 ∧ (i%4,i%729)=(a,d) := by
  let t := Nat.chineseRemainder (by decide : Nat.Coprime 4 729) a d
  have l : t.val%4=a := Eq.trans t.property.1 (Nat.mod_eq_of_lt ha)
  have r : t.val%729=d := Eq.trans t.property.2 (Nat.mod_eq_of_lt hd)
  have low : t.val<2916 := Nat.chineseRemainder_lt_mul (by decide : Nat.Coprime 4 729) a d (by decide) (by decide)
  refine ⟨t.val,⟨low,Prod.ext l r⟩,?_⟩
  rintro i ⟨size,eq⟩
  have four : i ≡ t.val [MOD 4] := (congrArg Prod.fst eq).trans l.symm
  have trits : i ≡ t.val [MOD 729] := (congrArg Prod.snd eq).trans r.symm
  exact ((Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4 729)).mp
    ⟨four,trits⟩).eq_of_lt_of_lt size low

end CollatzMarks.ExitBudget
