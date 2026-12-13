import CollatzMarks.Fourth.Entrances

/-! The same suffix of six trits indexes the larger union.
The direct halving to another checkpoint is already outside the live grid. -/
namespace CollatzMarks.Fourth
open MovingCut Across LocalFloor Finset
variable {x z n : ℕ}

def newTree := (search 19 1 0 11).join ((search 15 5 0 181).join
    ((search 13 7 0 725).join (search 13 7 0 739)))
def unionTree := firstTree.join newTree

theorem new_iff (q : ℕ) : newTree.read q=true ↔ Extra4 (5+12*q) := by
  simp only [newTree,Tree.both,Bool.or_eq_true,Extra4]
  rw [sound (by decide : 1+19=20) (by decide : 0≤12),
      sound (by decide : 5+15=20) (by decide : 0≤12),
      sound (by decide : 7+13=20) (by decide : 0≤12),
      sound (by decide : 7+13=20) (by decide : 0≤12)]
  unfold value
  ring_nf

theorem periodic (same : x ≡ z [MOD 3^12]) :
    unionTree.read x=unionTree.read z := by
  simp only [unionTree,newTree,Tree.both,first_period same,period (by decide : 0+12=12) same]

theorem union_iff (q : ℕ) (arm : (5+12*q)%8=1) :
    unionTree.read q=true ↔ By (5+12*q) 4 := by
  rw [unionTree,Tree.both,Bool.or_eq_true,start_iff,new_iff,odd_cut (by omega) arm,
    three,one (by omega)]
  simp [show q%2≠0 by omega]

def bit (r u : ℕ) := unionTree.read (column r+729*u)

def cell4 (x : Label × ℕ) :=
  if useBoth x.1.1 then cell true x else bit x.1.2 x.2

theorem correct (ok : key n ∈ live) : cell4 (label n)=true ↔ By n 4 := by
  have mark := marked ok
  have arm : useBoth (label n).1.1=true ↔ n%8=5 := by
    simp only [useBoth,label,key,decide_eq_true_eq,Nat.mod_mod_of_dvd n (by decide : 8∣2048)]
  simp only [cell4,arm]
  split
  · next h =>
    have low := ((LocalFloor.read _).mp ok).1.1
    unfold DyadicCandidate at low
    rw [third_cell mark,even_cut mark h,or_iff_left (by omega : n%96≠77)]
  next h =>
    have low : n%8=1 := by omega
    let q := n/12
    have rep : n=5+12*q := by unfold q;omega
    have test := union_iff q (by omega)
    rw [←rep] at test
    have col := low_column q
    rw [←rep] at col
    rw [bit,label,key,suffix,col]
    change unionTree.read (q%729+729*(q/729%729))=true ↔ _
    rw [←Nat.mod_mul,periodic (show q%(729*729) ≡ q [MOD 3^12] from Nat.mod_mod ..)]
    exact test

noncomputable def hits4 := Across.grid.filter fun x => cell4 x = true
noncomputable def left4 := Across.grid \ hits4

theorem hit4 (n : ℕ) : label n ∈ hits4 ↔ key n ∈ live ∧ By n 4 := by
  rw [hits4,mem_filter,grid_iff]
  exact and_congr_right correct

theorem survives4 (n : ℕ) : label n ∈ left4 ↔ key n ∈ live ∧ ¬By n 4 := by
  rw [left4,mem_sdiff,grid_iff,hit4];tauto

theorem nested : hits true ⊆ hits4 := by
  intro x hx
  obtain ⟨n,⟨_,eq⟩,_⟩ := realised (mem_filter.mp hx).1
  rw [←(show label n=x from eq)] at hx ⊢
  obtain ⟨ok,visit⟩ := (hit_three _).mp hx
  exact (hit4 _).mpr ⟨ok,monotone (by decide) visit⟩

end CollatzMarks.Fourth
