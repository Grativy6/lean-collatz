import CollatzMarks.Fifth.Read

/-! Enumerate the sparse additions instead of materializing a
second 32-million-element grid. A quotient code has 12 trits.
Six recover the parent column and six select its refinement. -/
namespace CollatzMarks.Fifth
open Finset LocalFloor Across
abbrev Cell := Label × ℕ

def liveRow (x : Label) : Bool :=
  decide (x.1<2048 ∧ DyadicCandidate x.1 ∧ x.2<2187 ∧
    Route.survivingColumn (Refined.row x.1) x.2=true ∧ x∉deleted)

theorem live_iff (x : Label) : liveRow x=true ↔ x∈live := by
  rw [liveRow,decide_eq_true_eq,live,mem_sdiff,LocalFloor.member,
    SievePath.rows,List.mem_filter,List.mem_range,decide_eq_true_eq]
  tauto

def leaf (b q : ℕ) : Cell := ((b,(5+12*q)%2187),q/729)

def word (x : Cell) := column x.1.2+729*x.2

theorem leaf_word (b q : ℕ) : word (leaf b q)=q := by
  simp only [word,leaf,low_column,Nat.mod_add_div]

theorem word_label {n : ℕ} (mark : n%12=5) : word (label n)=code n := by
  have old := low_column (n/12)
  rw [show 5+12*(n/12)=n by omega] at old
  simp only [word,label,key,old,suffix,code,←Nat.mod_mul]

theorem label_leaf {n : ℕ} (mark : n%12=5) :
    leaf (n%2048) (code n)=label n := by
  have eq : (5+12*code n)%2187=n%2187 := by
    have h : n%6377292=5+12*code n := by
      rw [show 6377292=12*531441 by decide,Nat.mod_mul,mark,code]
    rw [←h,Nat.mod_mod_of_dvd _ (by decide : 2187∣6377292)]
  have hi : code n/729=suffix n := Nat.mod_mul_right_div_self (n/12) 729 729
  simp only [leaf,eq,hi,label,key]

def additions (ds : List ℕ) (m r : ℕ) : Finset Cell :=
  let bs := (List.range 2048).filter fun i => i%m==r
  ((bs.flatMap fun i => ds.map (leaf i)).filter
    (fun x => liveRow x.1 && decide (x.2<729))).toFinset

theorem mem_add (ds : List ℕ) (m r : ℕ) (x : Cell) :
    x∈additions ds m r ↔ x∈Across.grid ∧ x.1.1%m=r ∧ word x∈ds := by
  simp only [additions,List.mem_toFinset,List.mem_filter,List.mem_flatMap,
    List.mem_range,beq_iff_eq,List.mem_map,Bool.and_eq_true,decide_eq_true_eq,live_iff]
  constructor
  · rintro ⟨⟨b,⟨_,mod⟩,q,mem,rfl⟩,ok,small⟩
    exact ⟨mem_product.mpr ⟨ok,mem_range.mpr small⟩,mod,by rwa [leaf_word]⟩
  rintro ⟨good,mod,mem⟩
  obtain ⟨n,⟨_,eq⟩,_⟩ := realised (show (x.1,x.2)∈Across.grid from good)
  have ok := (grid_iff _).mp (show label n∈Across.grid from eq.symm ▸ good)
  have mark := marked ok
  rw [←(show label n=x from eq)] at mod mem ⊢
  rw [word_label mark] at mem
  exact ⟨⟨n%2048,⟨Nat.mod_lt _ (by decide),mod⟩,_,mem,label_leaf mark⟩,ok,Nat.mod_lt _ (by decide)⟩

def gain5 := additions fifthCodes 128 125
def gain6 := additions sixthCodes 16 9

theorem mem5 (n : ℕ) :
    label n ∈ gain5 ↔ key n∈live ∧ MovingCut.By n 5 ∧ ¬MovingCut.By n 4 := by
  rw [gain5,mem_add,grid_iff]
  apply and_congr_right
  intro ok
  rw [word_label (marked ok),first5 ok]
  exact and_congr (by simp [label,key,Nat.mod_mod_of_dvd n (by decide : 128∣2048)]) Iff.rfl

theorem mem6 (n : ℕ) :
    label n ∈ gain6 ↔ key n∈live ∧ MovingCut.By n 6 ∧ ¬MovingCut.By n 5 := by
  rw [gain6,mem_add,grid_iff]
  apply and_congr_right
  intro ok
  rw [word_label (marked ok),first6 ok,sixthCodes,List.mem_singleton]
  exact and_congr (by simp [label,key,Nat.mod_mod_of_dvd n (by decide : 16∣2048)]) Iff.rfl

end CollatzMarks.Fifth
