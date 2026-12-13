import CollatzMarks.Seventh.Size

/-! Address 231413 attains the maximum count. Keep the fourteen
missing indices themselves so a later check can find them again. -/
namespace CollatzMarks.Seventh
open Finset LocalFloor Across Thin
variable {n t : ℕ}

def hitsAt (x : Label) := (range 729).filter fun i => cell (x,i)=true
def missesAt (x : Label) := range 729 \ hitsAt x

theorem countAt (x : Label) : (hitsAt x).card = height (arm x.1) x.2 := by
  rw [hitsAt,card_filter,size]
  exact sum_congr rfl fun _ _ => by simp [Bool.toNat]

theorem miss_count (x : Label) :
    (missesAt x).card = 729-height (arm x.1) x.2 := by
  rw [missesAt,card_sdiff_of_subset (show hitsAt x ⊆ range 729 from filter_subset ..),
    countAt,card_range]

theorem peak : key 231413 ∈ live ∧ (missesAt (key 231413)).card=14 := by
  rw [miss_count]
  exact ⟨(LocalFloor.read _).mpr (by unfold Refined.Candidate;decide +kernel),by decide +kernel⟩

def indices : List ℕ := [61,88,223,304,331,361,385,412,466,547,574,628,655,709]
def index (k : ℕ) := (512*k+26)%729

theorem slot (t : ℕ) : suffix (start 231413 t)=index (t%729) := by
  rw [suffix_at,index,show 231413/8748=26 by decide]
  exact ((Nat.mod_modEq t 729).mul_left 512 |>.add_right 26).symm

theorem unique {s t : ℕ} (a : s<729) (b : t<729) (eq : index s=index t) : s=t := by
  have h : s ≡ t [MOD 729] :=
    ((show 512*s+26 ≡ 512*t+26 [MOD 729] from eq).add_right_cancel' 26).cancel_left_of_coprime
      (by decide : Nat.Coprime 729 512)
  exact h.eq_of_lt_of_lt a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9000000 in
private theorem check : ∀ k ∈ indices, k<729 ∧ cell (key 231413,index k)=false := by
  decide +kernel

theorem exact_indices :
    (indices.map index).toFinset=missesAt (key 231413) := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨k,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    refine mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
    intro hit
    have h := (mem_filter.mp hit).2
    rw [(check k mem).2] at h
    exact Bool.false_ne_true h
  rw [peak.2]
  decide +kernel

theorem fourteen (t : ℕ) :
    ¬MovingCut.By (start 231413 t) 7 ↔ t%729∈indices := by
  have liveA : key (start 231413 t)∈live := by rw [fixed];exact peak.1
  have small : index (t%729)<729 := Nat.mod_lt _ (by decide)
  rw [←correct liveA,label,fixed,slot]
  have mem : index (t%729)∈missesAt (key 231413) ↔
      ¬cell (key 231413,index (t%729))=true := by
    simp only [missesAt,mem_sdiff,hitsAt,mem_filter,mem_range,small,true_and]
  rw [←mem,←exact_indices,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨k,hk,eq⟩
    rwa [←unique (check k hk).1 (Nat.mod_lt _ (by decide)) eq]
  exact fun h => ⟨_,h,rfl⟩

end CollatzMarks.Seventh
