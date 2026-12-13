import CollatzMarks.Seventh.Rules

/-! Recover an actual visit for every accepted inverse test.
All exponents are ordinary halving counts, in reverse order. -/
namespace CollatzMarks.Seventh
open Across Fifth

theorem write_one {n : ℕ} (mark : n%12=5) (bits : n%32=1)
    (entry : Enter n one) : ∃ r s t y, Triple n 37 r s t y ∧ Comes n 12 y := by
  obtain ⟨a,mem,h⟩ := entry
  simp only [one,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · change Reach 3 0 (8*n+9) at h
    refine ⟨0,3,2,_,⟨?_,(9*n+11)/4,6*n+7,?_,?_,?_,?_,?_⟩,upper ?_ h⟩
    all_goals norm_num
    all_goals omega
  · change Reach 5 0 (32*n+37) at h
    refine ⟨0,3,4,_,⟨?_,(9*n+11)/4,6*n+7,?_,?_,?_,?_,?_⟩,upper ?_ h⟩
    all_goals norm_num
    all_goals omega
  · change Reach 6 0 (64*n+77) at h
    refine ⟨0,5,3,_,⟨?_,(9*n+11)/4,24*n+29,?_,?_,?_,?_,?_⟩,upper ?_ h⟩
    all_goals norm_num
    all_goals omega
  · change Reach 5 0 (32*n+43) at h
    refine ⟨4,2,1,_,⟨?_,36*n+49,48*n+65,?_,?_,?_,?_,?_⟩,upper ?_ h⟩
    all_goals norm_num
    all_goals omega
  · change Reach 6 0 (64*n+87) at h
    refine ⟨6,1,1,_,⟨?_,144*n+197,96*n+131,?_,?_,?_,?_,?_⟩,upper ?_ h⟩
    all_goals norm_num
    all_goals omega

theorem write_other {n : ℕ} (mark : n%12=5) (bits : n%128=125)
    (entry : Enter n other) : ∃ r s t y, Triple n 49 r s t y ∧ Comes n 12 y := by
  obtain ⟨a,mem,h⟩ := entry
  simp only [other,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · change Reach 6 0 (64*n+113) at h
    refine ⟨2,4,2,_,⟨?_,9*n+16,48*n+85,?_,?_,?_,?_,?_⟩,upper ?_ h⟩
    all_goals norm_num
    all_goals omega
  · change Reach 5 0 (32*n+57) at h
    refine ⟨4,1,2,_,⟨?_,36*n+65,24*n+43,?_,?_,?_,?_,?_⟩,upper ?_ h⟩
    all_goals norm_num
    all_goals omega
  · change Reach 7 0 (128*n+229) at h
    refine ⟨4,1,4,_,⟨?_,36*n+65,24*n+43,?_,?_,?_,?_,?_⟩,upper ?_ h⟩
    all_goals norm_num
    all_goals omega

theorem write_narrow {n : ℕ} (mark : n%12=5) (bits : n%2048=2037)
    (entry : Enter n narrow) : ∃ r s y, Pair n r s y ∧ Comes n 12 y := by
  obtain ⟨a,mem,h⟩ := entry
  simp only [narrow,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · change Reach 1 0 (2*n+7) at h
    refine ⟨2,2,_,⟨?_,(3*n+11)/2,?_,?_,?_⟩,upper ?_ h⟩
    all_goals norm_num
    all_goals omega
  · change Reach 5 0 (32*n+117) at h
    refine ⟨2,6,_,⟨?_,(3*n+11)/2,?_,?_,?_⟩,upper ?_ h⟩
    all_goals norm_num
    all_goals omega
  · change Reach 7 0 (128*n+469) at h
    refine ⟨2,8,_,⟨?_,(3*n+11)/2,?_,?_,?_⟩,upper ?_ h⟩
    all_goals norm_num
    all_goals omega
  · change Reach 2 0 (4*n+15) at h
    refine ⟨4,1,_,⟨?_,6*n+23,?_,?_,?_⟩,upper ?_ h⟩
    all_goals norm_num
    all_goals omega
  · change Reach 6 0 (64*n+245) at h
    refine ⟨4,5,_,⟨?_,6*n+23,?_,?_,?_⟩,upper ?_ h⟩
    all_goals norm_num
    all_goals omega

end CollatzMarks.Seventh
