import CollatzMarks.FiveExit.Arrivals

/-! Complete answer through tick 12k+16 on the lower branch.
None records a precise deadline. It says nothing about later ticks. -/
namespace CollatzMarks.FiveExit.Fork
open Beyond IntervalMap Entrance Reverse
variable {n k m d j : ℕ}

def schedule (k m : ℕ) : Option ℕ :=
  if k≤11 ∧ m%4=2 then some 14
  else if (k=10 ∧ m%8=3) ∨ (12≤k ∧ k≤14 ∧ m%16=14) then some 16
  else none

def Result (n k d : ℕ) : Option ℕ → Prop
  | some j => j≤16 ∧ First n k d j
  | none => Clear n d (12*k+16)

theorem classify (c : Track n k m) (hi : 10≤k) (b : Band n n d 8 12) :
    Result n k d (schedule k m) := by
  unfold schedule
  split
  · rename_i h
    exact ⟨by decide,even_arrival c hi h.1 h.2 b⟩
  split
  · rename_i h
    rcases h with ⟨rfl,r⟩ | ⟨large,early,r⟩
    · exact ⟨le_rfl,odd_arrival c r b⟩
    exact ⟨le_rfl,third_arrival c large early r b⟩
  change Clear n d (12*k+16)
  by_cases h0 : m%4=0
  · exact zero c hi h0 b
  by_cases h1 : m%4=1
  · exact one c hi h1 b
  by_cases h7 : m%8=7
  · exact seven c hi h7 b
  by_cases h3 : m%8=3
  · exact three c (by omega) h3 b
  by_cases h2 : m%8=2
  · exact two c (by omega) h2 b
  by_cases h6 : m%16=6
  · exact six c (by omega) h6 b
  exact fourteen c (by omega) (by omega) b

theorem through (c : Track n k m) (hi : 10≤k) (tag : n%3^d≤1) :
    Result n k d (schedule k m) :=
  classify c hi (wide c.head tag (by decide) (by decide))

theorem log_budget (c : Track (3^d+6) k m) (hi : 10≤k) (big : 2≤d) :
    Result (3^d+6) k (Nat.log 3 (3^d+6)) (schedule k m) := by
  have div : 3∣3^d+6 := dvd_add (dvd_pow_self 3 (by omega : d≠0)) (by decide)
  have src : 3^d+6=3^d*1+6 := by simp
  have slim := Beyond.six.start src c.head div
  rw [price big]
  exact classify c hi (quiet_six.extend src slim c.head (by decide) (by decide))

theorem missed (c : Track n k m) (hi : 10≤k) (tag : n%3^d≤1) :
    Clear n d (12*k+16) ↔ schedule k m=none := by
  have h := through c hi tag
  unfold schedule at h ⊢
  split_ifs at h ⊢
  · exact iff_of_false (fun a => by have := (h.2 _).mp a;omega) (by simp)
  · exact iff_of_false (fun a => by have := (h.2 _).mp a;omega) (by simp)
  exact iff_of_true h rfl

theorem excludes (c : Track n k m) (hi : 10≤k) (yes : schedule k m≠none) :
    ∃ p>0, p<n ∧ ∃ i≤12*k+16, ∃ t,
      (collatzStep^[i]) n=(collatzStep^[t]) p ∧ oddMoves p t≤oddMoves n i := by
  have h := mt (missed c hi (d:=0) (by norm_num;omega)).mp yes
  unfold Clear at h
  push Not at h
  obtain ⟨p,pos,low,i,early,j,go,fee⟩ := h
  exact ⟨p,pos,low,i,early,j,go.symm,by omega⟩

theorem least (bad : Minimum n) (c : Track n k m) (hi : 10≤k) : schedule k m=none := by
  by_contra yes
  obtain ⟨p,pos,low,i,_,j,go,_⟩ := excludes c hi yes
  exact low.not_ge (bad.floor pos ⟨i,j,go⟩)

end CollatzMarks.FiveExit.Fork
