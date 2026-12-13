import CollatzMarks.Second.Choices

/-! The binary conditions certify the existence of the second
odd update, as well as the precise length of the first rise. -/
namespace CollatzMarks.Second
open Entrance IntervalMap PairArrival ExitBudget
variable {n r s : ℕ}

theorem two_rows (t : Turn n r) (long : 2≤r) :
    n%32=27 ↔ r=2 ∧ 4∣halfway n r+1 := by
  obtain ⟨_,_,left,_⟩ := sizes t long
  obtain ⟨u,base,odd,_⟩ := t
  by_cases eq : r=2
  · subst r
    have top := end_eq base
    norm_num at base top
    omega
  have : 8∣n+1 := (pow_dvd_pow 2 (by omega : 3≤r)).trans ⟨u,base⟩
  omega

theorem three_rows (t : Turn n r) (long : 2≤r) :
    n%64=39 ↔ r=3 ∧ 4∣halfway n r+1 := by
  obtain ⟨_,_,left,_⟩ := sizes t long
  obtain ⟨u,base,odd,_⟩ := t
  rcases lt_trichotomy r 3 with lt|eq|gt
  · rw [show r=2 by omega] at base
    norm_num at base;omega
  · subst r
    have top := end_eq base
    norm_num at base top
    omega
  have : 16∣n+1 := (pow_dvd_pow 2 (by omega : 4≤r)).trans ⟨u,base⟩
  omega

theorem turn_two (lo : n%32=27) : Runs n 2 2 := by
  let u := (n+1)/4
  have h : n+1=2^2*u := by unfold u;norm_num;omega
  have e := end_eq h
  norm_num at h e
  have t : Turn n 2 := ⟨u,h,by omega,by omega⟩
  exact ⟨t,le_rfl,le_rfl,((two_rows t le_rfl).mp lo).2⟩

theorem turn_three (lo : n%64=39) : Runs n 3 2 := by
  let u := (n+1)/8
  have h : n+1=2^3*u := by unfold u;norm_num;omega
  have e := end_eq h
  norm_num at h e
  have t : Turn n 3 := ⟨u,h,by omega,by omega⟩
  exact ⟨t,by decide,le_rfl,((three_rows t (by decide)).mp lo).2⟩

def Added (n : ℕ) :=
  (n%32=27 ∧ n%531441∈gains) ∨ (n%64=39 ∧ n%531441=141163)

instance (n : ℕ) : Decidable (Added n) := by unfold Added;infer_instance

def Later (n r d : ℕ) :=
  ∃ s≥1, 2^s∣halfway n r+1 ∧ HasLater n r s d

theorem initial (t : Turn n r) (long : 2≤r) (d : ℕ) : Has n r d → Later n r d := by
  have odd := (sizes t long).2.1
  exact fun h => ⟨1,le_rfl,by norm_num;omega,by rwa [HasLater,show 2*r+1+2*1=2*r+3 by omega]⟩

theorem complete_window (t : Turn n r) (long : 2≤r) (high : 7≤n) {d : ℕ}
    (cap : d≤13) :
    Later n r d ↔ Has n r d ∨ (4∣halfway n r+1 ∧ Route n r d) := by
  constructor
  · rintro ⟨s,lo,run,yes⟩
    by_cases e : s=1
    · subst s
      left
      rwa [HasLater,show 2*r+1+2*1=2*r+3 by omega] at yes
    have h : Runs n r s := ⟨t,long,by omega,run⟩
    rcases (classification h high cap).mp yes with old|extra
    · exact .inl old
    exact .inr ⟨(pow_dvd_pow 2 h.length).trans run,extra⟩
  rintro (yes|⟨room,extra⟩)
  · exact initial t long _ yes
  exact ⟨2,by decide,room,(classification ⟨t,long,le_rfl,room⟩ high cap).mpr (.inr extra)⟩

end CollatzMarks.Second
