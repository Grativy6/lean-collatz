import CollatzMarks.Second.Window

/-! The complete second rise introduces only three possible
queries for a smaller visitor at any allowance up to thirteen. -/
namespace CollatzMarks.Second
open IntervalMap PairArrival Entrance
variable {n r s p d i a b c B w : ℕ}

def Further (p n r d : ℕ) :=
  (r=2 ∧ 11≤d ∧ AtCost p (64*(n+1)+1) d) ∨
  (r=2 ∧ 12≤d ∧ AtCost p (128*(n+1)+3) d) ∨
  (r=3 ∧ 12≤d ∧ AtCost p (128*(n+1)+1) d)

theorem query_iff (runs : Runs n r i) (small : p<n) (cap : d≤13) :
    Side p n r i d ↔ i=2 ∧ Further p n r d := by
  rw [factor runs small]
  constructor
  · rintro ⟨b,c,a,B,w,shape,pay,hit⟩
    have list := shape.listed runs.first runs.length pay cap
    have cost := (threshold list).mp pay
    rcases list with ⟨rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩
    · exact ⟨rfl,.inl ⟨rfl,cost.1,hit⟩⟩
    · exact ⟨rfl,.inr (.inl ⟨rfl,by omega,hit⟩)⟩
    · exact ⟨rfl,.inr (.inr ⟨rfl,by omega,hit⟩)⟩
  rintro ⟨rfl,⟨rfl,lo,hit⟩|⟨rfl,lo,hit⟩|⟨rfl,lo,hit⟩⟩
  · have a : Listed 2 2 3 2 15 1 1 := by decide
    exact ⟨_,_,_,_,_,complete a,(threshold a).mpr ⟨lo,.inl rfl⟩,hit⟩
  · have a : Listed 2 2 3 3 15 1 3 := by decide
    exact ⟨_,_,_,_,_,complete a,(threshold a).mpr ⟨by omega,.inr lo⟩,hit⟩
  have a : Listed 3 2 3 3 15 1 1 := by decide
  exact ⟨_,_,_,_,_,complete a,(threshold a).mpr ⟨by omega,.inr lo⟩,hit⟩

theorem same_visitor (runs : Runs n r s) (small : p<n) (cap : d≤13) :
    Seen p n d (2*r+1+2*s) ↔ Seen p n d (2*r+3) ∨ Further p n r d := by
  have len := runs.length
  rw [into_rise runs.turn runs.first (by omega) runs.next small]
  apply or_congr_right
  constructor
  · rintro ⟨i,lo,hi,hit⟩
    exact ((query_iff ⟨runs.turn,runs.first,lo,(pow_dvd_pow 2 hi).trans runs.next⟩ small cap).mp hit).2
  intro yes
  have short : Runs n r 2 := ⟨runs.turn,runs.first,le_rfl,(pow_dvd_pow 2 len).trans runs.next⟩
  exact ⟨2,le_rfl,len,(query_iff short small cap).mpr ⟨rfl,yes⟩⟩

def HasLater (n r s d : ℕ) := ∃ p>0, p<n ∧ Seen p n d (2*r+1+2*s)

theorem has_iff (h : Runs n r s) (cap : d≤13) :
    HasLater n r s d ↔ Has n r d ∨
    (r=2 ∧ 11≤d ∧ Sender n (64*(n+1)+1) d) ∨
    (r=2 ∧ 12≤d ∧ Sender n (128*(n+1)+3) d) ∨
    (r=3 ∧ 12≤d ∧ Sender n (128*(n+1)+1) d) := by
  constructor
  · rintro ⟨p,lo,lt,hit⟩
    rcases (same_visitor h lt cap).mp hit with old|⟨e,g,route⟩|⟨e,g,route⟩|⟨e,g,route⟩
    · exact .inl ⟨p,lo,lt,old⟩
    · exact .inr (.inl ⟨e,g,p,lo,lt,route⟩)
    · exact .inr (.inr (.inl ⟨e,g,p,lo,lt,route⟩))
    exact .inr (.inr (.inr ⟨e,g,p,lo,lt,route⟩))
  rintro (⟨p,lo,lt,x⟩|⟨e,g,p,lo,lt,x⟩|⟨e,g,p,lo,lt,x⟩|⟨e,g,p,lo,lt,x⟩)
  · exact ⟨p,lo,lt,(same_visitor h lt cap).mpr (.inl x)⟩
  · exact ⟨p,lo,lt,(same_visitor h lt cap).mpr (.inr (.inl ⟨e,g,x⟩))⟩
  · exact ⟨p,lo,lt,(same_visitor h lt cap).mpr (.inr (.inr (.inl ⟨e,g,x⟩)))⟩
  exact ⟨p,lo,lt,(same_visitor h lt cap).mpr (.inr (.inr (.inr ⟨e,g,x⟩)))⟩

theorem nothing_before (h : Runs n r s) (low : d≤10) :
    HasLater n r s d ↔ Has n r d := by
  rw [has_iff h (by omega),or_iff_left]
  rintro (⟨_,a,_⟩|⟨_,a,_⟩|⟨_,a,_⟩) <;> omega

end CollatzMarks.Second
