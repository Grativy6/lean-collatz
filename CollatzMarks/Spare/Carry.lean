import CollatzMarks.Spare.Meter

/-! A bounded record works at every allowance above the
stated height. It suffices to include the two run lengths
or a bounded binary residue, together with the exit bit. -/
namespace CollatzMarks.Spare
open Entrance Halving IntervalMap PairArrival
open Second (Later)
variable {n x y r s u v i b c d a w : ℕ}

def Prior (n r s d : ℕ) := Later n r d ∨ r+s=3

def Ready (n r s d : ℕ) := r+s≤6 ∨ r≤3 ∨
  (4≤r ∧ ∃ i, 0 < i ∧ i < s ∧ Hit n r i d)

theorem view (q : Stage n r s) :
    Extra n r s d ↔ Prior n r s d ∨ Double n r s ∧ Ready n r s d := by
  rw [q.decision,Rescue,Prior,Ready,or_assoc]
  by_cases lo : r≤3
  · simp [lo]
  have high : 4≤r := by omega
  rw [q.assess high,and_iff_right high]

def Same (x r s y u v d : ℕ) :=
  (r=u ∧ s=v) ∨ x ≡ y [MOD 2^(4*d+12)]

theorem Same.swap (h : Same x r s y u v d) : Same y u v x r s d :=
  h.elim (fun t => .inl ⟨t.1.symm,t.2.symm⟩) fun t => .inr t.symm

private theorem prior_transfer (p : Stage x r s) (q : Stage y r s)
    (tag : x ≡ y [MOD 3^d]) (ok : Second.Opportunity x r d) : Second.Opportunity y r d := by
  obtain ⟨j,b,c,a,B,w,live,room,h,pay,test⟩ := ok
  have le : j≤s := le_of_not_gt fun lt => p.stop ((pow_dvd_pow 2 lt).trans room)
  rw [Second.carry_tag tag] at test
  exact ⟨j,b,c,a,B,w,live,(pow_dvd_pow 2 le).trans q.run,h,pay,test⟩

theorem same_before (p : Stage x r s) (q : Stage y u v)
    (large : 6^d<x) (big : 6^d<y) (same : Same x r s y u v d)
    (tag : x ≡ y [MOD 3^d]) : Later x r d ↔ Later y u d := by
  rcases same with ⟨rfl,rfl⟩|bits
  · rw [Second.two_runs p.turn p.long large.le,Second.two_runs q.turn q.long big.le,
      Second.first_same p.turn q.turn p.long large.le big.le tag]
    exact or_congr_right ⟨prior_transfer p q tag,prior_transfer q p tag.symm⟩
  exact Second.reader p.turn q.turn p.long q.long large.le big.le
    (bits.of_dvd (pow_dvd_pow 2 (by omega))) tag

private theorem short (p : Stage x r s) (q : Stage y u v)
    (same : Same x r s y u v d) (lo : r+s≤6) : u=r ∧ v=s := by
  rcases same with ⟨rfl,rfl⟩|bits
  · exact ⟨rfl,rfl⟩
  have eq := Second.length_eq p.turn q.turn (by omega) bits
  subst u
  have lim : s=v := by
    by_contra ne
    have half := Second.second_bits (i:=s+1) p.turn q.turn p.long
      (bits.of_dvd (pow_dvd_pow 2 (by omega)))
    by_cases lt : s<v
    · have whole := (pow_dvd_pow 2 lt).trans q.run
      exact p.stop (Nat.dvd_of_mod_eq_zero ((show (halfway x r+1)%2^(s+1)=
        (halfway y r+1)%2^(s+1) from half.add_right 1).trans (Nat.mod_eq_zero_of_dvd whole)))
    have whole := (pow_dvd_pow 2 (by omega : v+1≤s)).trans p.run
    have link := (half.symm.of_dvd (pow_dvd_pow 2 (by omega : v+1≤s+1))).add_right 1
    exact q.stop (Nat.dvd_of_mod_eq_zero ((show (halfway y r+1)%2^(v+1)=
      (halfway x r+1)%2^(v+1) from link).trans (Nat.mod_eq_zero_of_dvd whole)))
  exact ⟨rfl,lim.symm⟩

theorem prior (p : Stage x r s) (q : Stage y u v)
    (large : 6^d<x) (big : 6^d<y) (same : Same x r s y u v d)
    (tag : x ≡ y [MOD 3^d]) : Prior x r s d ↔ Prior y u v d := by
  rw [Prior,Prior,same_before p q large big same tag]
  apply or_congr_right
  constructor
  · intro tiny;obtain ⟨rfl,rfl⟩ := short p q same (by omega);exact tiny
  intro tiny;obtain ⟨rfl,rfl⟩ := short q p same.swap (by omega);exact tiny

end CollatzMarks.Spare
