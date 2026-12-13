import CollatzMarks.Mixed.Necessity

/-! At this allowance the third bit is needed only over one
ternary address. All the other cases keep the same answer. -/
namespace CollatzMarks.Entrance
open IntervalMap ExitBudget PairArrival Reverse
open private same_check from CollatzMarks.Mixed.Twelfth
variable {x y r m : ℕ}

private theorem left (large : 6^12≤x) (pos : 0<m) (run : 2^m∣x+1) :
    Pruned.check m 12 1 x=true ↔ ∃ p>0, p<x ∧ Seen p x 12 (2*m) := by
  rw [Pruned.check_eq,←arrive (by decide : 0<1) large pos (by omega) run]
  simp only [Sender,at_last,rise_count run,endValue]

theorem one_more (large : 6^12≤x) (run : x%8=7) :
    Pruned.check 3 12 1 x=true ↔ Pruned.check 2 12 1 x=true ∨ x%531441=506529 := by
  have h : 2^3∣x+1 := by norm_num;omega
  rw [left large (by decide : 0<3) h,left large (by decide : 0<2)
    ((by decide : 2^2∣2^3).trans h)]
  constructor
  · rintro ⟨p,hp,lt,seen⟩
    by_cases old : Seen p x 12 4
    · exact .inl ⟨p,hp,lt,old⟩
    have hit := (last_even lt (r:=2) h).mp seen
    rw [at_last] at hit
    obtain ⟨j,eq,paid⟩ := hit
    change oddMoves p j≤oddMoves x 5+12 at paid
    have bound := rise_count (r:=3) h
    rw [show 2*3=5+1 by rfl,oddMoves] at bound
    exact .inr (forced_fifth run lt old eq (by omega)).1
  rintro (⟨p,hp,lt,e⟩|tag)
  · exact ⟨p,hp,lt,e.extend (by decide)⟩
  obtain ⟨hp,lt,hit,cost,bill⟩ := at_five tag run
  exact ⟨_,hp,lt,5,by decide,36,hit,by omega⟩

/-- x has three or more initial odd shortcuts. The comparison
start y has exactly two. Their twelve trits agree. -/
theorem comparison (a : Turn x r) (b : Turn y 2) (long : 3≤r)
    (hx : 6^12≤x) (hy : 6^12≤y) (same : x ≡ y [MOD 531441]) :
    Has x r 12 ↔ Has y 2 12 ∨ x%531441=506529 := by
  have xp := phase a (by omega : 2≤r)
  have yp := phase b le_rfl
  have hi : x%8=7 := by
    have : 2^3∣x+1 := (pow_dvd_pow 2 long).trans ⟨_,a.choose_spec.1⟩
    norm_num at this;clear * - this;omega
  have swap (A B C : Prop) : (A ∨ C) ∨ B ↔ (A ∨ B) ∨ C := by tauto
  have l := same_check (m:=2) (c:=1) same (by clear * - xp;norm_num;omega) (by clear * - yp;norm_num;omega) (by decide)
  have h := same_check (m:=3) (c:=2) same (by clear * - xp;norm_num;omega) (by clear * - yp;norm_num;omega) (by decide)
  rw [twelve_iff a (by omega : 2≤r) hx,twelve_iff b le_rfl hy,twelve,twelve,read_depth a (by omega : 2≤r),
    read_depth b le_rfl,min_eq_right long,show min 2 3=2 by decide,Bool.or_eq_true,
    Bool.or_eq_true,one_more hx hi,l,h]
  exact swap _ _ _

theorem unique_split (a : Turn x r) (b : Turn y 2) (long : 3≤r)
    (hx : 6^12≤x) (hy : 6^12≤y) (same : x ≡ y [MOD 531441]) :
    (Has x r 12 ∧ ¬Has y 2 12) ↔ x%531441=506529 := by
  rw [comparison a b long hx hy same]
  refine ⟨fun h => h.1.resolve_left h.2,fun tag => ⟨.inr tag,?_⟩⟩
  have low : y%531441=506529 := (show x%531441=y%531441 from same).symm.trans tag
  rw [split_twelve b le_rfl hy low]
  decide

end CollatzMarks.Entrance
