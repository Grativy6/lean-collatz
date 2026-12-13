import CollatzMarks.Mixed.Timing

/-! Between consecutive switches record the shortcut clocks (i,j).
Walking along the list, add i-j. The maximum prefix score selects
a single switch. It works for every live realization in one band. -/
namespace CollatzMarks.Phase
open Stitch

structure Plan where
  index : ℕ
  before : Clocks
  after : Clocks
deriving Repr, DecidableEq

def schedule : List Clocks → Clocks
  | [] => (0,0)
  | c::w => join c (schedule w)

/-- Count sites from zero. Keep the later peak in a tie. -/
def pick : List Clocks → Plan
  | [] => ⟨0,(0,0),(0,0)⟩
  | c::w =>
    let p := pick w
    let a := join c p.before
    if 0 ≤ lag a then ⟨p.index+1,a,p.after⟩
    else ⟨0,(0,0),join a p.after⟩

private theorem zero (a : Clocks) : join (0,0) a=a := by simp [join]

theorem cost (w : List Clocks) :
    join (pick w).before (pick w).after=schedule w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [schedule,←ih,←assoc]
    simp only [pick]
    split
    · rfl
    · exact zero _

theorem cut (w : List Clocks) :
    (pick w).index ≤ w.length ∧
    schedule (w.take (pick w).index)=(pick w).before ∧
    schedule (w.drop (pick w).index)=(pick w).after := by
  induction w with
  | nil => exact ⟨le_rfl,rfl,rfl⟩
  | cons c w ih =>
    simp only [pick]
    split
    · simpa only [List.length_cons,Nat.add_le_add_iff_right,List.take_succ_cons,
        List.drop_succ_cons,schedule,ih.2.1,ih.2.2,and_true] using ih.1
    · exact ⟨Nat.zero_le _,rfl,by simp only [List.drop_zero,schedule,assoc,cost]⟩

theorem peak (w : List Clocks) (n : ℕ) :
    lag (schedule (w.take n)) ≤ lag (pick w).before := by
  induction w generalizing n with
  | nil => simp [schedule,pick]
  | cons c w ih =>
    have z : lag (0,0)=0 := rfl
    simp only [pick]
    cases n with
    | zero =>
      simp only [List.take_zero,schedule,z]
      split <;> simp_all only [le_refl]
    | succ n =>
      simp only [List.take_succ_cons,schedule]
      have bound : lag (join c (schedule (w.take n))) ≤ lag (join c (pick w).before) := by
        rw [lag_add,lag_add]
        exact add_le_add_right (ih n) _
      split
      · exact bound
      · rw [z];omega

def InBand (k x : ℕ) := k≤x ∧ x<2*k ∧ Live x

inductive Route (k : ℕ) : ℕ → ℕ → List Clocks → List ℕ → Prop
  | one {x} : InBand k x → Route k x x [] [x]
  | link {x y z c w l} : InBand k x → Shows shortcut (3*x+2) y c →
      Route k y z w l → Route k x z (c::w) (x::l)

/-- The site at the selected index works, preserving the exact two
sub-schedules. Only the meeting clocks enter the selection. -/
theorem Route.selected {x z k : ℕ} {w : List Clocks} {l : List ℕ}
    (path : Route k x z w l) :
    ∃ p, l[(pick w).index]?=some p ∧ InBand k p ∧
      Shows shortcut x p (pick w).before ∧
      Shows shortcut (3*p+2) (3*z+2) (pick w).after := by
  induction path with
  | @one x h => exact ⟨x,rfl,h,rfl,rfl⟩
  | @link x y z c w l h edge _ ih =>
    obtain ⟨p,entry,good,front,back⟩ := ih
    have hit := edge.joined front
    simp only [pick]
    split
    · rename_i order
      unfold lag at order
      exact ⟨p,entry,good,drop_left (i:=(join c (pick w).before).1)
        (j:=(join c (pick w).before).2) h.2.2 good.2.2 (by unfold InBand at h good;omega)
        (by omega) hit,back⟩
    · rename_i order
      unfold lag at order
      have new : Shows shortcut (3*x+2) (3*p+2) (join c (pick w).before) :=
        drop_right h.2.2 good.2.2 (by unfold InBand at h good;omega) (by omega) hit
      exact ⟨x,rfl,h,rfl,new.joined back⟩

end CollatzMarks.Phase
