import CollatzMarks.VisitRay.Tail
import CollatzMarks.VisitRay.Replacement
import CollatzMarks.VisitRay.Separation

/-! In a large region a smaller visitor can be chosen to stay
smaller after every lift, at no extra odd cost. Conversely a route
winning on the tail already has a smaller representative at the base. -/
namespace CollatzMarks.VisitRay
open Reverse
variable {n p i j d u g a b c e y z : ℕ}

private theorem sandwich (gap : Gap g (a*e) (b*c)) (pc : 0<c) (pe : 0<e)
    (lo : c*n ≤ a*y) (hi : b*y ≤ (n+z)*e) (room : g*z<n) :
    b*c ≤ a*e := by
  by_contra! lt
  have bad : (g+1)*n*(c*e) ≤ g*(n+z)*(c*e) := calc
    _ = ((g+1)*e)*(c*n) := by ring
    _ ≤ ((g+1)*e)*(a*y) := Nat.mul_le_mul_left _ lo
    _ = ((g+1)*(a*e))*y := by ring
    _ ≤ (g*(b*c))*y := Nat.mul_le_mul_right _ (gap.1 lt)
    _ = (g*c)*(b*y) := by ring
    _ ≤ (g*c)*((n+z)*e) := Nat.mul_le_mul_left _ hi
    _ = _ := by ring
  have h := Nat.le_of_mul_le_mul_right bad (Nat.mul_pos pc pe)
  rw [Nat.add_mul,Nat.mul_add] at h
  omega

theorem stride_iff (link : Ready n d i p j) :
    velocity n d i p j ≤ stride n d i ↔
    2^halves p j*3^oddMoves n i ≤ 2^halves n i*3^oddMoves p j := by
  have eq : 2^halves n i*3^oddMoves p j*velocity n d i p j =
      2^halves p j*3^oddMoves n i*stride n d i := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using slopes link
  rw [←Nat.mul_le_mul_left_iff (show 0 < 2^halves n i * 3^oddMoves p j by positivity),eq]
  exact Nat.mul_le_mul_right_iff (by unfold stride;positivity)

private theorem rev_stride (link : Ready n d i p j)
    (high : 2^halves n i*3^oddMoves p j ≤ 2^halves p j*3^oddMoves n i) :
    stride n d i ≤ velocity n d i p j := by
  by_contra! less
  have eq := Nat.le_antisymm ((stride_iff link).mp less.le) high
  have balance := slopes link
  rw [Nat.mul_right_comm,Nat.mul_right_comm (3^oddMoves n i),
    Nat.mul_comm (3^oddMoves p j), Nat.mul_comm (3^oddMoves n i),eq] at balance
  exact less.ne (Nat.eq_of_mul_eq_mul_left (by positivity) balance)

/-- A small cost and a sufficient margin, independent of the number
of halvings. -/
structure Margin (n d i g u : ℕ) : Prop where
  gap : Spaced g u
  target : oddMoves n i ≤ u
  extra : d ≤ u
  base : 323*(oddMoves n i+d) ≤ n
  width : g*(15*(oddMoves n i+d)) < n

theorem permanent (margin : Margin n d i g u) (visit : By n d i) :
    ∃ p<n, ∃ j, Ready n d i p j ∧ velocity n d i p j ≤ stride n d i := by
  obtain ⟨p,lt,j,m,meet,paid⟩ := (at_base ..).mp visit
  obtain ⟨q,t,tag,orig,hit,fee,weight⟩ := replace_path m lt.le
    ((Nat.mul_le_mul_left _ paid).trans margin.base)
  have low : q<n := orig.elim id (fun h => h.1 ▸ lt)
  have ok : Ready n d i q t := ⟨tag,hit.trans meet,fee.trans paid⟩
  refine ⟨q,low,t,ok,(stride_iff ok).mpr ?_⟩
  have sep := compare_powers margin.gap margin.target
    ((fee.trans paid).trans (Nat.add_le_add_left margin.extra _)) (halves q t) (halves n i)
  have hi := weight.2
  rw [hit,meet] at hi
  exact sandwich sep.flip (by positivity) (by positivity) (envelope n i).1 hi
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ paid)).trans_lt margin.width)

theorem already (mark : n%12=5) (margin : Margin n d i g u) (tail : Tail n d i) :
    By n d i := by
  by_contra none
  obtain ⟨p,j,link,wins⟩ := tail
  have high : n≤p := le_of_not_gt fun lt => none ((at_base ..).mpr ⟨p,lt,j,link⟩)
  obtain ⟨q,t,tag,source,hit,fee,weight⟩ := replace_path (j:=i) mark le_rfl
    ((Nat.mul_le_mul_left _ (Nat.le_add_right ..)).trans margin.base)
  rcases source with low|⟨rfl,rfl⟩
  · exact none ((at_base ..).mpr ⟨q,low,t,tag,hit,fee.trans (Nat.le_add_right ..)⟩)
  have sep := compare_powers margin.gap margin.target
    (link.2.2.trans (Nat.add_le_add_left margin.extra _)) (halves p j) (halves q t)
  have lo := (Nat.mul_le_mul_left (3^oddMoves p j) high).trans (envelope p j).1
  rw [link.2.1] at lo
  have opposite := sandwich sep (by positivity) (by positivity) lo weight.2
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right ..))).trans_lt margin.width)
  exact wins.elim (rev_stride link opposite).not_gt fun bad => high.not_gt bad.2

end CollatzMarks.VisitRay
