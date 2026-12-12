import CollatzMarks.ExitBudget.Turn

/-! Lifting w to 2w+1 moves the comparison to a single observation.
The upper bound on the partner remains w. -/
namespace CollatzMarks.ExitBudget
open Mirror Mirror.Seventeen Reverse
open private budget_growth weight_le from CollatzMarks.MovingWindow
open private carry raised from CollatzMarks.ExitBudget.Carry

def lifted (j : ℕ) := 2*source j+1
def anchor0 : ℕ := 133491465672342475183720
def anchor (j : ℕ) := anchor0+2*3^49*j

variable {j p t : ℕ}

theorem lifted_eq (j : ℕ) : lifted j+1=2^18*quotient j := by
  rw [lifted,show 2*source j+1+1=2*(source j+1) by ring,given];ring

theorem anchor_eq (j : ℕ) : 2*endValue (lifted j) 18=anchor j := by
  have eq := end_eq (lifted_eq j)
  norm_num [quotient,anchor,anchor0] at eq ⊢
  omega

private theorem first (small : p<source j) (go : (collatzStep^[t]) p=anchor j) :
    18<oddMoves p t := by
  by_contra! cheap
  have h := budget_growth cheap
  rw [go,←anchor_eq,weight,if_pos (by omega),Nat.mul_div_cancel_left _ (by decide : 0<2),
    end_eq (lifted_eq j)] at h
  have lo := Nat.mul_le_mul_left (3^18) ((weight_le p).trans (by omega : p+1≤source j))
  have bad := h.trans lo
  rw [Nat.mul_left_comm] at bad
  have := Nat.le_of_mul_le_mul_left bad (by decide)
  rw [line] at this
  norm_num [quotient] at this
  omega

theorem anchor_plateau (j : ℕ) :
    Reach (source j) (anchor j) 55 ↔ Reach (source j) (anchor j) 54 := by
  apply plateau (cut:=127) (k:=54) (by decide)
  · rw [line];norm_num [anchor,anchor0];omega
  rw [line];norm_num [anchor,anchor0];omega

theorem forward_lift {r b : ℕ} (late : 17≤r) (run : 2^r∣source j+1)
    (allow : 36≤b) (cap : b≤37) :
    Reach (source j) (endValue (lifted j) (r+1)) (r+1+b) ↔
    Reach (source j) (anchor j) 54 := by
  have lim : source j≤lifted j := by unfold lifted;omega
  have up : 2^(r+1)∣lifted j+1 := by
    rw [lifted,show 2*source j+1+1=2*(source j+1) by ring,pow_succ']
    exact Nat.mul_dvd_mul_left _ run
  have fixed : 2^18∣lifted j+1 := ⟨_,lifted_eq j⟩
  have high := lim.trans (raised fixed)
  have rem := (branch (h:=17) fixed).2.2.2
  unfold endValue
  rw [forward_iff (.inr rfl) (lifted_eq j) lim (by omega) up cap,carry (.inr rem) high]
  rw [show 2*(collatzStep^[2*18]) (lifted j)=anchor j from anchor_eq j]
  rcases show b=36 ∨ b=37 by omega with rfl|rfl
  · rfl
  exact anchor_plateau j

set_option maxRecDepth 9000
set_option maxHeartbeats 4200000
set_option Elab.async false

private theorem stop19 : possible (2*19+1) anchor0 19=false := by decide +kernel
private theorem stop25 : possible (2*25+2) anchor0 25=false := by decide +kernel
private theorem stop26 : possible (2*26+4) anchor0 26=false := by decide +kernel
private theorem stop29 : possible (2*29+6) anchor0 29=false := by decide +kernel
private theorem stop33 : possible (2*33+8) anchor0 33=false := by decide +kernel
private theorem stop37 : possible (2*37+10) anchor0 37=false := by decide +kernel
private theorem stop41 : possible (2*41+12) anchor0 41=false := by decide +kernel
private theorem stop43 : possible (2*43+13) anchor0 43=false := by decide +kernel
private theorem stop45 : possible (2*45+14) anchor0 45=false := by decide +kernel
private theorem stop47 : possible (2*47+15) anchor0 47=false := by decide +kernel
private theorem stop49 : possible (2*49+16) anchor0 49=false := by decide +kernel

/-- All options through cost 54 must spend at least 51. -/
theorem minimum (small : p<source j) (hit : (collatzStep^[t]) p=anchor j) :
    51≤oddMoves p t := by
  by_contra! low
  have start := first small hit
  by_cases h24 : oddMoves p t≤24
  · exact zone (base:=anchor0) (d:=49) (lo:=19) (hi:=24) (e:=1) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [anchor0];omega) stop19
  by_cases h26 : oddMoves p t≤26
  · exact zone (base:=anchor0) (d:=49) (lo:=25) (hi:=26) (e:=2) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [anchor0];omega) stop25
  by_cases h29 : oddMoves p t≤29
  · exact zone (base:=anchor0) (d:=49) (lo:=26) (hi:=29) (e:=4) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [anchor0];omega) stop26
  by_cases h33 : oddMoves p t≤33
  · exact zone (base:=anchor0) (d:=49) (lo:=29) (hi:=33) (e:=6) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [anchor0];omega) stop29
  by_cases h36 : oddMoves p t≤36
  · exact zone (base:=anchor0) (d:=49) (lo:=33) (hi:=36) (e:=8) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [anchor0];omega) stop33
  by_cases h40 : oddMoves p t≤40
  · exact zone (base:=anchor0) (d:=49) (lo:=37) (hi:=40) (e:=10) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [anchor0];omega) stop37
  by_cases h43 : oddMoves p t≤43
  · exact zone (base:=anchor0) (d:=49) (lo:=41) (hi:=43) (e:=12) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [anchor0];omega) stop41
  by_cases h45 : oddMoves p t≤45
  · exact zone (base:=anchor0) (d:=49) (lo:=43) (hi:=45) (e:=13) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [anchor0];omega) stop43
  by_cases h47 : oddMoves p t≤47
  · exact zone (base:=anchor0) (d:=49) (lo:=45) (hi:=47) (e:=14) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [anchor0];omega) stop45
  by_cases h48 : oddMoves p t≤48
  · exact zone (base:=anchor0) (d:=49) (lo:=47) (hi:=48) (e:=15) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [anchor0];omega) stop47
  exact zone (base:=anchor0) (d:=49) (lo:=49) (hi:=50) (e:=16) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [anchor0];omega) stop49

end CollatzMarks.ExitBudget
