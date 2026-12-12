import CollatzMarks.PairArrival.Partner

/-! Ask about the terminal shortcut of the known binary prefix.
Every earlier arrival can be carried to that same target. The test below
only needs one affordable reverse route, repeated for every high part. -/
namespace CollatzMarks.PairArrival
open Thin IntervalMap Incoming Reverse
open private profile_end profile_shift envelope from CollatzMarks.Window

/-- Each even reverse step uses one unit of remaining time without
using an odd step. Stop when there is no longer room for a saving.
A failed search makes no claim about the existence of other routes. -/
def search (z d c g : ℕ) : ℕ → Bool
  | 0 => decide (c<g)
  | h+1 => decide (c<g) ||
    (d != 0 && decide (d≤h) && z%3 != 0 &&
      ((z%3 == 2 && search ((2*z-1)/3) (d-1) (2*c) (3*g) h) ||
        search (2*z) d (2*c) g h))

variable {z d c g h b r k : ℕ}

theorem valid (yes : search z d c g h=true) : smaller z d c g h=true := by
  induction h generalizing z d c g with
  | zero => exact yes
  | succ h ih =>
    rw [search] at yes
    rw [smaller]
    simp only [Bool.or_eq_true,Bool.and_eq_true] at yes ⊢
    rcases yes with win|⟨⟨⟨left,_⟩,_⟩,⟨digit,path⟩|path⟩
    · exact .inl win
    · exact .inr ⟨left,.inl ⟨digit,ih path⟩⟩
    exact .inr ⟨left,.inr (ih path)⟩

def rescue (b r : ℕ) :=
  let u := shortcutProfile b r
  search u.2 u.1 (u.2+1) (r+1) b

/-- The intercept alone supplies a valid upper bound on the growth
ratio for every lift. The incoming path meets the original after b
shortcuts on the original side and at most b on the other side. -/
theorem all_lifts (pass : rescue b r=true) (q : ℕ) :
    ∃ p>0, p<2^b*q+r ∧ ∃ s≤b,
      (shortcut^[s]) p=(shortcut^[b]) (2^b*q+r) ∧ odds s p≤odds b r := by
  let a := odds b r
  let y := (shortcutProfile b r).2
  have high : 3^a*(r+1)≤2^b*(y+1) := by
    unfold y
    rw [profile_end]
    exact (envelope b r).1
  have live : 0<y := by
    by_contra! no
    have pos : 0<r := by
      by_contra! le
      change search y a (y+1) (r+1) b=true at pass
      have null (t : ℕ) : search y a (y+1) (r+1) t=false := by
        cases t <;> simp [search,Nat.eq_zero_of_le_zero no,Nat.eq_zero_of_le_zero le]
      rw [null] at pass
      contradiction
    have rise := ordinary_profile b 0 r
    simp only [mul_zero,zero_add] at rise
    apply no.not_gt
    change 0 < (shortcutProfile b r).2
    rw [←rise]
    exact iter_pos pos _
  have eq : (shortcut^[b]) (2^b*q+r)=y+3^a*q := by
    rw [←profile_end]
    rw [profile_shift]
    exact Nat.add_comm _ _
  have steps : smaller y a (y+1) (r+1) b=true := valid pass
  obtain ⟨p,pos,s,le,hit,cost,gain⟩ := (semantics (by rw [eq];omega) eq).mp steps
  have pay := (envelope s p).1
  rw [hit,eq] at pay
  change 3^(odds s p)*(p+1)≤2^s*(y+3^a*q+1) at pay
  have bound : (r+1)*(y+3^a*q+1)≤(y+1)*(2^b*q+r+1) := by
    have hh := Nat.mul_le_mul_right q high
    ring_nf at hh ⊢
    omega
  have less : (r+1)*3^(odds s p)*(p+1)<(r+1)*3^(odds s p)*(2^b*q+r+1) := by
    calc
      _ ≤ (r+1)*(2^s*(y+3^a*q+1)) := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ pay
      _ = 2^s*((r+1)*(y+3^a*q+1)) := by ring
      _ ≤ 2^s*((y+1)*(2^b*q+r+1)) := Nat.mul_le_mul_left _ bound
      _ = (y+1)*2^s*(2^b*q+r+1) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right gain (by omega)
  have := lt_of_mul_lt_mul_left' less
  exact ⟨p,pos,by omega,s,le,hit,cost⟩

def rows (b : ℕ) := (AfterTurn.kept b).filter fun r => !rescue b r

theorem binary (bad : Minimum k) (b : ℕ) : k%2^b ∈ rows b := by
  rw [rows,List.mem_filter,Bool.not_eq_true']
  refine ⟨AfterTurn.survives bad b,Bool.eq_false_iff.mpr ?_⟩
  intro hit
  obtain ⟨p,pos,small,s,_,go,_⟩ := all_lifts hit (k/2^b)
  rw [Nat.div_add_mod] at small go
  exact small.not_ge (bad.floor pos ⟨_,_,(profile_bill b k).2.trans
    (go.symm.trans (profile_bill s p).2.symm)⟩)

end CollatzMarks.PairArrival
