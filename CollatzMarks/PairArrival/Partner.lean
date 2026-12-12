import CollatzMarks.NextCheckpoint.Grid

/-! The first failed adjacent pair supplies a second odd target.
Both searches compare incoming starts with k, even though the second
target is larger than twice k. -/
namespace CollatzMarks.PairArrival
open Thin IntervalMap Incoming
open private envelope from CollatzMarks.Window

def partner (d h r : ℕ) := smaller (3*r+2) (d+1) 6 2 h
def addresses (d h : ℕ) := (keptTrits d h).filter fun r => !partner d h r

variable {k d h : ℕ}

theorem head (k : ℕ) : shortcut (2*k+1)=3*k+2 := by
  rw [shortcut,if_neg (by omega)]
  omega

theorem price (k d h : ℕ) :
    partner d h (k%3^d)=true ↔ Wins (shortcut (2*k+1)) (d+1) 6 2 h := by
  have eq : shortcut (2*k+1)=3*(k%3^d)+2+3^(d+1)*(k/3^d) := by
    rw [head,pow_succ',Nat.mul_assoc]
    have := Nat.mod_add_div k (3^d)
    omega
  exact semantics (by rw [head];omega) eq

/-- Count ordinary odd moves on each path. No incoming time limit. -/
theorem partner_iff (floor : 2^(d+4)*3^d≤k) (fuel : 3^d<2^h) :
    partner d h (k%3^d)=true ↔ Before k (2*k+1) d := by
  rw [price]
  exact (scaled (by omega) (by rw [head];omega) (by decide) (by omega) floor fuel).symm

theorem exact_pair (odd : k%2=1) (floor : 2^(d+4)*3^d≤k) (fuel : 3^d<2^h) :
    k%3^d ∈ addresses d h ↔ ¬Contact k d ∧ ¬Before k (2*k+1) d := by
  rw [addresses,List.mem_filter,keptTrits,List.mem_filter,List.mem_range,
    ←exact_test odd floor fuel,←partner_iff floor fuel]
  simp [Nat.mod_lt k (by positivity : 0<3^d)]

/-- Sound for every depth, even when the exact test's floor is unavailable. -/
theorem survives (bad : Minimum k) (d h : ℕ) : k%3^d∈addresses d h := by
  rw [addresses,List.mem_filter,Bool.not_eq_true']
  refine ⟨retained bad d h,Bool.eq_false_iff.mpr ?_⟩
  rw [Ne,price]
  rintro ⟨p,pos,s,_,hit,_,gain⟩
  have even : Meet k (2*k) := ⟨0,1,by simp [collatzStep]⟩
  have contact : Meet (2*k+1) p :=
    ⟨_,_,(ordinary_shortcut (2*k+1)).trans (hit.symm.trans (profile_bill s p).2.symm)⟩
  have low := bad.floor pos (even.trans (bad.twins.trans contact))
  have pay := (envelope s p).1
  rw [hit,head] at pay
  change 3^(odds s p)*(p+1)≤_ at pay
  have no : 2*3^(odds s p)*(k+1)≤6*2^s*(k+1) := by
    calc
      _ ≤ 2*(3^(odds s p)*(p+1)) := by
        rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ ≤ 2*(2^s*(3*k+2+1)) := Nat.mul_le_mul_left _ pay
      _ = _ := by ring
  exact gain.not_ge (Nat.le_of_mul_le_mul_right no (by omega))

end CollatzMarks.PairArrival
