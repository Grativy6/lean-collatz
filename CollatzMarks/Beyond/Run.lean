import CollatzMarks.Beyond.Fall

/-! A single exit after r rungs takes 2r+1 ordinary moves.
The original comparison point and the price of earlier rungs
survive the change of base. -/
namespace CollatzMarks.Beyond
open IntervalMap PairArrival Entrance ExitBudget Reverse Halving
variable {n k z r m b u d : ℕ}

theorem exit_facts (t : Turn k r) (live : 0<r) :
    endValue k r=2*halfway k r ∧ halfway k r%2=1 ∧ halfway k r%3=1 := by
  obtain ⟨v,src,_,out⟩ := t
  have value := end_eq src
  have := dvd_mul_of_dvd_left (dvd_pow_self 3 live.ne') v
  unfold halfway;omega

theorem Band.single (ok : Band n k d m b) (t : Turn k r) (live : 0<r)
    (large : n≤halfway k r) (limit : u<4*m) (price : 2^r*(m+2*u)≤3^r*b) :
    Band n (halfway k r) (d+r) m u := by
  obtain ⟨eq,odd,tag⟩ := exit_facts t live
  have top := ok.climb (show 2^r∣k+1 from ⟨_,t.choose_spec.1⟩) price
  exact top.free eq large (.inl odd) (.inr (.inr (.inl ⟨odd,tag,limit⟩))) le_rfl

theorem Band.cross (ok : Band n k d m b) (t : Turn k r) (long : 2≤r)
    (limit : u<4*m) (price : 2^r*(m+2*u)≤3^r*b) :
    Band n (halfway k r) (d+r) m u :=
  ok.single t (by omega) (ok.high.trans (sizes t long).1) limit price

theorem Band.reset (ok : Band n k d m m) (t : Turn k r) (long : 3≤r) :
    Band n (halfway k r) (d+r) m m := by
  have := ok.unit
  exact ok.cross t (by omega) (by omega) (grown (by norm_num;omega : 2^3*(m+2*m)≤3^3*m) long)

theorem Band.double_room (ok : Band n k d m m) (t : Turn k r) (long : 5≤r) :
    Band n (halfway k r) (d+r) m (3*m) := by
  have := ok.unit
  exact ok.cross t (by omega) (by omega)
    (grown (by norm_num;omega : 2^5*(m+2*(3*m))≤3^5*m) long)

theorem Band.bridge (ok : Band n k d m (3*m)) (t : Turn k r) (live : 0<r)
    (large : n≤halfway k r) : Band n (halfway k r) (d+r) m m := by
  have := ok.unit
  exact ok.single t live large (by omega)
    (grown (by norm_num;omega : 2^1*(m+2*m)≤3^1*(3*m)) live)

def Clear (n d t : ℕ) := ∀ p>0, p<n → ¬Seen p n d t

theorem clear_iff {t : ℕ} :
    Clear n d t ↔ ¬Sender n ((collatzStep^[t]) n) (oddMoves n t+d) := by
  simp only [Clear,at_last,Sender,not_exists,not_and]

theorem Band.clear {t a : ℕ} (ok : Band n k (d+a) m b)
    (eq : (collatzStep^[t]) n=k) (paid : oddMoves n t=a) : Clear n d t := by
  rw [clear_iff,eq,paid,Nat.add_comm a]
  exact ok.here

theorem Clear.earlier {t j : ℕ} (ok : Clear n d t) (le : j≤t) :
    Clear n d j := fun p pos low hit => ok p pos low (hit.extend le)

end CollatzMarks.Beyond
