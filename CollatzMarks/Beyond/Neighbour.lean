import CollatzMarks.Beyond.Next

/-! The upper neighbour of a peak is even. If a smaller visitor
can reach it, its last odd update must come from one specific
parent. All routes with a trailing halving are in the band. -/
namespace CollatzMarks.Beyond
open IntervalMap PairArrival Entrance ExitBudget Reverse Halving
open Second (peak)
open private power from CollatzMarks.Halving.Sizes
variable {n r s k x y j d m b : ℕ}

theorem Band.plus_two (ok : Band n k d m b) (run : 2^r∣k+1) (live : 0<r)
    (width : 2^r*(2*m)≤3^r*b) (hit : Sender n (endValue k r+2) (d+r)) :
    ∃ v, 3*v=endValue k r+1 ∧ Sender n v (d+(r-1)) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero live.ne'
  have prev := (pow_dvd_pow 2 (Nat.le_succ _)).trans run
  have prior := ok.rungs prev
  have high := (ok.rungs run).high
  obtain ⟨_,step,_,_⟩ := Mirror.branch run
  change n≤endValue k (l+1) at high
  change 3*endValue k l+1=2*endValue k (l+1) at step
  change ∃ p>0, p<n ∧ AtCost p (endValue k (l+1)+2) (d+(l+1)) at hit
  obtain ⟨p,pos,low,t,go,fee⟩ := hit
  obtain ⟨a,v,odd,eq,reach⟩ := last_odd (by omega : n≤endValue k (l+1)+2)
    low go (d:=d+l) (by simpa only [Nat.add_assoc] using fee)
  cases a with
  | zero =>
    rw [pow_zero,one_mul] at eq
    exact ⟨v,(by omega : 3*v=endValue k (l+1)+1),p,pos,low,reach⟩
  | succ a =>
    let M := 2^l*m
    have full : 2*(2*M)≤3*(3^l*b) := by
      rw [show 2*(2*M)=2^(l+1)*(2*m) by unfold M;ring,←Nat.mul_assoc 3,←pow_succ' 3]
      exact width
    have top : M*(endValue k (l+1)+2+1)≤2^0*(M*(endValue k (l+1)+1)+2*M) := by
      exact le_of_eq (by ring)
    obtain ⟨lo,hi⟩ := pullback step.symm eq (by simp) top full
    exact (prior.block _ v lo hi (.inl odd) ⟨p,pos,low,reach⟩).elim

theorem no_three (div : 3∣x) (high : n≤x) : ¬Sender n x d := by
  rintro ⟨p,_,lt,j,hit,_⟩
  exact no_start div high lt hit

theorem no_neighbour (ok : Band n k d m b) (run : 2^r∣k+1) (high : 2≤r)
    (width : 2^r*(2*m)≤3^r*b) (size : 3*n≤endValue k r+1) :
    ¬Sender n (endValue k r+2) (d+r) := by
  intro hit
  obtain ⟨v,eq,visit⟩ := ok.plus_two run (by omega) width hit
  obtain ⟨u,src⟩ := run
  have div := dvd_mul_of_dvd_left (pow_dvd_pow 3 high) u
  rw [end_eq src] at eq size
  exact no_three (by omega) (by omega) visit

theorem first_neighbour (q : Stage n r s) (tag : n%3^d≤1) (high : 4≤r) :
    ¬Sender n (endValue n r+2) (d+r) := by
  obtain ⟨u,src,_,_⟩ := q.turn
  have size : 3*n≤endValue n r+1 := by
    have hi := Nat.mul_le_mul_right u (power (M:=3) (d:=4) (by decide) high)
    rw [Nat.mul_assoc,←src,←end_eq src] at hi
    omega
  exact no_neighbour (first q tag) ⟨u,src⟩ q.long (grown (by decide : 2^4*(2*8)≤3^4*8) high) size

theorem second_neighbour (q : Stage n r s) (tag : n%3^d≤1) (high : 4≤r)
    (long : 7≤r+s) : ¬Sender n (peak n r s+2) (d+(r+s)) := by
  have prior := (first q tag).cross q.turn q.long (by decide : 16<4*8)
    (grown (by decide : 2^4*(8+2*16)≤3^4*8) high)
  have size : 3*n≤peak n r s+1 := by
    have := q.tall (M:=3) (power (d:=7) (by decide) long);omega
  have width := grown (by decide : 2^1*(2*8)≤3^1*16) q.live
  rw [←Nat.add_assoc]
  by_cases many : 2≤s
  · exact no_neighbour prior q.run many width size
  have s1 : s=1 := by have := q.live;omega
  intro source
  obtain ⟨v,eq,hit⟩ := prior.plus_two q.run q.live width source
  obtain ⟨u,w,src,_,scale,par,_,_,top,_⟩ := q.param
  change 3*v=peak n r s+1 at eq
  subst s
  have base := end_eq src
  norm_num at scale top hit
  have bound : n≤v := by omega
  have two : 2*v%3=2 := by
    have := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : r≠0)) u
    omega
  have parent := (direct_half rfl bound (.inl (by omega))).mp hit
  exact first_neighbour q tag high ((direct_half (by omega : endValue n r+2=2*(2*v))
    (by omega) (.inr two)).mp parent)

end CollatzMarks.Beyond
