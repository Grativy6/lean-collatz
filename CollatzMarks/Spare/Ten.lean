import CollatzMarks.Spare.Return

/-! Every additional start at the tenth move makes exactly
one odd shortcut to the unique ninth-move visitor. -/
namespace CollatzMarks.Spare
open Entrance Halving Reverse Thin
open private residue from CollatzMarks.Spare.Quotient
variable {n p r s t i b c a w j : ℕ}

private theorem direct_bound (fee : odds 10 p=10)
    (go : (shortcut^[10]) p=32*(n+1)-w) (small : 5≤w) (le : w≤13) :
    p%2=1 ∧ 3*p+1<2*n := by
  have eq := Second.all_odd fee
  rw [go] at eq
  omega

private theorem paired {e x : ℕ} (even : 2∣e)
    (eq : 2^11*x=3^10*(p+1)+e) (le : x≤16*(n+1)) :
    p%2=1 ∧ 3*p+1<2*n := by
  have pair : 2∣3^10*(p+1) :=
    (Nat.dvd_add_left even).mp (by rw [←eq];exact dvd_mul_of_dvd_left (by decide) _)
  have halves := (by decide : Nat.Coprime 2 (3^10)).dvd_of_dvd_mul_left pair
  refine ⟨by omega,?_⟩
  have bound := Nat.mul_le_mul_left (2^11) le
  rw [eq] at bound
  clear * - bound
  norm_num at bound
  omega

theorem tenth_small (price : oddMoves p j=10) (lt : p<n)
    (tag : n%19683∈tags) (high : 31≤n) (z : Listed r i b c a w)
    (hit : (collatzStep^[j]) p=gate n b c a w) :
    p%2=1 ∧ 3*p+1<2*n := by
  obtain ⟨neg,par,kind⟩ := z.widths
  rw [gate,if_neg neg.not_gt] at hit
  rcases kind with ⟨_,scale,tiny⟩|⟨_,scale,lo,hi⟩
  · rw [scale] at hit
    obtain ⟨t,_,go,fee,mode⟩ := access lt high (.inl rfl)
      (by omega : 16*n≤16*(n+1)-w) (by omega) hit price.le
    rw [price] at fee mode
    have step : t=10 ∨ t=11 := by unfold Form at mode;omega
    obtain ⟨k,le,eq⟩ := Second.address fee step
    rw [go] at eq
    have never : ¬2187∣2^t*(16*(n+1)-w+1) := fun div =>
      residue tag tiny (((by decide : Nat.Coprime 2187 2).pow_right t).dvd_of_dvd_mul_left div)
    have ticks : t=11 := by
      rcases step with rfl|rfl
      · rw [Second.offset,if_pos rfl,add_zero] at eq
        exact (never (by rw [eq];exact dvd_mul_of_dvd_left (by decide) _)).elim
      rfl
    subst t
    have nonzero : k≠0 := by
      rintro rfl
      apply never
      rw [eq,show Second.offset 10 11 0=3^10 by decide]
      exact dvd_add (dvd_mul_of_dvd_left (by decide) _) (by decide)
    have even : 2∣Second.offset 10 11 k := by
      rw [Second.offset,if_neg (by decide)]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ nonzero) _
    have leX : 16*(n+1)-w+1≤16*(n+1) := by clear * - tiny;omega
    exact paired even eq leX
  rw [scale] at hit
  obtain ⟨t,_,go,fee,mode⟩ := access lt high (.inr rfl)
    (by omega : 32*n≤32*(n+1)-w) (by omega) hit price.le
  have ticks : t=10 := by unfold Form at mode;omega
  subst t
  exact direct_bound (fee.trans price) go lo hi

theorem extra_pair (q : Stage n r s) (high : 4≤r) (long : 7≤r+s)
    (gain : Gain n r s) (both : Double n r s) (pos : 0<p) (lt : p<n)
    (hit : (collatzStep^[j]) p=Second.peak n r s/2)
    (cost : oddMoves p j=r+s+10) :
    p%2=1 ∧ 3*p+1=2*source n ∧ j=time r s+1+25 := by
  obtain ⟨_,_,_,_,_,_,row,atGate,paid⟩ := tenth_gate q high long gain both pos lt hit cost
  obtain ⟨odd,low⟩ := tenth_small paid lt gain.member (floor q high) row atGate
  have step : collatzStep p=3*p+1 := by
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  have next : (collatzStep^[2]) p=(3*p+1)/2 := by
    change collatzStep (collatzStep p)=_
    rw [step,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
  have one : oddMoves p 2=1 := by
    simp [oddMoves,oddUpdate,step,odd,show (3*p+1)%2=0 by omega]
  have := Mirror.moves_le p j
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤j)
  rw [oddMoves_add,next,one] at cost
  rw [Nat.add_comm,Function.iterate_add_apply,next] at hit
  obtain ⟨src,ticks⟩ := (unique q high long gain both _ _).mp
    (show Arrives n r s ((3*p+1)/2) u from ⟨by omega,by omega,hit,by omega⟩)
  exact ⟨odd,by omega,by omega⟩

end CollatzMarks.Spare
