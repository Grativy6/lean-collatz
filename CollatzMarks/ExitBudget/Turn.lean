import CollatzMarks.ExitBudget.Carry

/-! The halving immediately after the run. Compute both ordinary clocks
of the RunPair meeting and prove the opposite turn gives no improvement. -/
namespace CollatzMarks.ExitBudget
open Reverse Mirror Mirror.Seventeen
open private carry from CollatzMarks.ExitBudget.Carry

def endValue (n r : ℕ) := (collatzStep^[2*r]) n

variable {r u n j b : ℕ}

theorem end_eq (start : n+1=2^r*u) : endValue n r+1=3^r*u := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r)
  unfold endValue
  rw [row ⟨u,start⟩,start,Nat.mul_left_comm]

theorem after (start : n+1=2^r*u) (exactRun : u%2=1) :
    (collatzStep^[2*r+1]) n=endValue n r/2 ∧ oddMoves n (2*r+1)=r := by
  have odd := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow (n:=r) |>.mul
    (Nat.odd_iff.mpr exactRun))
  have even : (collatzStep^[2*r]) n%2=0 := by
    have h := end_eq start
    unfold endValue at h;omega
  rw [Function.iterate_succ_apply',collatzStep,if_pos (Nat.even_iff.mpr even),oddMoves,
    rise_count ⟨u,start⟩,oddUpdate,if_pos even,add_zero]
  exact ⟨rfl,rfl⟩

private theorem twice (le : 2≤r) (start : n+1=2^r*u) :
    2*n ≤ endValue n r := by
  have cmp : 2*2^r ≤ 3^r := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [pow_add,pow_add 3,←Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have := Nat.mul_le_mul_right u cmp
  rw [Nat.mul_assoc,start.symm,←end_eq start] at this
  omega

/-- An extra halving after the run produces a contact three ordinary
steps earlier on the partner. Its odd count is one less. -/
theorem pair_clock (le : 2≤r) (start : n+1=2^r*u) (extra : endValue n r%4=0) :
    let p := RunPair.partner n
    p<n ∧ p%3=2 ∧
    (collatzStep^[2*r-2]) p=(collatzStep^[2*r+1]) n ∧
    oddMoves p (2*r-2)=r-1 ∧ oddMoves n (2*r+1)=r := by
  have mod4 : n%4=3 := by
    have : 2^2∣n+1 := (pow_dvd_pow 2 le).trans ⟨u,start⟩
    norm_num at this;omega
  obtain ⟨small,unit,identity⟩ := RunPair.partner_facts mod4
  obtain ⟨a,rfl⟩ : ∃ a, r=a+2 := ⟨r-2,by omega⟩
  let p := RunPair.partner n
  have init : p+1=2^a*(3*u) := by
    rw [pow_add 2 a,show (2:ℕ)^2=4 by rfl] at start
    change 4*p+1=3*n at identity
    rw [show 2^a*4*u=4*(2^a*u) by ring] at start
    rw [Nat.mul_left_comm];omega
  let v := endValue p a
  let y := endValue n (a+2)
  have eq : y=3*v+2 := by
    have h : y+1=3*(v+1) := by
      unfold v y;rw [end_eq init,end_eq start,pow_add];ring
    omega
  change y%4=0 at extra
  have ev : v%4=2 := by omega
  have next : (collatzStep^[2]) v=collatzStep y := by
    change collatzStep (collatzStep v)=_
    simp only [collatzStep,Nat.even_iff]
    split_ifs <;> omega
  have paid : oddMoves v 2=1 := by
    have even : oddUpdate v=0 := if_pos (by omega)
    have once : oddUpdate (collatzStep v)=1 := by
      rw [collatzStep,if_pos (by rw [Nat.even_iff];omega)]
      exact if_neg (by omega)
    simp [oddMoves,even,once]
  dsimp only
  refine ⟨small,unit,?_,?_,?_⟩
  · rw [show 2*(a+2)-2=2+2*a by omega,Function.iterate_add_apply,Function.iterate_succ_apply' collatzStep (2*(a+2)) n]
    exact next
  · rw [show 2*(a+2)-2=2*a+2 by omega,oddMoves_add,rise_count ⟨_,init⟩]
    change a+oddMoves v 2=a+2-1
    omega
  rw [oddMoves,rise_count ⟨_,start⟩,oddUpdate,if_pos (by change y%2=0;omega),add_zero]

/-- If the first free halving lands on an odd number, there is no
alternate incoming edge. The observation still exceeds the original. -/
theorem one_even (le : 2≤r) (start : n+1=2^r*u) (odd : u%2=1)
    (single : endValue n r%4=2) (b : ℕ) :
    Touch n (2*r+1) b ↔ Touch n (2*r) b := by
  obtain ⟨atNext,price⟩ := after start odd
  have big := twice le start
  unfold Touch
  rw [atNext,price,rise_count ⟨_,start⟩]
  have eq : 2*(endValue n r/2)=endValue n r := by omega
  rw [carry (.inl (by omega : (endValue n r/2)%2=1)) (by omega),eq]
  rfl

theorem exit_iff (late : 17≤r) (start : source j+1=2^r*u) (odd : u%2=1)
    (lo : 36≤b) (hi : b≤37) :
    Touch (source j) (2*r+1) b ↔ j%729∈At53.units ∨ (3^r*u)%4=1 := by
  have eq := end_eq start
  by_cases extra : endValue (source j) r%4=0
  · obtain ⟨small,unit,hit,bill,paid⟩ := pair_clock (by omega) start extra
    exact iff_of_true ⟨_,_,small,by omega,hit,by omega⟩ (.inr (by omega))
  have par : 3^r%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  have even : (3^r*u)%2=1 := by rw [Nat.mul_mod,par,odd]
  rw [one_even (by omega) start odd (by omega) b,flat late ⟨u,start⟩ lo hi]
  exact ⟨Or.inl,fun h => h.resolve_right (by omega)⟩

end CollatzMarks.ExitBudget
