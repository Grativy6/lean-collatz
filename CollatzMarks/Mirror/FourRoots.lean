import CollatzMarks.Mirror.UnitLine
import CollatzMarks.Alternates.Roots

/-! On the nonunit third of the 48-move line, a unit companion
through 52 moves must pass one of two exact entry points. -/
namespace CollatzMarks.Mirror.Seventeen
open Reverse

def target (j : ℕ) := 88994310448228316789144+3^48*(2*(2*j))

theorem target_eq (j : ℕ) : 4*(collatzStep^[34]) (source j)=target j := by
  have run : 2^17∣source j+1 := ⟨quotient j,by rw [given,pow_zero,mul_one]⟩
  have eq := row run
  rw [given] at eq
  change 131072*((collatzStep^[34]) (source j)+1)=3^17*(2^17*3^0*quotient j) at eq
  norm_num [quotient,target] at eq ⊢
  omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem table : Alternates.roots 114 88994310448228316789144 48 =
    [82323102574481244158,82323102574481244157,82323102574481244156,82323102574481244159] :=
  by decide +kernel

/-- Leading doublings place every shorter candidate on the same
114-step clock. The four lifted values differ by at most three. -/
theorem padded_entries {j x t : ℕ} (go : (collatzStep^[t]) x=target j)
    (ct : oddMoves x t=48) (le : t≤114) :
    ∃ c≤3, 2^(114-t)*x=4*partner j+c := by
  let d := 114-t
  have time : 114=d+t := (Nat.sub_add_cancel le).symm
  have visit : (collatzStep^[114]) (2^d*x)=target j := by
    rw [time,Nat.add_comm,Function.iterate_add_apply,halve_pow,go]
  have paid : oddMoves (2^d*x) 114=48 := by
    rw [time,oddMoves_add,oddMoves_halves,halve_pow,ct]
  unfold target at visit
  obtain ⟨a,mem,ha⟩ := Alternates.lift visit paid
  rw [table] at mem
  have eq : 2^(114-t)*x=a+2^66*(2*(2*j)) := ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rw [eq]
  rcases mem with rfl|rfl|rfl|rfl
  · exact ⟨2,by decide,by unfold partner;ring⟩
  · exact ⟨1,by decide,by unfold partner;ring⟩
  · exact ⟨0,by decide,by unfold partner;ring⟩
  exact ⟨3,by decide,by unfold partner;ring⟩

private theorem inherited {p : ℕ} (unit : p%3≠0) (i : ℕ) :
    ((collatzStep^[i]) p)%3≠0 := by
  induction i with
  | zero => exact unit
  | succ i ih =>
    simp only [Function.iterate_succ_apply',collatzStep,Nat.even_iff]
    split <;> omega

theorem two_entries {j x t : ℕ} (gap : j%3=0) (unit : x%3≠0) (odd : x%2=1)
    (go : (collatzStep^[t]) x=target j) (ct : oddMoves x t=48) (le : t≤114) :
    (t=113 ∧ x=2*partner j+1) ∨ (t=114 ∧ x=4*partner j+1) := by
  obtain ⟨c,cap,eq⟩ := padded_entries go ct le
  have mult : partner j%3=0 := by unfold partner;norm_num;omega
  have safe : ¬3∣2^(114-t)*x := fun h => unit (Nat.dvd_iff_mod_eq_zero.mp
    (((by decide : Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left h))
  have bottom : 113≤t := by
    by_contra! short
    have div := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 2≤114-t)) x
    norm_num at div
    omega
  rcases show t=113 ∨ t=114 by omega with rfl|rfl <;> norm_num at eq safe ⊢ <;> omega

private theorem duration {j p t k : ℕ} (small : p<source j)
    (go : (collatzStep^[t]) p=target j) (ct : oddMoves p t=k) (lo : 48≤k) (hi : k≤52) :
    t≤114+2*(k-48) := by
  apply Alternates.early go ct
  rw [line] at small
  unfold target
  interval_cases k <;> norm_num <;> omega

/-- Cut before the last 48 odd operations. The two remaining entries
end one step apart, and both end in the same nonzero residue modulo 3. -/
theorem separate {j p b : ℕ} (gap : j%3=0) (unit : p%3≠0)
    (small : p<source j) (first : fresh (source j) p 33 b) (cap : oddMoves p b≤52) :
    ∃ i x, (collatzStep^[i]) p=x ∧ oddMoves p b=oddMoves p i+48 ∧ x%2=1 ∧
      ((x=2*partner j+1 ∧ b=i+114 ∧ i≤2*oddMoves p i+1) ∨
       (x=4*partner j+1 ∧ b=i+115 ∧ i≤2*oddMoves p i)) := by
  have run : 2^17∣source j+1 := ⟨quotient j,by rw [given,pow_zero,mul_one]⟩
  have lo : 48≤oddMoves p b := (one_trit_prices _).1.mp
    ⟨by decide,_,p,b,small,by simp,by rw [pow_zero,mul_one];exact run,first,le_rfl⟩
  obtain ⟨_,t,last,go,bill⟩ := enter (h:=16) le_rfl small run first
  rw [show 2*(16+1)=34 by decide] at go
  rw [target_eq] at go
  have dur := duration small go bill lo cap
  obtain ⟨i,u,parts,odd,paid⟩ := odd_suffix (by decide : 0<48) (by omega : 48≤oddMoves p t)
  rw [parts,Nat.add_comm,Function.iterate_add_apply] at go
  rw [parts,oddMoves_add,paid] at bill
  have spaced := Alternates.spacing_end odd (rfl : oddMoves p i=oddMoves p i)
  have split := two_entries gap (inherited unit i) odd go paid (by omega)
  refine ⟨i,_,rfl,bill.symm,odd,?_⟩
  rcases split with ⟨time,fork⟩|⟨time,fork⟩
  · exact .inl ⟨fork,by omega,by omega⟩
  exact .inr ⟨fork,by omega,by omega⟩

end CollatzMarks.Mirror.Seventeen
