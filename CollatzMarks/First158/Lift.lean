import CollatzMarks.First158.Guard

/-! Retain the actual starting offset of the opposing path,
as well as its price. The second component of mirror is the
endpoint after the given number of shortcut inputs. -/
namespace CollatzMarks.First158
open ClockGap Thin
open private count_le from CollatzMarks.Window
open private odds_next from CollatzMarks.Thin
variable {p c k t : ℕ}

def opposite (a : ℕ) := if a%2=0 then a/2 else (3*a-1)/2

def mirror : ℕ → ℕ → ℕ × ℕ
  | 0,a => (0,a)
  | n+1,a =>
    let r := mirror n a
    (r.1 + oddUpdate r.2, opposite r.2)

def Origin (k c a : ℕ) :=
  (k=0 ∧ a=c) ∨ (0<k ∧ 5≤a ∧ a%2=1 ∧ a%3≠0)

def Link (p t k c a e : ℕ) :=
  ∃ i, odds i p+k=odds t p ∧ i+(k+e)=t ∧
    3^k*((shortcut^[i]) p+a)=2^(k+e)*((shortcut^[t]) p+c)

private theorem empty (p t c : ℕ) : Link p t 0 c c 0 :=
  ⟨t,rfl,rfl,by simp⟩

theorem lift (unit : p%3≠0) (live : 2≤c)
    (dv : 3^(k+1)∣(shortcut^[t]) p+c) (le : k≤odds t p) :
    ∃ a e, 2≤a ∧ e≤t-odds t p ∧ mirror (k+e) a=(k,c) ∧
      2^k*price a≤4^e*price c ∧ Origin k c a ∧ Link p t k c a e := by
  induction t generalizing c k with
  | zero =>
    have h : k=0 := Nat.eq_zero_of_le_zero le
    subst k
    exact ⟨c,0,live,by omega,rfl,by simp,.inl ⟨rfl,rfl⟩,empty ..⟩
  | succ t ih =>
    by_cases zero : k=0
    · subst k;exact ⟨c,0,live,by omega,rfl,by simp,.inl ⟨rfl,rfl⟩,empty ..⟩
    let x := (shortcut^[t]) p
    have cap : odds t p≤t := count_le ..
    have ok : x%3≠0 := SievePath.prime unit t
    rw [Function.iterate_succ_apply'] at dv
    change 3^(k+1)∣shortcut x+c at dv
    rw [odds_next] at le ⊢
    change k≤odds t p+oddUpdate x at le
    by_cases even : x%2=0
    · have twice : 2*shortcut x=x := by rw [shortcut,if_pos even];omega
      have lower : 3^(k+1)∣x+2*c := by rw [←twice,←Nat.mul_add];exact dvd_mul_of_dvd_right dv _
      have e : oddUpdate x=0 := by rw [oddUpdate,if_pos even]
      rw [e,Nat.add_zero] at le
      obtain ⟨a,b,pos,hi,eq,fee,tag,i,steps,span,link⟩ := ih (by omega : 2≤2*c) lower le
      refine ⟨a,b+1,pos,?_,?_,?_,?_,?_⟩
      · rw [e];omega
      · rw [←Nat.add_assoc,mirror,eq];simp [oddUpdate,opposite]
      · rw [pow_succ,Nat.mul_assoc]
        exact fee.trans (Nat.mul_le_mul_left _ (halve c))
      · exact .inr (tag.resolve_left (fun h => zero h.1))
      refine ⟨i,by rw [odds_next,e];omega,by omega,?_⟩
      have h : (shortcut^[t]) p+2*c=2*((shortcut^[t+1]) p+c) := by
        rw [Function.iterate_succ_apply',Nat.mul_add,twice]
      rw [link,h,←Nat.add_assoc,pow_succ,Nat.mul_assoc]
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zero
    have e : oddUpdate x=1 := by rw [oddUpdate,if_neg even]
    have step : 2*shortcut x=3*x+1 := by rw [shortcut,if_neg even];omega
    let y := (2*c+1)/3
    have tri : 3∣shortcut x+c := (pow_dvd_pow 3 (show 1≤v+1+1 by omega)).trans dv
    have hy : 3*y=2*c+1 := by unfold y;omega
    have lower : 3^(v+1)∣x+y := by
      have r : 3^(v+1+1)∣2*(shortcut x+c) := dvd_mul_of_dvd_right dv _
      rw [Nat.mul_add,step,show 3*x+1+2*c=3*(x+y) by omega,pow_succ'] at r
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) r
    have tri' : 3∣x+y := (pow_dvd_pow 3 (show 1≤v+1 by omega)).trans lower
    obtain ⟨size,pay⟩ := double_price live (by omega : y%3≠0) hy
    obtain ⟨a,b,pos,hi,eq,fee,tag,i,steps,span,link⟩ := ih (by omega : 2≤y) lower (by rw [e] at le;omega)
    refine ⟨a,b,pos,?_,?_,?_,?_,?_⟩
    · rw [e];omega
    · rw [show v.succ+b=v+b+1 by omega,mirror,eq]
      have odd : y%2≠0 := by omega
      simp only [oddUpdate,opposite,if_neg odd]
      exact Prod.ext rfl (by dsimp;omega)
    · rw [pow_succ',Nat.mul_assoc]
      apply (Nat.mul_le_mul_left 2 fee).trans
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ pay
    · right
      rcases tag with ⟨_,rfl⟩|other <;> omega
    refine ⟨i,by rw [odds_next,e];omega,by omega,?_⟩
    have h : 3*((shortcut^[t]) p+y)=2*((shortcut^[t+1]) p+c) := by
      rw [Function.iterate_succ_apply'];change 3*(x+y)=2*(shortcut x+c);omega
    rw [show v.succ+b=v+b+1 by omega,pow_succ' 3,pow_succ 2,Nat.mul_assoc 3,
      link,Nat.mul_left_comm 3,h,Nat.mul_assoc (2^_)]

end CollatzMarks.First158
