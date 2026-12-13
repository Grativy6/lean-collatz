import CollatzMarks.Second.Prepend

/-! Every pair of run lengths admits an affordable form. The
allowance below is an upper bound on the family price. It need
not buy a visit for a specified original. -/
namespace CollatzMarks.Second
open Mirror
open private reverse from CollatzMarks.Second.Prepend

private theorem prepend {s b a : ℕ} (start : Seed s (s+b) a) (big : 4≤a)
    (unit : a%3≠0) (room : a<2^(b+1)) (last : Bool) :
    ∃ c x, c≤b+(if last then 5 else 3) ∧
      Seed (s+1) (s+1+c) x ∧ x<2^(c+1) ∧
      (if last then x%3=0 else 4≤x ∧ x%3≠0) := by
  obtain ⟨m,x,lo,hi,bound,odd,next,eq⟩ := reverse big unit last
  let c := b+(m-1)
  have upper : c≤b+(if last then 5 else 3) := by unfold c;cases last <;> simp at hi ⊢ <;> omega
  have count_clock : s+1+(s+1+c)=m+(s+(s+b))+1 := by unfold c;omega
  have step : minusStep x=2^m*a := by rw [minusStep,if_neg (by omega)];omega
  have enough : x<2^(c+1) := by
    have e : 2^m*(2^(b+1))=2*2^(c+1) := by
      rw [←pow_add,←pow_succ',show m+(b+1)=c+1+1 by unfold c;omega]
    have h := Nat.mul_lt_mul_of_pos_left room (Nat.two_pow_pos m)
    rw [e] at h
    omega
  refine ⟨c,x,upper,⟨bound,odd,?_,?_⟩,enough,next⟩
  · rw [count_clock,Function.iterate_succ_apply,step,Nat.add_comm m,
      Function.iterate_add_apply,(double a m).1]
    exact start.2.2.1
  rw [count_clock,count,step,(double a m).2,oddUpdate,if_neg (by omega),start.2.2.2,Nat.add_comm]

private theorem units {s : ℕ} (high : 2≤s) :
    ∃ b a, b+2≤3*s ∧ Seed s (s+b) a ∧ a<2^(b+1) ∧ 4≤a ∧ a%3≠0 := by
  induction s,high using Nat.le_induction with
  | base => exact ⟨4,29,by decide,by decide +kernel,by decide,by decide,by decide⟩
  | succ k _ ih =>
    obtain ⟨b,a,cap,seed,small,big,unit⟩ := ih
    obtain ⟨c,x,hi,ok,lo,more⟩ := prepend seed big unit small false
    simp only [Bool.false_eq_true,if_false] at hi more
    exact ⟨c,x,by omega,ok,lo,more⟩

theorem negative {s : ℕ} (high : 2≤s) :
    ∃ b a, b≤3*s ∧ Seed s (s+b) a ∧ a<2^(b+1) ∧ a%3=0 := by
  by_cases e : s=2
  · subst s;exact ⟨3,15,by decide,by decide +kernel,by decide,by decide⟩
  obtain ⟨k,rfl⟩ : ∃ k, s=k+1 := ⟨s-1,by omega⟩
  obtain ⟨b,a,cap,seed,small,big,unit⟩ := units (by omega : 2≤k)
  obtain ⟨c,x,hi,ok,lo,more⟩ := prepend seed big unit small true
  simp only [if_true] at hi more
  exact ⟨c,x,by omega,ok,lo,more⟩

private theorem growth {n : ℕ} (live : 2≤n) :
    2^(6*n)*2^(3*n+1)<3^(6*n) := by
  induction n,live using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [Nat.mul_succ,Nat.mul_succ,show 3*k+3+1=3*k+1+3 by omega,
      pow_add 2 (6*k),pow_add 2 (3*k+1),pow_add 3 (6*k)]
    ring_nf at ih ⊢
    omega

theorem supply (r : ℕ) {s : ℕ} (live : 2≤s) : Affordable r s (6*(r+s)) := by
  obtain ⟨b,a,small,seed,room,div⟩ := negative live
  let B := 2^(b+1)-a
  have size : B+a=2^(b+1) := Nat.sub_add_cancel room.le
  have even : 2∣2^(b+1) := dvd_pow_self 2 (by omega)
  have odd : B%2=1 := by have := seed.2.1;omega
  have unit : B%3≠0 := by
    have prime := ((by decide : Nat.Coprime 3 2).pow_right (b+1))
    have low : ¬3∣2^(b+1) := fun h => (by decide : (3:ℕ)≠1)
      (Nat.eq_one_of_dvd_coprimes prime (dvd_refl _) h)
    omega
  obtain ⟨c,w,cap,pos,par,_,profile⟩ := ascend (by omega : 0<B) odd unit r
  refine ⟨b,c,a,B,w,⟨seed,by omega,size,pos,par,profile⟩,?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 0<2) (by omega : b+c+1≤3*(r+s)+1))) (growth (by omega : 2≤r+s))

end CollatzMarks.Second
