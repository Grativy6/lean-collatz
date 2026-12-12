import CollatzMarks.AfterTurn.Finite

/-! An entire ordinary time rectangle is excluded, up to and including
the end of a second rise. The other clock may have a different cap. -/
namespace CollatzMarks.AfterTurn
open PairMap ExitBudget
open private count_le from CollatzMarks.Window

variable {a b A B i j t v d x y w : ℕ}

/-- An ordinary path ending away from 1 modulo 3 cannot finish on
the odd half of a shortcut. No extra halving is needed. -/
theorem finish (res : y%3≠1) (go : (collatzStep^[j]) x=y) :
    ∃ s, s+(shortcutProfile s x).1=j ∧ (shortcut^[s]) x=y := by
  induction j using Nat.strong_induction_on generalizing x with
  | h j ih =>
    cases j with
    | zero => exact ⟨0,rfl,go⟩
    | succ j =>
      by_cases even : x%2=0
      · have eq : collatzStep x=shortcut x := by simp [collatzStep,Nat.even_iff,shortcut,even]
        rw [Function.iterate_succ_apply,eq] at go
        obtain ⟨s,le,ok⟩ := ih j (by omega) go
        exact ⟨s+1,by simp only [shortcutProfile,oddUpdate,if_pos even];omega,
          by rw [Function.iterate_succ_apply,ok]⟩
      cases j with
      | zero =>
        change collatzStep x=y at go
        rw [collatzStep,if_neg (by rwa [Nat.even_iff])] at go
        omega
      | succ j =>
        have eq : (collatzStep^[2]) x=shortcut x := by
          simpa only [oddUpdate,if_neg even] using ordinary_shortcut x
        rw [show j+1+1=j+2 by omega,Function.iterate_add_apply,eq] at go
        obtain ⟨s,le,ok⟩ := ih j (by omega) go
        exact ⟨s+1,by simp only [shortcutProfile,oddUpdate,if_neg even];omega,
          by rw [Function.iterate_succ_apply,ok]⟩

theorem end_rise (rise : 2^d∣w+1) :
    (shortcut^[d]) w=endValue w d := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    obtain ⟨u,eq⟩ := rise
    rw [pow_succ',Nat.mul_assoc] at eq
    have odd : w%2≠0 := by omega
    have next : 2^d∣shortcut w+1 :=
      ⟨3*u,by rw [shortcut,if_neg odd,Nat.mul_left_comm];omega⟩
    have short : (collatzStep^[2]) w=shortcut w := by
      simpa only [oddUpdate,if_neg odd] using ordinary_shortcut w
    rw [Function.iterate_succ_apply,ih next,endValue,endValue,Nat.mul_succ,
      Function.iterate_add_apply,short]

/-- When both clocks are extended to the end of the rise, only the
excess number of odd updates beyond d needs ternary digits. -/
theorem Fence.rectangle (f : Fence a b A B)
    (start : (collatzStep^[t]) (A*v+a)=B*v+b)
    (pos : 0<d) (rise : 2^d∣B*v+b+1) (left : i≤t+2*d)
    (trits : 3^((j+t)/2)∣B*v)
    (meet : (collatzStep^[i]) (A*v+a)=(collatzStep^[j]) x) : A*v+a≤x := by
  let w := B*v+b
  let c := t+2*d-i
  have eq : (collatzStep^[j+c]) x=endValue w d := by
    rw [Nat.add_comm j c,Function.iterate_add_apply,←meet,←Function.iterate_add_apply,
        show c+i=2*d+t by unfold c;omega,Function.iterate_add_apply,start]
    rfl
  have res : endValue w d%3≠1 := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have h : endValue w (r+1)%3=2 := (Mirror.branch rise).2.2.2
    exact h.trans_ne (by decide)
  obtain ⟨s,le,hit⟩ := finish res eq
  have bound := count_le s x
  have need : (shortcutProfile s x).1-d≤(j+t)/2 := by unfold c at le;omega
  have div := (pow_dvd_pow 3 need).trans trits
  exact f.no_short rise div ((end_rise rise).trans hit.symm)

def Clear (n H J : ℕ) := ∀ p<n, ∀ i≤H, ∀ j≤J, (collatzStep^[i]) n≠(collatzStep^[j]) p

theorem Fence.clear (f : Fence a b A B) {J : ℕ}
    (start : (collatzStep^[t]) (A*v+a)=B*v+b)
    (pos : 0<d) (rise : 2^d∣B*v+b+1) (trits : 3^((J+t)/2)∣B*v) :
    Clear (A*v+a) (t+2*d) J := by
  intro p small i li j lj hit
  exact small.not_ge (f.rectangle start pos rise li
    ((pow_dvd_pow 3 (by omega : (j+t)/2≤(J+t)/2)).trans trits) hit)

theorem Clear.box {n H J : ℕ} (ok : Clear n H J) (le : J≤H) (small : x<n) :
    ¬Box n x J := by
  rintro ⟨i,li,j,lj,meet⟩
  exact ok x small i (li.trans le) j lj meet

end CollatzMarks.AfterTurn
