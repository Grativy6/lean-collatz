import CollatzMarks.Mixed.Separation

/-! A synchronized meeting with the integer quarter, after an
arbitrary initial run. The four controls are on the normalized
reading v, so the number of initial odd steps is free. -/
namespace CollatzMarks.Quarter
open ExitBudget

def passes (v : ℕ) : Bool :=
  decide (v%512=79 ∨ v%512=147 ∨ v%512=211 ∨ v%512=403)

def origin (d u : ℕ) := 2^(d+2)*u-1
def mate (d u : ℕ) := 2^d*u-1

private theorem sample {r : ℕ} (h : r=79 ∨ r=147 ∨ r=211 ∨ r=403) :
    ∃ a b : ℕ, (a=2 ∨ a=3) ∧
      shortcutProfile 9 (9*r-1)=(a,b) ∧ shortcutProfile 9 (r-1)=(a+2,b) := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨3,38,by decide +kernel⟩
  · exact ⟨3,71,by decide +kernel⟩
  · exact ⟨3,101,by decide +kernel⟩
  · exact ⟨2,64,by decide +kernel⟩

/-- Nine further shortcuts from each reading have equal outputs.
The two extra odd steps are on the smaller input. -/
theorem joint {v : ℕ} (ok : passes v=true) :
    ∃ i : ℕ, (i=11 ∨ i=12) ∧
      (collatzStep^[i]) (9*v-1)=(collatzStep^[i+2]) (v-1) := by
  rw [passes,decide_eq_true_eq] at ok
  obtain ⟨a,b,which,x,y⟩ := sample ok
  let q := v/512
  have eq : 2^9*q+v%512=v := Nat.div_add_mod v 512
  have s := ordinary_profile 9 (9*q) (9*(v%512)-1)
  have p := ordinary_profile 9 q (v%512-1)
  rw [x] at s
  rw [y] at p
  have l : 2^9*(9*q)+(9*(v%512)-1)=9*v-1 := by norm_num at eq ⊢;omega
  have r : 2^9*q+(v%512-1)=v-1 := by omega
  rw [l] at s
  rw [r] at p
  refine ⟨9+a,by omega,?_⟩
  change (collatzStep^[9+a]) (9*v-1)=3^a*(9*q)+b at s
  change (collatzStep^[9+(a+2)]) (v-1)=3^(a+2)*q+b at p
  rw [s,Nat.add_assoc,p,pow_add,Nat.mul_assoc,show (3:ℕ)^2=9 by rfl]

theorem shape {d u : ℕ} (positive : 0<u) :
    origin d u+1=2^(d+2)*u ∧ mate d u+1=2^d*u ∧ origin d u/4=mate d u := by
  have pos : 0<2^d*u := by positivity
  simp only [origin,mate,pow_add]
  rw [show 2^d*2^2*u=4*(2^d*u) by ring];omega

theorem readings {d u : ℕ} (positive : 0<u) :
    (collatzStep^[2*(d+2)]) (origin d u)=9*(3^d*u)-1 ∧
    (collatzStep^[2*d]) (mate d u)=3^d*u-1 := by
  obtain ⟨h,g,_⟩ := shape (d:=d) positive
  have first := end_eq h
  have second := end_eq g
  rw [pow_add,show 3^d*3^2*u=9*(3^d*u) by ring] at first
  unfold endValue at *
  omega

theorem quarter {d u : ℕ} (positive : 0<u) (ok : passes (3^d*u)=true) :
    let n := origin d u
    0<n/4 ∧ n/4<n ∧ ∃ t : ℕ, (t=2*d+13 ∨ t=2*d+14) ∧
      (collatzStep^[t+2]) n=(collatzStep^[t]) (n/4) := by
  obtain ⟨_,size,div⟩ := shape (d:=d) positive
  have pos : 0<mate d u := by
    cases d with
    | zero =>
      rw [passes,decide_eq_true_eq] at ok
      simp only [pow_zero,one_mul] at ok size;omega
    | succ d =>
      rw [pow_succ',Nat.mul_assoc] at size
      have : 0<2^d*u := by positivity
      omega
  obtain ⟨i,h,meet⟩ := joint ok
  obtain ⟨x,y⟩ := readings (d:=d) positive
  dsimp only
  rw [div]
  refine ⟨pos,by omega,i+2+2*d,by omega,?_⟩
  conv_lhs => rw [show i+2+2*d+2=i+2*(d+2) by omega,Function.iterate_add_apply,x]
  conv_rhs => rw [Function.iterate_add_apply,y]
  exact meet

theorem lower {d u : ℕ} (positive : 0<u) (ok : passes (3^d*u)=true) :
    Mixed.Lower (origin d u) := by
  obtain ⟨pos,small,t,_,hit⟩ := quarter positive ok
  exact ⟨_,pos,small,t+2,t,hit⟩

end CollatzMarks.Quarter
