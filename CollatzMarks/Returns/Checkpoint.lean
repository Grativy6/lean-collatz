import CollatzMarks.Returns.SixReturns

/-! A shared smaller checkpoint for the two different original starts.
The two clocks here start at the two origins, not at opposite members
of a single exit pair. -/
namespace CollatzMarks.SixReturns

def small (z : ℕ) := 128 * 3^27 * z + 14844931337
def joint (z : ℕ) := 3 * small z + 1
def oneStart (z : ℕ) := Exit.start (first z)
def twoStart (z : ℕ) := Exit.start (second z)

/-- Certify an affine trace. Avoid c*z+d at every index through t.
Return the exact affine coefficients u,v at t. -/
private def trace (c d u v : ℕ) : ℕ → ℕ → ℕ → Bool
  | t,a,b =>
    ((a ≤ c && b < d) || (c ≤ a && d < b)) &&
    match t with
    | 0 => a == u && b == v
    | t+1 => a % 2 == 0 &&
      if b % 2 = 0 then trace c d u v t (a/2) (b/2)
      else trace c d u v t (3*a) (3*b+1)

private theorem sound {c d u v t a b : ℕ} (check : trace c d u v t a b = true) (z : ℕ) :
    (collatzStep^[t]) (a*z+b)=u*z+v ∧
    ∀ i ≤ t, (collatzStep^[i]) (a*z+b) ≠ c*z+d := by
  induction t generalizing a b with
  | zero =>
    simp only [trace,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at check
    obtain ⟨cmp,rfl,rfl⟩ := check
    refine ⟨rfl,fun i hi => ?_⟩
    rw [show i=0 by omega,Function.iterate_zero_apply]
    rcases cmp with h|h
    · have := Nat.mul_le_mul_right z h.1
      omega
    · have := Nat.mul_le_mul_right z h.1
      omega
  | succ t ih =>
    simp only [trace,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at check
    obtain ⟨cmp,even,next⟩ := check
    have e : a*z=2*(a/2*z) := by
      rw [←Nat.mul_assoc,show 2*(a/2)=a by omega]
    have step : ∃ x y, trace c d u v t x y=true ∧ collatzStep (a*z+b)=x*z+y := by
      split at next
      · exact ⟨_,_,next,by rw [collatzStep,if_pos (Nat.even_iff.mpr (by omega))];omega⟩
      · exact ⟨_,_,next,by rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)];ring⟩
    obtain ⟨x,y,row,eq⟩ := step
    obtain ⟨last,avoid⟩ := ih row
    refine ⟨by rwa [Function.iterate_succ_apply,eq],fun i hi => ?_⟩
    cases i with
    | zero =>
      rw [Function.iterate_zero_apply]
      rcases cmp with h|h
      · have := Nat.mul_le_mul_right z h.1
        omega
      · have := Nat.mul_le_mul_right z h.1
        omega
    | succ i =>
      rw [Function.iterate_succ_apply,eq]
      exact avoid i (by omega)

private theorem end_points (z : ℕ) :
    ((collatzStep^[66]) (oneStart z)=2*joint z ∧
      ∀ i ≤ 66, (collatzStep^[i]) (oneStart z) ≠ joint z) ∧
    ((collatzStep^[66]) (twoStart z)=small z ∧
      ∀ i ≤ 66, (collatzStep^[i]) (twoStart z) ≠ joint z) := by
  have a : oneStart z=2^54*3^8*z+1797563122016827 := by
    rw [oneStart,(checked z).1.1,first]
    ring
  have b : twoStart z=2^54*3^8*z+1797563121910331 := by
    rw [twoStart,(checked z).2.1,second]
    ring
  have j : joint z=128*3^28*z+44534794012 := by unfold joint small;ring
  rw [a,b,j,show 2*(128*3^28*z+44534794012)=256*3^28*z+89069588024 by ring]
  exact ⟨sound (by decide +kernel) z,sound (by decide +kernel) z⟩

private theorem advance {x y i j d : ℕ} (h : (collatzStep^[i]) x = (collatzStep^[j]) y) :
    (collatzStep^[d+i]) x = (collatzStep^[d+j]) y := by
  rw [Function.iterate_add_apply,Function.iterate_add_apply,h]

theorem checkpoint (z : ℕ) :
    small z%12=5 ∧ small z < twoStart z ∧ twoStart z < oneStart z ∧
    (collatzStep^[66]) (twoStart z)=small z ∧
    (collatzStep^[67]) (oneStart z)=collatzStep (small z) ∧
    collatzStep (small z)=joint z := by
  obtain ⟨⟨x,_⟩,y,_⟩ := end_points z
  have odd : small z%12=5 := by unfold small;norm_num;omega
  have next : collatzStep (small z)=joint z := by
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega),joint]
  refine ⟨odd,?_,?_,y,?_,next⟩
  · rw [twoStart,(checked z).2.1]
    norm_num [second,small]
    omega
  · rw [twoStart,oneStart,(checked z).2.1,(checked z).1.1]
    have := (input_bits z).2.2.2.2
    omega
  · rw [Function.iterate_succ_apply',x,next,collatzStep,
      if_pos (Nat.even_iff.mpr (by omega))]
    omega

/-- A common earlier point off the diagonal would put the final
endpoint strictly earlier on one of the paths. On the diagonal it
would force equality at the preceding step, where the parents differ. -/
theorem square (z i j : ℕ) (hi : i ≤ 67) (hj : j ≤ 67) :
    (collatzStep^[i]) (oneStart z)=(collatzStep^[j]) (twoStart z) ↔ i=67 ∧ j=67 := by
  obtain ⟨⟨a,ax⟩,b,bx⟩ := end_points z
  obtain ⟨_,_,_,_,step,next⟩ := checkpoint z
  have left := step.trans next
  have right : (collatzStep^[67]) (twoStart z)=joint z := by
    rw [Function.iterate_succ_apply',b,next]
  constructor
  · intro hit
    rcases lt_trichotomy i j with lt|rfl|gt
    · have e := advance (d:=67-j) hit
      rw [Nat.sub_add_cancel hj,right] at e
      exact False.elim (ax _ (by omega) e)
    · by_cases eq : i=67
      · exact ⟨eq,eq⟩
      have e := advance (d:=66-i) hit
      rw [Nat.sub_add_cancel (by omega : i≤66),a,b,joint] at e
      omega
    · have e := advance (d:=67-i) hit
      rw [Nat.sub_add_cancel hi,left] at e
      exact False.elim (bx _ (by omega) e.symm)
  · rintro ⟨rfl,rfl⟩
    exact left.trans right.symm

theorem smaller (z : ℕ) :
    Thin.Resolved (oneStart z) ∧ Thin.Resolved (twoStart z) ∧
    RunPair.Settled (oneStart z) ∧ RunPair.Settled (twoStart z) := by
  obtain ⟨mod,lt,ord,b,a,_⟩ := checkpoint z
  have one : Meet (oneStart z) (small z) := by
    refine ⟨67,1,?_⟩
    rw [Function.iterate_one]
    exact a
  have two : Meet (twoStart z) (small z) := by
    refine ⟨66,0,?_⟩
    rw [Function.iterate_zero_apply]
    exact b
  have unit : small z%3≠0 := by omega
  exact ⟨.inr ⟨_,lt.trans ord,mod,one⟩,.inr ⟨_,lt,mod,two⟩,
    .inr ⟨_,lt.trans ord,unit,one⟩,.inr ⟨_,lt,unit,two⟩⟩


end CollatzMarks.SixReturns
