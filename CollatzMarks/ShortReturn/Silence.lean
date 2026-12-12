import CollatzMarks.ShortReturn.Select

/-! Certify the first occurrence of the short test on each progression.
The finite check propagates affine inputs, not a list of examples. -/
namespace CollatzMarks.ShortReturn
open ClockCheck

private def safe (x y : Line) :=
  162∣y.a ∧ (y.b%2=1 →
    x.a≤y.a ∧ x.b≤y.b ∧
    ((y.b%9=2 ∨ y.b%9=8) → 3*x.a≤2*y.a ∧ 3*x.b+1≤2*y.b) ∧
    (y.b%27=20 → 9*x.a≤8*y.a ∧ 9*x.b+7≤8*y.b) ∧
    (y.b%81=71 → 27*x.a≤16*y.a ∧ 27*x.b+29≤16*y.b))

private instance (x y : Line) : Decidable (safe x y) := by unfold safe;infer_instance

private theorem linear {x y : Line} {p q c : ℕ} (le : p*x.a≤q*y.a ∧ p*x.b+c≤q*y.b) (z : ℕ) :
    p*x.eval z+c≤q*y.eval z := by
  have h := Nat.mul_le_mul_right z le.1
  rw [Nat.mul_assoc,Nat.mul_assoc] at h
  rw [Line.eval,Line.eval,Nat.mul_add,Nat.mul_add q]
  have := le.2
  omega

private theorem safe_at {x y : Line} (h : safe x y) (z : ℕ) :
    ¬signals (x.eval z) (y.eval z) := by
  have m := dvd_mul_of_dvd_left h.1 z
  have eq : y.eval z%162=y.b%162 := by unfold Line.eval;omega
  rintro ⟨odd,alt⟩
  obtain ⟨sa,sb,r,s,t⟩ := h.2 (by omega)
  rcases alt with low|one|two|three
  · exact low.not_ge (Nat.add_le_add (Nat.mul_le_mul_right z sa) sb)
  · exact one.2.not_ge (linear (c:=1) (p:=3) (q:=2) (r (by have := one.1;omega)) z)
  · exact two.2.not_ge (linear (c:=7) (p:=9) (q:=8) (s (by have := two.1;omega)) z)
  · exact three.2.not_ge (linear (c:=29) (p:=27) (q:=16) (t (by have := three.1;omega)) z)

private def test (x : Line) : ℕ → Line → Bool
  | 0,_ => true
  | j+1,y => decide (safe x y) && test x j (Line.step false y)

private theorem test_ok {x y : Line} {j : ℕ} (h : test x j y=true) (z : ℕ) :
    ∀ i<j, ¬signals (x.eval z) ((collatzStep^[i]) (y.eval z)) := by
  induction j generalizing y with
  | zero => intro i hi;omega
  | succ j ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
    rintro (_|i) hi
    · exact safe_at h.1 z
    have ok : Line.ready false y := (by decide : 2∣162).trans h.1.1
    have e : collatzStep (y.eval z)=(Line.step false y).eval z := (Line.times ok z).1
    rw [Function.iterate_succ_apply,e]
    exact ih h.2 i (by omega)

private def row (f : Family) : Line := ⟨nextBase f-base f,base f⟩

set_option maxRecDepth 6000 in
theorem silence (f : Family) (t : ℕ) :
    ∀ i≤time f, ¬signals (input f t) ((collatzStep^[i]) (input f t)) := by
  have h : test (row f) (time f+1) (row f)=true := by cases f <;> decide +kernel
  have e : input f t=(row f).eval t := Nat.add_comm _ _
  rw [e]
  exact fun _ hi => test_ok h t _ (Nat.lt_succ_of_le hi)

open private initial from CollatzMarks.Cluster.Early

private theorem far {n w : ℕ} (hi : 27*n+29≤16*w) : ¬signals n w := by
  unfold signals optionTwo optionThree
  omega

private theorem later {f : Family} {d z i : ℕ} (h : 2^(d+1)∣sample f z+1)
    (pos : 0 < i) (hi : i≤2*(d+1)) :
    ¬signals (start f z) ((collatzStep^[i]) (sample f z)) := by
  have odd := (bounds f z).2.2
  let y := sample f z
  let u := (3*y+1)/2
  have a : collatzStep y=3*y+1 := by
    rw [collatzStep,if_neg (by rw [Nat.even_iff];unfold y;omega)]
  have b : (collatzStep^[2]) y=u := by
    change collatzStep (collatzStep y)=_
    rw [a,collatzStep,if_pos (by rw [Nat.even_iff];unfold y;omega)]
  have high : 27*start f z+29≤16*u := by
    unfold u y
    cases f <;> norm_num [sample,param,start,power,residue] <;> omega
  change ¬signals _ ((collatzStep^[i]) y)
  by_cases one : i=1
  · rw [one,Function.iterate_one,a]
    apply far
    unfold u at high;omega
  obtain ⟨w,eq⟩ := h
  rw [pow_succ',Nat.mul_assoc] at eq
  have more : u+1=2^d*(3*w) := by
    rw [Nat.mul_left_comm];unfold u y;omega
  rw [←Nat.sub_add_cancel (by omega : 2 ≤ i),Function.iterate_add_apply,b]
  exact far (high.trans (Nat.mul_le_mul_left _ (initial more _ (by omega))))

theorem isolated {f : Family} {z d t : ℕ} (same : start f z=input f t) (h : 2^d∣sample f z+1)
    (i : ℕ) (hi : i≤time f+1+2*d) :
    signals (start f z) ((collatzStep^[i]) (start f z)) ↔ i=time f+1 := by
  constructor
  · intro yes
    rcases lt_trichotomy i (time f+1) with lt|eq|gt
    · rw [same] at yes
      exact False.elim (silence f t i (by omega) yes)
    · exact eq
    rw [←Nat.sub_add_cancel gt.le,Function.iterate_add_apply,(meeting f z).2.2.2.2.2.1] at yes
    cases d with
    | zero => omega
    | succ d => exact False.elim (later (i:=i-(time f+1)) h (by omega) (by omega) yes)
  · rintro rfl
    rw [(meeting f z).2.2.2.2.2.1]
    obtain ⟨lt,_,odd⟩ := bounds f z
    refine ⟨odd,.inr (.inr (.inr ?_))⟩
    unfold optionThree sample
    unfold mate at lt
    omega

end CollatzMarks.ShortReturn
