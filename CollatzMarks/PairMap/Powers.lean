import CollatzMarks.PairMap.Cut

/-! Remove a mismatch between powers of three. Each chosen bit
either reduces the exponent difference or halves a positive distance. -/
namespace CollatzMarks.PairMap

private theorem odd_stride {m : ℕ} (odd : m%2=1) (e : ℕ) :
    (3^e*m)%2=1 :=
  Nat.odd_iff.mp ((show Odd ((3:ℕ)^e) from (by decide : Odd (3:ℕ)).pow).mul
    (Nat.odd_iff.mpr odd))

private def gap (x y : ℕ) := (x-y)+(y-x)

/-- When the steeper line is prime to three, its intercept cannot
equal the scaled intercept of the other line. -/
private theorem steep (d : ℕ) {m : ℕ} (odd : m%2=1) (x y : ℕ) (unit : x%3≠0) :
    Strip (3^d*m) m x y := by
  induction d generalizing m x y with
  | zero => simpa using parallel odd x y
  | succ d ih =>
    have aux (k : ℕ) (x y : ℕ) (prime : x%3≠0) (size : gap x (3^(d+1)*y)=k) :
        Strip (3^(d+1)*m) m x y := by
      induction k using Nat.strong_induction_on generalizing x y with
      | h k rec =>
        let c := 3^(d+1)
        obtain ⟨b,_,even⟩ := select (c*m) x (odd_stride odd _)
        obtain ⟨gx,hit⟩ := half even
        have div : 3∣c := dvd_pow_self _ (by omega)
        have scaled : 3∣c*m*b := div.trans (by rw [Nat.mul_assoc];exact dvd_mul_right ..)
        have live : shortcut (c*m*b+x)%3≠0 := by omega
        apply pull b
        change Strip (shortcutGain (c*m*b+x)*(c*m)) _ _ _
        rw [gx,one_mul]
        by_cases flip : (m*b+y)%2=0
        · obtain ⟨gy,other⟩ := half flip
          have balance : 2*(c*shortcut (m*b+y))=c*m*b+c*y := by
            rw [Nat.mul_left_comm,other];ring
          have diff : x≠c*y := by have := div.trans (dvd_mul_right c y);omega
          have less : gap (shortcut (c*m*b+x)) (c*shortcut (m*b+y))<k := by
            change gap x (c*y)=k at size
            unfold gap at *
            omega
          rw [gy,one_mul]
          exact rec _ less _ _ live rfl
        have gy := (triple flip).1
        rw [gy]
        rw [show c*m=3^d*(3*m) by unfold c;rw [pow_succ,Nat.mul_assoc]] at live ⊢
        exact ih (by omega) _ _ live
    exact aux _ x y unit rfl

/-- A single forced odd step on the steeper side makes its new
intercept a unit, so the preceding argument also handles multiples of three. -/
theorem powers {m : ℕ} (odd : m%2=1) (d x y : ℕ) : Strip (3^d*m) m x y := by
  obtain ⟨b,_,even⟩ := select (3^d*m) (x+1) (odd_stride odd _)
  have op : (3^d*m*b+x)%2≠0 := by omega
  obtain ⟨gx,hit⟩ := triple op
  have live : shortcut (3^d*m*b+x)%3≠0 := by omega
  apply pull b
  rw [gx]
  by_cases right : (m*b+y)%2=0
  · rw [(half right).1,one_mul,←Nat.mul_assoc,←pow_succ']
    exact steep _ odd _ _ live
  rw [(triple right).1,Nat.mul_left_comm 3 (3^d)]
  exact steep _ (by omega) _ _ live

theorem odd_scales {m : ℕ} (odd : m%2=1) (i j x y : ℕ) :
    Strip (3^i*m) (3^j*m) x y := by
  rcases le_total j i with le|le
  · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_comm j,pow_add,Nat.mul_assoc]
    exact powers (odd_stride odd j) e x y
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm i,pow_add,Nat.mul_assoc]
  exact (powers (odd_stride odd i) e y x).symm

/-- The powers of two are removed by the exact shortcut profiles. -/
theorem smooth {m : ℕ} (odd : m%2=1) (i j a b x y : ℕ) :
    Strip (2^i*3^a*m) (2^j*3^b*m) x y := by
  obtain ⟨u,h,s,t,common⟩ := odd_scales odd
    ((shortcutProfile i x).1+a) ((shortcutProfile j y).1+b)
    (shortcutProfile i x).2 (shortcutProfile j y).2
  refine ⟨u,h,s+(i+(shortcutProfile i x).1),t+(j+(shortcutProfile j y).1),?_⟩
  intro q
  let z := u+2^h*q
  have step (d e w : ℕ) : (collatzStep^[d+(shortcutProfile d w).1]) (2^d*3^e*m*z+w) =
      3^((shortcutProfile d w).1+e)*m*z+(shortcutProfile d w).2 := by
    rw [Nat.mul_assoc (2^d),Nat.mul_assoc (2^d),ordinary_profile,pow_add]
    ring
  rw [Function.iterate_add_apply,Function.iterate_add_apply collatzStep t,step,step,common]

end CollatzMarks.PairMap
