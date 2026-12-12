import CollatzMarks.Excess

/-! A lower bound that rises with each one-cut. A shortcut time on the
rising side can shield an additional odd update on the companion side. -/

namespace CollatzMarks.Window

open private profile_shift profile_end count_le envelope intercept_lt growth short_meeting
  from CollatzMarks.Window

private theorem odd_split (d i p : ℕ) :
    (shortcutProfile (i+d) p).1 =
    (shortcutProfile d p).1 + (shortcutProfile i ((shortcut^[d]) p)).1 := by
  induction d generalizing p with
  | zero => simp [shortcutProfile]
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply]
    simp only [shortcutProfile, ih]
    omega

/-- A start below four can reach this high band only from three, using
two odd updates. In particular, there is no long exceptional tail. -/
private theorem tiny {x d C : ℕ} (hx : x < 4) (hc : 0<C)
    (lo : C*4 ≤ (shortcut^[d]) x) (hi : (shortcut^[d]) x+1 ≤ C*5) :
    x=3 ∧ (shortcutProfile d x).1=2 := by
  have late : d<4 := by
    by_contra! hd
    have small : (shortcut^[4]) x ≤ 2 := by interval_cases x <;> decide
    have keeps (a k : ℕ) (ha : a≤2) : (shortcut^[k]) a ≤ 2 := by
      induction k with
      | zero => exact ha
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        generalize (shortcut^[k]) a=b at *
        interval_cases b <;> decide
    have hh := keeps _ (d-4) small
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hd] at hh
    omega
  have scale : C≤2 := by
    have h : (shortcut^[d]) x≤8 := by interval_cases x <;> interval_cases d <;> decide
    omega
  have tab : ∀ x d : Fin 4, ∀ a : Fin 3, 0<a.val → a.val*4≤(shortcut^[d.val]) x.val →
      (shortcut^[d.val]) x.val+1 ≤ a.val*5 →
      x.val=3 ∧ (shortcutProfile d.val x.val).1=2 := by decide +kernel
  exact tab ⟨_,hx⟩ ⟨_,late⟩ ⟨_,by omega⟩ hc lo hi

/-- If the initial part of the companion has multiplier 3^u, removing
C*(n-4) at its end transports the inequality back to the initial state. -/
private theorem project_band {n p d C v : ℕ} (hn : 81 ∣ n-4) (h4 : 4 ≤ n)
    (hc : 0<C) (hp : p%9=4)
    (he : 3^(shortcutProfile d p).1*v=C*(n-4))
    (lo : C*n ≤ (shortcut^[d]) p) (hi : (shortcut^[d]) p+1 ≤ C*(n+1)) :
    n ≤ p := by
  let u := (shortcutProfile d p).1
  let G := 3^u
  let D := 2^d
  have change : G*v=C*(n-4) := he
  have dv : D*v ≤ p := by
    have sd := profile_shift d (p/D) (p%D)
    rw [show 2^d*(p/D)+p%D=p by dsimp [D]; rw [Nat.add_comm,Nat.mod_add_div]] at sd
    have lt := intercept_lt d (p%D) (Nat.mod_lt p (Nat.two_pow_pos d))
    have enough : 3^(shortcutProfile d p).1*v ≤ (shortcutProfile d p).2 := by
      rw [profile_end, he]
      exact (Nat.mul_le_mul_left C (Nat.sub_le n 4)).trans lo
    rw [sd] at enough
    let g := 3^(shortcutProfile d (p%D)).1
    change g*v ≤ g*(p/D)+(shortcutProfile d (p%D)).2 at enough
    have hv : v≤p/D := by
      by_contra! small
      have jump := Nat.mul_le_mul_left g (show p/D+1 ≤ v by omega)
      rw [Nat.mul_succ] at jump
      change (shortcutProfile d (p%D)).2 < g at lt
      omega
    exact (Nat.mul_le_mul_left D hv).trans (Nat.mul_div_le p D)
  let a := p-D*v
  have pa : 2^d*v+a=p := Nat.add_sub_of_le dv
  have hs := profile_shift d v a
  rw [pa] at hs
  have hu : u=(shortcutProfile d a).1 := by unfold u; rw [hs]
  have ha : (shortcut^[d]) p=G*v+(shortcut^[d]) a := by
    dsimp [G]
    rw [hu,← profile_end,← profile_end,hs]
  have low : C*4 ≤ (shortcut^[d]) a := by
    rw [ha,change,Nat.mul_sub] at lo
    have := Nat.mul_le_mul_left C h4
    omega
  have high : (shortcut^[d]) a+1 ≤ C*5 := by
    rw [ha,change,Nat.mul_sub,Nat.mul_add] at hi
    have := Nat.mul_le_mul_left C h4
    omega
  have start : 4≤a := by
    by_contra! h
    obtain ⟨h3,h2⟩ := tiny h hc low high
    have mod9 : 9 ∣ v := by
      have mult : 81 ∣ 3^u*v := by
        change 81 ∣ G*v
        rw [change]
        exact hn.trans (dvd_mul_left _ _)
      rw [hu,h2] at mult
      omega
    have hdiv : 9 ∣ 2^d*v := mod9.trans (dvd_mul_left _ _)
    omega
  have scale : G ≤ D*C := by
    have het := (envelope d a).1
    rw [← hu] at het
    have sm : G*5 ≤ D*(C*5) :=
      (Nat.mul_le_mul_left G (by omega : 5 ≤ a+1)).trans (het.trans (Nat.mul_le_mul_left D high))
    rw [← Nat.mul_assoc] at sm
    exact Nat.le_of_mul_le_mul_right sm (by decide)
  have le : C*(n-4) ≤ C*(D*v) := calc
    _ = G*v := change.symm
    _ ≤ D*C*v := Nat.mul_le_mul_right _ scale
    _ = _ := by ring
  have := Nat.le_of_mul_le_mul_left le hc
  change D*v+a=p at pa
  omega

/-- The full comparison charges only the net excess of companion odd moves
over forward one-cuts. No bound on the companion's clock is used. -/
theorem ascent_bound {n p i j r : ℕ} (h2 : 2^i ∣ n+1)
    (h4 : 4≤n) (base : 81 ∣ n-4) (h3 : 3^r ∣ n-4) (hp : p%9=4)
    (meet : (shortcut^[i]) n = (shortcut^[j]) p) (lower : p<n) :
    i+r < (shortcutProfile j p).1 := by
  by_cases short : j ≤ i
  · exact False.elim (lower.not_ge (short_meeting h2 short meet))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show i≤j by omega)
  by_contra! cheap
  rw [odd_split] at cheap
  let a := (shortcut^[d]) p
  let u := (shortcutProfile d p).1
  let s := (shortcutProfile i a).1
  let C := 3^(i-s)
  have hC : 0<C := Nat.pow_pos (by decide)
  have sub : s ≤ i := count_le i a
  have limit : u ≤ i-s+r := by change u+s ≤ i+r at cheap; omega
  have dv : 3^u ∣ C*(n-4) := by
    apply (pow_dvd_pow 3 limit).trans
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ h3
  obtain ⟨v,hv⟩ := dv
  have fac : 3^i = 3^s*C := by
    dsimp [C]; rw [← pow_add,Nat.add_sub_of_le sub]
  have left : (shortcut^[i]) n=(shortcut^[i]) a := by
    rw [Function.iterate_add_apply] at meet
    exact meet
  have hg := growth h2
  rw [left] at hg
  obtain ⟨lo,hi⟩ := envelope i a
  change 3^s*(a+1) ≤ _ at lo
  change _ ≤ 3^s*a+3^i at hi
  rw [hg,fac,Nat.mul_assoc] at lo
  rw [hg,fac,Nat.mul_assoc,← Nat.mul_add] at hi
  have hl := Nat.le_of_mul_le_mul_left hi (Nat.pow_pos (by decide : 0<3))
  rw [Nat.mul_succ] at hl
  have band : C*n ≤ a := by omega
  exact lower.not_ge (project_band base h4 hC hp hv.symm band
    (Nat.le_of_mul_le_mul_left lo (Nat.pow_pos (by decide : 0<3))))

end CollatzMarks.Window

namespace CollatzMarks.Reverse

open private growth from CollatzMarks.Window

/-- At an odd endpoint the ordinary path has completed every forced halving.
Room B's two clocks then agree on the exact number of odd updates. -/
private theorem to_short {p y j : ℕ} (hy : y%2=1) (hit : (collatzStep^[j]) p=y) :
    ∃ b, (shortcut^[b]) p=y ∧ (shortcutProfile b p).1=oddMoves p j := by
  induction j using Nat.strong_induction_on generalizing p with
  | h j ih =>
    cases j with
    | zero => exact ⟨0,hit,rfl⟩
    | succ j =>
      by_cases he : p%2=0
      · have step : collatzStep p=shortcut p := by simp [collatzStep,Nat.even_iff,shortcut,he]
        rw [Function.iterate_succ_apply,step] at hit
        obtain ⟨b,hb,price⟩ := ih j (by omega) hit
        refine ⟨b+1,by rwa [Function.iterate_succ_apply],?_⟩
        rw [show j+1=1+j by omega,oddMoves_add,Function.iterate_one,step]
        simp [shortcutProfile,oddMoves,oddUpdate,he,price]
      · have first : collatzStep p=3*p+1 := by simp [collatzStep,Nat.even_iff,he]
        have even : (3*p+1)%2=0 := by omega
        cases j with
        | zero => rw [Function.iterate_one,first] at hit; omega
        | succ j =>
          have hh : (collatzStep^[2]) p=shortcut p := by
            simpa [oddUpdate,he] using ordinary_shortcut p
          rw [show j+1+1=j+2 by omega,Function.iterate_add_apply collatzStep j 2,hh] at hit
          obtain ⟨b,hb,price⟩ := ih j (by omega) hit
          refine ⟨b+1,by rwa [Function.iterate_succ_apply],?_⟩
          rw [show j+1+1=2+j by omega,oddMoves_add,hh]
          simp [shortcutProfile,price,oddMoves,first,oddUpdate,even,he]
          omega

private theorem first_three {p : ℕ} (hf : p%12=5) :
    (collatzStep^[3]) p=4+9*(p/12) ∧ oddMoves p 3=1 ∧
    (collatzStep^[1]) p%2=0 ∧ (collatzStep^[2]) p%2=0 := by
  have step : collatzStep p=3*p+1 := by
    simp [collatzStep,Nat.even_iff,show p%2 ≠ 0 by omega]
  have even : (3*p+1)%2=0 := by omega
  have next : (collatzStep^[2]) p=(3*p+1)/2 := by
    change collatzStep (collatzStep p)=_
    rw [step]
    simp [collatzStep,Nat.even_iff,even]
  have half : ((3*p+1)/2)%2=0 := by omega
  refine ⟨?_,?_,by rw [Function.iterate_one,step,even],by rw [next,half]⟩
  · rw [Function.iterate_succ_apply', next]
    simp only [collatzStep,Nat.even_iff,half,if_true]
    omega
  · rw [oddMoves,oddMoves,oddMoves,oddMoves,next,Function.iterate_one,step]
    simp [oddUpdate,half,even,show p%2 ≠ 0 by omega]

/-- Each one-cut adds one to the lower bound on the odd cost
of a reverse route. No condition on the number of halvings is needed. -/
theorem rise_price {p q s y j d : ℕ} (hd : 3^d ∣ q)
    (run : History 3 (4+81*q) (List.replicate s 1) y)
    (hp : p < 5+108*q) (hf : p%12=5) (hit : (collatzStep^[j]) p=y) :
    s+d+6 ≤ oddMoves p j := by
  have hy := run.end_odd
  have high : p≠y := by
    cases s with
    | zero => rw [List.replicate_zero] at run; cases run; omega
    | succ s =>
      have h := run.ones_balance
      rw [pow_succ,pow_succ, Nat.mul_assoc,Nat.mul_assoc (3^s)] at h
      by_contra same
      have small : 2*(y+1) < 3*((4+81*q)+1) := by omega
      have hh := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos s)
      exact (ne_of_lt (hh.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) s)))) h
  obtain ⟨proj,price,e1,e2⟩ := first_three hf
  have three : 3≤j := by
    by_contra! less
    interval_cases j
    · exact high hit
    · rw [hit] at e1; omega
    · rw [hit] at e2; omega
  obtain ⟨t,rfl⟩ : ∃ t, j=3+t := ⟨j-3,by omega⟩
  rw [Nat.add_comm 3 t,Function.iterate_add_apply,proj] at hit
  obtain ⟨b,hb,cost⟩ := to_short hy hit
  obtain ⟨v,_,hv,_⟩ := run.ones_parameters
  have bin : 2^s ∣ (4+81*q)+1 := ⟨2*v,by rw [hv,pow_succ];ring⟩
  have short : (shortcut^[s]) (4+81*q)=y := by
    have ha := (growth bin).trans run.ones_balance.symm
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) ha)
  have div : 3^(d+4) ∣ (4+81*q)-4 := by
    rw [Nat.add_sub_cancel_left,pow_add,Nat.mul_comm (3^d)]
    exact Nat.mul_dvd_mul_left 81 hd
  have lift := Window.ascent_bound bin (by omega) (by omega) div
    (by omega : (4+9*(p/12))%9=4) (short.trans hb.symm) (by omega)
  rw [oddMoves_add,price,proj]
  omega

/-- No odd start below seven reaches five after at least four ordinary steps. -/
private theorem tiny_five {z j : ℕ} (hz : z%2=1) (large : 4≤j)
    (land : (collatzStep^[j]) z=5) : 7 ≤ z := by
  by_contra! small
  have options : z=1 ∨ z=3 ∨ z=5 := by omega
  rcases options with rfl|rfl|rfl
  · exact loop_avoids (by decide : 4<5) _ land
  · by_cases h7 : 7≤j
    · rw [show j=j-7+7 by omega,Function.iterate_add_apply,
        show (collatzStep^[7]) 3=1 by decide] at land
      exact loop_avoids (by decide : 4<5) _ land
    interval_cases j <;> revert land <;> decide
  · by_cases h5 : 5≤j
    · rw [show j=j-5+5 by omega,Function.iterate_add_apply,
        show (collatzStep^[5]) 5=1 by decide] at land
      exact loop_avoids (by decide : 4<5) _ land
    rw [show j=4 by omega] at land
    exact (by decide : (collatzStep^[4]) 5≠5) land

/-- For an odd target congruent to five modulo 3^r, project the last r
marks to five. The source of that suffix is at least seven fifths of
the target. Neither one nor two marks out of a smaller checkpoint pay that. -/
theorem depth_three_above_five {n p r u j : ℕ} (hr : 2 ≤ r) (hn : n%2=1)
    (he : n=5+3^r*u) (hp : p%12=5) (hl : p<n) (visit : (collatzStep^[j]) p=n) :
    r+3 ≤ oddMoves p j := by
  have base := depth_above_five hn he hp hl visit
  by_contra! small
  obtain ⟨w,h,len,_⟩ := history_of_visit (by omega) hn visit
  let front := w.take (w.length-r)
  let rest := w.drop (w.length-r)
  have len2 : rest.length=r := by dsimp [rest]; rw [List.length_drop];omega
  have len1 : front.length=1 ∨ front.length=2 := by
    dsimp [front]
    rw [List.length_take]
    omega
  obtain ⟨x,h1,h2⟩ := history_append_iff.mp
    (show History 3 p (front++rest) n by simpa [front,rest] using h)
  obtain ⟨z,hz,eq⟩ := lower_endpoint h2 (by decide : 5%2=1)
    (show n=5+3^rest.length*u by rw [len2];exact he)
  have many := List.length_le_sum_of_one_le _ hz.cuts_positive
  have big : 7 ≤ z := tiny_five hz.start_odd (by omega : 4≤rest.length+rest.sum) hz.ordinary
  have ratio : 3^r*7 ≤ 2^rest.sum*5 := by
    rw [← len2]
    exact (Nat.mul_le_mul_left _ big).trans
      ((Nat.le_add_right _ _).trans_eq hz.affine.symm)
  have bound : 7*n ≤ 5*x := by
    rw [he,eq]
    have rate := Nat.mul_le_mul_right u ratio
    rw [show 7*(5+3^r*u)=35+3^r*7*u by ring,
      show 5*(z+2^rest.sum*u)=5*z+2^rest.sum*5*u by ring]
    omega
  have first_two {a b : ℕ} {ds : List ℕ} (h : History 3 p (a::ds) x)
      (cut : 3*p+1=2^a*b) : 4*b≤3*p+1 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (leading_two h hp))).trans_eq cut.symm
  clear_value front
  cases h1 with
  | nil => simp at len1
  | @cons _ b _ a ds ho ha cut tail =>
    have h4 := first_two (.cons ho ha cut tail) cut
    simp only [List.length_cons] at len1
    cases tail with
    | nil => omega
    | @cons _ c _ a' ds' _ hk eq' t =>
      have d : ds'=[] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at len1;omega)
      subst ds'
      cases t
      have h2 : 2*x ≤ 3*b+1 :=
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2)
          (show 1≤a' by omega))).trans_eq eq'.symm
      omega

private theorem rise_at_odd {q R z s : ℕ} (hs : s≤R)
    (run : History 3 (4+81*q) (List.replicate R 1) z) :
    History 3 (4+81*q) (List.replicate s 1) ((collatzStep^[3+2*s]) (5+108*q)) := by
  obtain ⟨y,lead,_⟩ := history_append_iff.mp
    (show History 3 (4+81*q) (List.replicate s 1 ++ List.replicate (R-s) 1) z by
      rwa [← List.replicate_add,Nat.add_sub_of_le hs])
  have hit : (collatzStep^[2*s]) (4+81*q)=y := by
    simpa [List.sum_replicate_nat,Nat.two_mul] using lead.ordinary
  rw [Nat.add_comm 3, Function.iterate_add_apply,Handoff.three_after_seven,hit]
  exact lead

/-- For every ordinary observation through the rise, the price includes
the initial six, the known ternary digits and one per rise reached. -/
theorem price_through_rise {p q R z t j d : ℕ} (hd : 3^d ∣ q)
    (run : History 3 (4+81*q) (List.replicate R 1) z)
    (ht : t≤3+2*R) (hp : p<5+108*q) (hf : p%12=5)
    (hit : (collatzStep^[t]) (5+108*q)=(collatzStep^[j]) p) :
    (t-2)/2 + d + 6 ≤ oddMoves p j := by
  have h5 : (5+108*q)%12=5 := by omega
  obtain ⟨_,_,e1,e2⟩ := first_three h5
  have step {t j : ℕ} (even : (collatzStep^[t]) (5+108*q)%2=0)
      (tie : (collatzStep^[t]) (5+108*q)=(collatzStep^[j]) p) :
      (collatzStep^[t+1]) (5+108*q) = (collatzStep^[j+1]) p ∧
        oddMoves p (j+1) = oddMoves p j := by
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',oddMoves,← tie]
    simp [oddUpdate,even]
  have at3 (l : ℕ) (tie : (collatzStep^[3]) (5+108*q)=(collatzStep^[l]) p) :
      d+6 ≤ oddMoves p l := by
    have lead := rise_at_odd (Nat.zero_le R) run
    simpa using rise_price hd lead hp hf tie.symm
  by_cases early : t<3
  · interval_cases t
    · obtain ⟨u,hu⟩ := hd
      have lift : 5+108*q = 5 + 3^(d+3)*(4*u) := by rw [hu,pow_add]; ring
      have h := depth_three_above_five (by omega : 2≤d+3) (by omega : (5+108*q)%2=1) lift hf hp hit.symm
      omega
    · obtain ⟨next,price⟩ := step e1 hit
      obtain ⟨last,price'⟩ := step e2 next
      have := at3 _ last
      omega
    · obtain ⟨last,price⟩ := step e2 hit
      have := at3 _ last
      omega
  let s := (t-2)/2
  have lead := rise_at_odd (show s≤R by dsimp [s];omega) run
  by_cases h : t=3+2*s
  · rw [h] at hit
    exact rise_price hd lead hp hf hit.symm
  have even : (collatzStep^[t]) (5+108*q)%2=0 := by
    have prev := (rise_at_odd (show s-1≤R by dsimp [s];omega) run).end_odd
    rw [show t=3+2*(s-1)+1 by dsimp [s] at *;omega,Function.iterate_succ_apply']
    simp [collatzStep,Nat.even_iff,prev]
    omega
  obtain ⟨last,price⟩ := step even hit
  rw [show t+1=3+2*s by dsimp [s] at *;omega] at last
  rw [←price]
  exact rise_price hd lead hp hf last.symm

end CollatzMarks.Reverse
