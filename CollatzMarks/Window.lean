import CollatzMarks.Progression

/-! Bounded meetings inside the sufficient progression at four modulo 81. -/
namespace CollatzMarks
namespace Window

private theorem odd_shift (c d q : ℕ) : oddUpdate (2*d*q+c) = oddUpdate c := by
  unfold oddUpdate
  rw [Nat.mul_assoc, show (2*(d*q)+c)%2 = c%2 by omega]

private theorem gain_pow (c : ℕ) : shortcutGain c = 3^(oddUpdate c) := by
  by_cases h : c % 2 = 0 <;> simp [shortcutGain, oddUpdate, h]

private theorem flag_le (c : ℕ) : oddUpdate c ≤ 1 := by
  unfold oddUpdate; split <;> decide

private theorem twice_step (c : ℕ) : 2 * shortcut c = 3^(oddUpdate c)*c + oddUpdate c := by
  by_cases h : c % 2 = 0 <;> simp [shortcut, oddUpdate, h] <;> omega

private theorem shifted_step (c : ℕ) : 3^(oddUpdate c)*(c+1) ≤ 2*(shortcut c+1) := by
  by_cases h : c % 2 = 0 <;> simp [shortcut, oddUpdate, h] <;> omega

private theorem count_le (k x : ℕ) : (shortcutProfile k x).1 ≤ k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have := ih (shortcut x)
    have := flag_le x
    simp only [shortcutProfile]
    omega

private theorem profile_end (k x : ℕ) : (shortcutProfile k x).2 = (shortcut^[k]) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih _

private theorem profile_shift (k q c : ℕ) : shortcutProfile k (2^k*q+c) =
    ((shortcutProfile k c).1, 3^(shortcutProfile k c).1*q+(shortcutProfile k c).2) := by
  induction k generalizing q c with
  | zero => simp [shortcutProfile]
  | succ k ih =>
    rw [pow_succ' 2, shortcutProfile, odd_shift, shortcut_affine,
      show shortcutGain c * 2^k * q = 2^k * (shortcutGain c*q) by ring, ih]
    simp only [shortcutProfile, gain_pow, pow_add, Nat.mul_assoc]

/-- Bounds with the *actual* number of odd updates in the window. -/
private theorem envelope (k x : ℕ) :
    let u := (shortcutProfile k x).1
    let y := (shortcut^[k]) x
    3^u*(x+1) ≤ 2^k*(y+1) ∧ 2^k*(y+1) ≤ 3^u*x + 3^k := by
  induction k generalizing x with
  | zero => simp [shortcutProfile]
  | succ k ih =>
    let p := shortcutProfile k (shortcut x)
    let y := (shortcut^[k]) (shortcut x)
    have h := ih (shortcut x)
    change 3^p.1*(shortcut x+1) ≤ 2^k*(y+1) ∧ 2^k*(y+1) ≤ 3^p.1*shortcut x+3^k at h
    have ht : 3^p.1 * oddUpdate x ≤ 3^k := calc
      _ ≤ 3^p.1 * 1 := Nat.mul_le_mul_left _ (flag_le x)
      _ ≤ _ := by simpa only [Nat.mul_one] using Nat.pow_le_pow_right (by decide : 0 < 3) (count_le k (shortcut x))
    rw [Function.iterate_succ_apply]
    change 3^(p.1+oddUpdate x)*(x+1) ≤ 2^(k+1)*(y+1) ∧
      2^(k+1)*(y+1) ≤ 3^(p.1+oddUpdate x)*x+3^(k+1)
    constructor
    · calc
        _ = 3^p.1 * (3^(oddUpdate x)*(x+1)) := by rw [pow_add]; ring
        _ ≤ 3^p.1 * (2*(shortcut x+1)) := Nat.mul_le_mul_left _ (shifted_step x)
        _ = 2*(3^p.1*(shortcut x+1)) := by ring
        _ ≤ 2*(2^k*(y+1)) := Nat.mul_le_mul_left _ h.1
        _ = _ := by rw [pow_succ]; ring
    · calc
        _ = 2*(2^k*(y+1)) := by rw [pow_succ]; ring
        _ ≤ 2*(3^p.1*shortcut x+3^k) := Nat.mul_le_mul_left _ h.2
        _ = 3^p.1*(2*shortcut x)+2*3^k := by ring
        _ = 3^(p.1+oddUpdate x)*x + (3^p.1*oddUpdate x)+2*3^k := by rw [twice_step, pow_add]; ring
        _ ≤ 3^(p.1+oddUpdate x)*x + 3^k + 2*3^k := by omega
        _ = _ := by rw [pow_succ 3 k]; ring

/-- For a least nonnegative dyadic representative the endpoint is strictly
below its ternary slope. This controls the sign when translating backwards. -/
private theorem intercept_lt (k r : ℕ) (hr : r < 2^k) :
    (shortcutProfile k r).2 < 3^(shortcutProfile k r).1 := by
  induction k generalizing r with
  | zero => simpa [shortcutProfile] using hr
  | succ k ih =>
    let z := shortcut r
    let D := 2^k
    let t := z / D
    let a := z % D
    have hD : 0 < D := Nat.two_pow_pos _
    have ha : a < D := Nat.mod_lt _ hD
    have ht : t < 3^(oddUpdate r) := by
      apply (Nat.div_lt_iff_lt_mul hD).mpr
      change shortcut r < 3^(oddUpdate r) * 2^k
      rw [pow_succ] at hr
      by_cases he : r%2 = 0 <;> simp [shortcut, oddUpdate, he] <;> omega
    have hrepr : D*t+a = z := by dsimp [t,a]; rw [Nat.add_comm, Nat.mod_add_div]
    have prof := profile_shift k t a
    change shortcutProfile k (D*t+a) = _ at prof
    rw [hrepr] at prof
    let g := 3^(shortcutProfile k a).1
    have hlo : (shortcutProfile k a).2 < g := ih a ha
    change (shortcutProfile k z).2 < 3^((shortcutProfile k z).1+oddUpdate r)
    rw [prof, pow_add]
    change g*t+(shortcutProfile k a).2 < g * 3^(oddUpdate r)
    calc _ < g*(t+1) := by rw [Nat.mul_succ]; omega
         _ ≤ _ := Nat.mul_le_mul_left _ ht

/-- A run prescribed by divisibility of the shifted start attains the maximum
possible growth for the full forward window. -/
private theorem growth {n k : ℕ} (hd : 2^k ∣ n+1) :
    2^k * ((shortcut^[k]) n + 1) = 3^k * (n+1) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨v,hv⟩ := hd
    have htwo : n+1 = 2*(2^k*v) := by rw [hv, pow_succ']; ring
    have he : n%2 ≠ 0 := by omega
    have hn : 2*(shortcut n+1) = 3*(n+1) := by simp [shortcut, he]; omega
    have hb : shortcut n+1 = 2^k*(3*v) := by
      rw [hv, pow_succ] at hn
      calc _ = (2*(shortcut n+1))/2 := by omega
           _ = _ := by rw [hn]; ring_nf; omega
    rw [Function.iterate_succ_apply, pow_succ' 2, Nat.mul_assoc, ih ⟨_,hb⟩, pow_succ' 3]
    rw [Nat.mul_left_comm 2, hn]
    ring

/-- Removing a multiple of 81 from the parameter of an earlier prefix
gives another nonnegative point of the same residue. Its smallest possible
value is four. This forces the linear comparison in the required direction. -/
private theorem compare_prefix {n p a L G C v v₀ r c : ℕ} (hn : 4 ≤ n)
    (hC : 0 < C) (hpmod : 4 ≤ p % 81) (hp : p = L*v+r) (ha : a = G*v+c)
    (hc : c < G) (hdiv : 81 ∣ v₀) (hchange : G*v₀ = C*(n-4))
    (hlo : G*(p+1) ≤ L*(a+1)) (hband : C*n ≤ a ∧ a+1 ≤ C*(n+1)) : n ≤ p := by
  have hle : G*v₀ ≤ a := hchange ▸ (Nat.mul_le_mul_left C (Nat.sub_le n 4)).trans hband.1
  have hv : v₀ ≤ v := by
    by_contra! h
    have hh := Nat.mul_le_mul_left G (by omega : v+1 ≤ v₀)
    rw [Nat.mul_succ] at hh
    omega
  obtain ⟨s,hs⟩ : ∃ s, v=v₀+s := ⟨v-v₀,by omega⟩
  let start := L*s+r
  let middle := G*s+c
  have hp' : p = L*v₀+start := by rw [hp,hs]; dsimp [start]; ring
  have ha' : a = G*v₀+middle := by rw [ha,hs]; dsimp [middle]; ring
  have hmin : 4 ≤ start := by
    obtain ⟨t,ht⟩ := hdiv
    have eq : p = 81*(L*t)+start := by rw [hp',ht]; ring
    rw [eq] at hpmod
    omega
  have hup : middle+1 ≤ 5*C := by
    have eq : C*(n+1) = G*v₀+5*C := by
      rw [show n+1=(n-4)+5 by omega, Nat.mul_add, ← hchange]; ring
    have hh := hband.2
    rw [eq,ha'] at hh
    omega
  have hcomp : G*(start+1) ≤ L*(middle+1) := by
    rw [hp',ha',show G*(L*v₀+start+1) = L*(G*v₀)+G*(start+1) by ring,
      show L*(G*v₀+middle+1) = L*(G*v₀)+L*(middle+1) by ring] at hlo
    omega
  have hscale : G ≤ L*C := by
    have hh : 5*G ≤ 5*(L*C) := calc
      _ = G*5 := by ring
      _ ≤ G*(start+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ L*(middle+1) := hcomp
      _ ≤ L*(5*C) := Nat.mul_le_mul_left _ hup
      _ = _ := by ring
    omega
  have hh : C*(n-4) ≤ C*(L*v₀) := calc
    _ = G*v₀ := hchange.symm
    _ ≤ (L*C)*v₀ := Nat.mul_le_mul_right _ hscale
    _ = _ := by ring
  have := Nat.le_of_mul_le_mul_left hh hC
  omega

private theorem short_meeting {n p i j : ℕ} (hd : 2^i ∣ n+1) (hj : j ≤ i)
    (he : (shortcut^[i]) n = (shortcut^[j]) p) : n ≤ p := by
  obtain ⟨d,hd'⟩ : ∃ d, i=j+d := ⟨i-j,by omega⟩
  let z := (shortcut^[j]) p
  have h1 := growth hd
  rw [he] at h1
  have hu : 2^j*(z+1) ≤ 3^j*(p+1) := calc
    _ ≤ 3^(shortcutProfile j p).1 * p + 3^j := (envelope j p).2
    _ ≤ 3^j * p + 3^j := Nat.add_le_add_right (Nat.mul_le_mul_right p
      (Nat.pow_le_pow_right (by decide : 0 < 3) (count_le j p))) _
    _ = _ := by ring
  have hh : 3^j*(3^d*(n+1)) ≤ 3^j*(2^d*(p+1)) := calc
    _ = 3^i*(n+1) := by rw [hd',pow_add]; ring
    _ = 2^d*(2^j*(z+1)) := by rw [← h1,hd',pow_add]; dsimp [z]; ring
    _ ≤ 2^d*(3^j*(p+1)) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring
  have hc := Nat.le_of_mul_le_mul_left hh (Nat.pow_pos (by decide : 0<3))
  have hl := (Nat.mul_le_mul_right (n+1) (Nat.pow_le_pow_left (by decide : 2≤3) d)).trans hc
  have := Nat.le_of_mul_le_mul_left hl (Nat.two_pow_pos d)
  omega

/-- Starts simultaneously near minus one in base two and four in base three
cannot meet a smaller four-modulo-81 orbit within the two shortcut budgets. -/
private theorem no_shortcut_meeting_of_lower_residue {n p T i j : ℕ} (h2 : 2^T ∣ n+1)
    (h3 : ∃ t, n = 4 + 81*3^T*t) (hp : 4 ≤ p % 81) (hi : i ≤ T) (hj : j ≤ T)
    (he : (shortcut^[i]) n = (shortcut^[j]) p) : n ≤ p := by
  have hdi := (pow_dvd_pow 2 hi).trans h2
  by_cases hji : j ≤ i
  · exact short_meeting hdi hji he
  obtain ⟨d,hd⟩ : ∃ d, j = i+d := ⟨j-i,by omega⟩
  let a := (shortcut^[d]) p
  let L := 2^d
  let r := p%L
  let v := p/L
  let u := (shortcutProfile d r).1
  let G := 3^u
  let c := (shortcutProfile d r).2
  let s := (shortcutProfile i a).1
  let C := 3^(i-s)
  have hC : 0 < C := Nat.pow_pos (by decide)
  have hL : 0 < L := Nat.two_pow_pos _
  have hP : L*v+r=p := by dsimp [v,r]; rw [Nat.add_comm, Nat.mod_add_div]
  have hs := profile_shift d v r
  change shortcutProfile d (L*v+r) = (u,G*v+c) at hs
  rw [hP] at hs
  have ha : a = G*v+c := by
    dsimp only [a]; rw [← profile_end, hs]
  have hu : u ≤ T := (count_le d r).trans (by omega)
  have hlow : G*(p+1) ≤ L*(a+1) := by
    have hh := (envelope d p).1
    rw [hs] at hh
    exact hh
  have hc : c < G := intercept_lt d r (Nat.mod_lt _ hL)
  have hfactor : 3^i = 3^s*C := by
    have hsle : s ≤ i := count_le i a
    simp only [C, ← pow_add, Nat.add_sub_of_le hsle]
  have he' : (shortcut^[i]) n = (shortcut^[i]) a := by
    rw [hd, Function.iterate_add_apply] at he; exact he
  have hg := growth hdi
  rw [he'] at hg
  obtain ⟨hleft,hright⟩ := envelope i a
  change 3^s*(a+1) ≤ _ at hleft
  change _ ≤ 3^s*a+3^i at hright
  rw [hg, hfactor, Nat.mul_assoc] at hleft
  rw [hg, hfactor, Nat.mul_assoc, ← Nat.mul_add] at hright
  have hh := Nat.le_of_mul_le_mul_left hright (Nat.pow_pos (by decide : 0 < 3))
  rw [Nat.mul_succ] at hh
  have hband : C*n ≤ a ∧ a+1 ≤ C*(n+1) :=
    ⟨by omega, Nat.le_of_mul_le_mul_left hleft (Nat.pow_pos (by decide : 0 < 3))⟩
  obtain ⟨t,hn⟩ := h3
  let v₀ := 81 * (3^(T-u)*C*t)
  have hchange : G*v₀=C*(n-4) := by
    rw [hn, Nat.add_sub_cancel_left]
    have hu' : 3^T = 3^u * 3^(T-u) := by rw [← pow_add, Nat.add_sub_of_le hu]
    dsimp [G,v₀]
    conv_rhs => rw [hu']
    ring
  exact compare_prefix (by omega) hC hp hP.symm ha hc (dvd_mul_right _ _) hchange hlow hband

/-- The equal-residue shortcut criterion. -/
theorem no_shortcut_meeting_below {n p T i j : ℕ} (h2 : 2^T ∣ n+1)
    (h3 : ∃ t, n = 4 + 81*3^T*t) (hp : p % 81 = 4) (hi : i ≤ T) (hj : j ≤ T)
    (he : (shortcut^[i]) n = (shortcut^[j]) p) : n ≤ p :=
  no_shortcut_meeting_of_lower_residue h2 h3 hp.ge hi hj he

/-- At a common ordinary state both shortcut trajectories can be synchronized:
if the state is even, take its halving; an odd state is already synchronized. -/
private def settled (x : ℕ) := if x % 2 = 0 then x / 2 else x

private theorem synchronize (j x : ℕ) :
    ∃ i ≤ j+1, (shortcut^[i]) x = settled ((collatzStep^[j]) x) := by
  induction j using Nat.strong_induction_on generalizing x with
  | h j ih =>
    cases j with
    | zero =>
      by_cases he : x%2=0
      · exact ⟨1,by decide,by simp [settled,shortcut,he]⟩
      · exact ⟨0,by decide,by simp [settled,he]⟩
    | succ j =>
      by_cases he : x%2=0
      · have hstep : collatzStep x = shortcut x := by simp [collatzStep, Nat.even_iff, shortcut, he]
        obtain ⟨i,hi,hit⟩ := ih j (by omega) (shortcut x)
        exact ⟨i+1,by omega,by rwa [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep]⟩
      · cases j with
        | zero =>
          have ho : (3*x+1)%2=0 := by omega
          exact ⟨1,by decide,by simp [settled,collatzStep,shortcut,Nat.even_iff,he,ho]⟩
        | succ j =>
          have hh : (collatzStep^[2]) x = shortcut x := by simpa [oddUpdate,he] using ordinary_shortcut x
          obtain ⟨i,hi,hit⟩ := ih j (by omega) (shortcut x)
          exact ⟨i+1,by omega,by rw [Function.iterate_succ_apply, show j+1+1 = j+2 by omega, Function.iterate_add_apply collatzStep j 2, hh]; exact hit⟩

/-- The comparison only needs the other starting residue to be at least four. -/
theorem no_ordinary_meeting_of_lower_residue {n p T i j : ℕ} (h2 : 2^(T+1) ∣ n+1)
    (h3 : ∃ t, n = 4 + 81*3^(T+1)*t) (hp : 4 ≤ p % 81) (hi : i ≤ T) (hj : j ≤ T)
    (he : (collatzStep^[i]) n = (collatzStep^[j]) p) : n ≤ p := by
  obtain ⟨k,hk,hx⟩ := synchronize i n
  obtain ⟨l,hl,hy⟩ := synchronize j p
  exact no_shortcut_meeting_of_lower_residue h2 h3 hp (by omega : k ≤ T+1) (by omega : l ≤ T+1)
    ((hx.trans (congrArg settled he)).trans hy.symm)

/-- The same obstruction applies to ordinary Collatz steps. -/
theorem no_ordinary_meeting_below {n p T i j : ℕ} (h2 : 2^(T+1) ∣ n+1)
    (h3 : ∃ t, n = 4 + 81*3^(T+1)*t) (hp : p % 81 = 4) (hi : i ≤ T) (hj : j ≤ T)
    (he : (collatzStep^[i]) n = (collatzStep^[j]) p) : n ≤ p :=
  no_ordinary_meeting_of_lower_residue h2 h3 hp.ge hi hj he

private theorem stays_high {n T i : ℕ} (h2 : 2^(T+1) ∣ n+1) (hi : i ≤ T) :
    n ≤ (collatzStep^[i]) n := by
  obtain ⟨k,hk,hit⟩ := synchronize i n
  have hg := growth ((pow_dvd_pow 2 (by omega : k ≤ T+1)).trans h2)
  have hb : 2^k*(n+1) ≤ 2^k*((shortcut^[k]) n+1) :=
    (Nat.mul_le_mul_right (n+1) (Nat.pow_le_pow_left (by decide : 2≤3) k)).trans hg.symm.le
  have hc := Nat.le_of_mul_le_mul_left hb (Nat.two_pow_pos k)
  rw [hit] at hc
  unfold settled at hc
  split at hc <;> omega

private theorem convergent_shadow (H B : ℕ) :
    ∃ n t : ℕ, B ≤ t ∧ n = 4 + 81*3^H*t ∧ 2^H ∣ n+1 ∧ ReachesOne n := by
  let D := 2^H
  let M := 3^(H+4)
  have hD : 0 < D := Nat.two_pow_pos _
  have hM : M = 81*3^H := by dsimp [M]; rw [pow_add]; ring
  have h3 : 0 < 3^H := Nat.pow_pos (by decide)
  have hM4 : 4 < M := by omega
  have coprime : Nat.Coprime D M := ((by decide : Nat.Coprime 2 3).pow_left H).pow_right _
  let seed := Nat.chineseRemainder coprime (D-1) 4
  let r := seed.val
  have hleft : r % D = D-1 :=
    (show r % D = (D-1) % D from seed.property.1).trans (Nat.mod_eq_of_lt (by omega))
  have hright : r % M = 4 :=
    (show r % M = 4 % M from seed.property.2).trans (Nat.mod_eq_of_lt hM4)
  obtain ⟨k,hk,_,hmeet⟩ := Progression.meets_every_address (x := 1) (by decide) H (H+4) r (B+1)
  let n := r+(D*M)*k
  let t := r/M+D*k
  have ht : B ≤ t := by
    change B ≤ r/M+D*k
    exact (show B ≤ k by omega).trans ((Nat.le_mul_of_pos_left k hD).trans (Nat.le_add_left _ _))
  have hn : n = 4 + M*t := by
    have := Nat.mod_add_div r M
    dsimp [n,t]
    rw [Nat.mul_add, show D*M*k=M*(D*k) by ring]
    omega
  have hd : D ∣ n+1 := by
    refine ⟨r/D+1+M*k, ?_⟩
    have hh := Nat.mod_add_div r D
    dsimp [n]
    rw [Nat.mul_add, Nat.mul_succ, Nat.mul_assoc]
    omega
  exact ⟨n,t,ht,by rw [hn,hM, Nat.mul_assoc],hd,hmeet.reachesOne_iff.mpr ⟨0,rfl⟩⟩

/-- For every search radius there are arbitrarily large convergent starts in
the sufficient four-modulo-81 progression whose initial ordinary orbit stays
above its start and meets no smaller member's initial orbit in that radius.
Both search clocks are bounded independently. -/
theorem bounded_meeting_search_fails (T B : ℕ) :
    ∃ q ≥ B, ReachesOne (4+81*q) ∧
      (∀ i ≤ T, 4+81*q ≤ (collatzStep^[i]) (4+81*q)) ∧
      ∀ r < q, ∀ i ≤ T, ∀ j ≤ T,
        (collatzStep^[i]) (4+81*q) ≠ (collatzStep^[j]) (4+81*r) := by
  obtain ⟨n,t,ht,hn,h2,good⟩ := convergent_shadow (T+1) B
  let q := 3^(T+1)*t
  have heq : n = 4+81*q := by rw [hn]; dsimp [q]; ring
  have hq : B ≤ q := ht.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<3)))
  refine ⟨q,hq,heq ▸ good,?_,?_⟩
  · intro i hi
    rw [← heq]
    exact stays_high h2 hi
  · intro r hr i hi j hj hi'
    rw [← heq] at hi'
    have hbad := no_ordinary_meeting_below h2 ⟨t,hn⟩ (by omega : (4+81*r)%81=4) hi hj hi'
    omega

/-- A smaller member can finish the proof by induction on the index even
when it joins the trajectory at a different ordinary time. -/
theorem collatz_iff_seventeen_descent : CollatzTarget ↔ ∀ q : ℕ,
    ReachesOne (17+384*q) ∨ ∃ r < q, Meet (17+384*q) (17+384*r) := by
  constructor
  · exact fun h q ↦ Or.inl (h _ (by omega))
  · intro h
    apply Progression.collatz_iff_seventeen.mpr
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      obtain hits | ⟨r,hr,hm⟩ := h q
      · exact hits
      · exact hm.reachesOne_iff.mpr (ih r hr)

private theorem project_seventeen (q i : ℕ) :
    (collatzStep^[10]) ((collatzStep^[i]) (17+384*q)) = (collatzStep^[i]) (4+81*q) := by
  rw [← Function.iterate_add_apply, Nat.add_comm 10 i, Function.iterate_add_apply, Progression.seventeen_after_ten]

/-- Seven steps always give a smaller ordinary value here. Nevertheless
no fixed budget on both clocks suffices to hit one or join a smaller member
of this very progression, even among starts already known to converge. -/
theorem seventeen_needs_unbounded_search (T B : ℕ) :
    ∃ q ≥ B, ReachesOne (17+384*q) ∧
      (∀ i ≤ T, (collatzStep^[i]) (17+384*q) ≠ 1) ∧
      ∀ r < q, ∀ i ≤ T, ∀ j ≤ T,
        (collatzStep^[i]) (17+384*q) ≠ (collatzStep^[j]) (17+384*r) := by
  obtain ⟨q,hq,hits,high,noMeet⟩ := bounded_meeting_search_fails T (B+1)
  refine ⟨q,by omega,(reachesOne_iterate_iff _ 10).mp (by rwa [Progression.seventeen_after_ten]),?_,?_⟩
  · intro i hi h
    have eq : (collatzStep^[i]) (4+81*q) = 4 :=
      (project_seventeen q i).symm.trans ((congrArg (collatzStep^[10]) h).trans (by decide))
    have hh := high i hi
    rw [eq] at hh
    omega
  · intro r hr i hi j hj he
    exact noMeet r hr i hi j hj (((project_seventeen q i).symm.trans (congrArg (collatzStep^[10]) he)).trans
      (project_seventeen r j))

/-- The only smaller member of the progression below 401 is 17. Their
initial windows through step 14 are disjoint. The next step from 401
reaches 16, which the orbit of 17 visited at step eight. -/
theorem first_companion_401 :
    (collatzStep^[7]) 401 = 113 ∧
    (∀ i j : Fin 15, (collatzStep^[i.val]) 401 ≠ (collatzStep^[j.val]) 17) ∧
    (collatzStep^[15]) 401 = 16 ∧ (collatzStep^[8]) 17 = 16 ∧
    (collatzStep^[19]) 401 = 1 := by decide +kernel

end Window
end CollatzMarks
