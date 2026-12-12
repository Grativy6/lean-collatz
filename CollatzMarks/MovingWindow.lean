import CollatzMarks.Excess

/-! Exact minimum companion cost through a prescribed ordinary time.
The rise, exit phase and companion construction come from the second
parallel investigation of the address 236201 modulo 4478976. -/

namespace CollatzMarks.Reverse

/-- At an even observation the compulsory halving has already been priced. -/
def weight (x : ℕ) := if x % 2 = 0 then x/2+1 else x+1

private theorem weight_le (x : ℕ) : weight x ≤ x+1 := by
  unfold weight
  split <;> omega

private theorem weight_step (x : ℕ) :
    2^(oddUpdate x) * weight (collatzStep x) ≤ 3^(oddUpdate x) * weight x := by
  by_cases h : x % 2 = 0
  · simpa [collatzStep, oddUpdate, Nat.even_iff, h, weight] using weight_le (x/2)
  · have he : (3*x+1)%2=0 := by omega
    simp only [collatzStep, Nat.even_iff, h, if_false, oddUpdate, pow_one, weight, he, if_true]
    omega

private theorem clock_growth (t x : ℕ) :
    2^(oddMoves x t) * weight ((collatzStep^[t]) x) ≤ 3^(oddMoves x t) * weight x := by
  induction t with
  | zero => simp [oddMoves]
  | succ t ih =>
    let y := (collatzStep^[t]) x
    rw [Function.iterate_succ_apply', oddMoves, pow_add, pow_add]
    calc
      _ = 2^(oddMoves x t)*(2^(oddUpdate y)*weight (collatzStep y)) := by
        dsimp [y]
        ring
      _ ≤ 2^(oddMoves x t)*(3^(oddUpdate y)*weight y) :=
        Nat.mul_le_mul_left _ (weight_step y)
      _ = 3^(oddUpdate y)*(2^(oddMoves x t)*weight y) := by ring
      _ ≤ 3^(oddUpdate y)*(3^(oddMoves x t)*weight x) := Nat.mul_le_mul_left _ ih
      _ = _ := by dsimp [y]; ring

private theorem budget_growth {t x L : ℕ} (h : oddMoves x t ≤ L) :
    2^L * weight ((collatzStep^[t]) x) ≤ 3^L * weight x := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  rw [hd, pow_add, pow_add]
  calc _ = 2^d * (2^(oddMoves x t) * weight ((collatzStep^[t]) x)) := by ring
    _ ≤ 3^d * (3^(oddMoves x t) * weight x) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (clock_growth t x)
    _ = _ := by ring

/-- The power in 4^(3^r)-1 is exact; cubing raises it by precisely one. -/
private theorem phase (r : ℕ) :
    ∃ w : ℕ, w%3=1 ∧ 2^(2*3^r) = 1+3^(r+1)*w := by
  induction r with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ r ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨w+3*(3^r*w^2+(3^r)^2*w^3), by omega, ?_⟩
    rw [show 2*3^(r+1) = (2*3^r)*3 by rw [pow_succ]; ring, pow_mul, he]
    simp only [pow_succ 3]
    ring

/-- Choose a rising run whose growth puts a J-halving exit in a short height band. -/
private theorem balanced (J : ℕ) (hJ : 0 < J) :
    ∃ s ≥ J, 2*2^(s+J) ≤ 3^(s+1) ∧ 3^(s+1) < 3*2^(s+J) := by
  have hex : ∃ s : ℕ, 2*2^(s+J) ≤ 3^(s+1) := by
    refine ⟨2*J, ?_⟩
    calc 2*2^(2*J+J) = 2*8^J := by rw [show 2*J+J=3*J by omega, pow_mul]; norm_num
      _ ≤ 3*9^J := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) J)
      _ = 3^(2*J+1) := by rw [pow_succ, pow_mul]; ring
  let s := Nat.find hex
  have hlo : 2*2^(s+J) ≤ 3^(s+1) := Nat.find_spec hex
  have hs : J ≤ s := by
    by_contra! hh
    have small : 3^(s+1) < 2*2^(s+J) := calc
      3^(s+1) < 4^(s+1) := Nat.pow_lt_pow_left (by decide) (by omega)
      _ = 2^(2*(s+1)) := by rw [pow_mul]; norm_num
      _ ≤ 2^(s+J+1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_succ]; ring
    omega
  have prev : ¬ 2*2^(s-1+J) ≤ 3^(s-1+1) := Nat.find_min hex (show s-1<s by omega)
  have e : s-1+1=s := by omega
  have e' : s-1+J+1=s+J := by omega
  have hup : 3^s < 2^(s+J) := by
    rw [← e', pow_succ]
    rw [e, Nat.mul_comm 2] at prev
    omega
  exact ⟨s,hs,hlo,by simpa [pow_succ, Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hup (by decide : 0<3)⟩

/-- Read the ternary digits left by the exit. Here y is the odd endpoint. -/
private theorem exit_charge {x z y R r : ℕ}
    (run : History 3 x (List.replicate R 1) z)
    (cut : 3*z+1 = 2^(2*3^r+1)*y) (hy : y%2=1) (large : r+2 ≤ R+1) :
    ∃ u : ℕ, 0<u ∧ ¬3∣u ∧ y+1=2*3^(r+1)*u := by
  obtain ⟨v,_,_,hz⟩ := run.ones_parameters
  obtain ⟨w,hw,hA⟩ := phase r
  let A := 2^(2*3^r)
  let P := 3^(r+1)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le large
  let b := 3^d*v
  have core : A*y+1 = 3^(R+1)*v := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    calc 2*(A*y+1) = (3*z+1)+2 := by rw [cut, pow_succ]; dsimp [A]; ring
      _ = 3*(z+1) := by ring
      _ = 2*(3^(R+1)*v) := by rw [hz,pow_succ]; ring
  have factor : 3^(R+1)*v = P*(3*b) := by
    rw [hd, pow_add, show r+2 = (r+1)+1 by omega, pow_succ]
    dsimp [P,b]
    ring
  have eq : A*(y+1) = P*(3*b+w) := calc
    A*(y+1) = (A*y+1)+P*w := by have : A=1+P*w := hA; rw [this]; ring
    _ = _ := by rw [core, factor]; ring
  have cop : P.Coprime A :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  obtain ⟨v',hv'⟩ := cop.dvd_of_dvd_mul_left (show P ∣ A*(y+1) from ⟨_,eq⟩)
  have eq' : A*v'=3*b+w := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<P from Nat.pow_pos (by decide : 0<3))
    calc P*(A*v') = A*(P*v') := by ring
      _ = _ := by rwa [← hv']
  have hAm : A%3=1 := by
    change 2^(2*3^r)%3=1
    rw [hA,pow_succ, show 3^r * 3 * w = 3*(3^r*w) by ring]
    omega
  have hm : v'%3=1 := by
    have e := congrArg (·%3) eq'
    change (A*v')%3=(3*b+w)%3 at e
    rw [Nat.mul_mod, hAm, Nat.one_mul, Nat.mod_mod] at e
    omega
  have hpodd : P%2=1 := by
    exact Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  have hvEven : v'%2=0 := by
    have e := congrArg (·%2) hv'
    change (y+1)%2=(P*v')%2 at e
    rw [Nat.mul_mod, hpodd, Nat.one_mul, Nat.mod_mod] at e
    omega
  let u := v'/2
  have vu : v'=2*u := by dsimp [u]; omega
  refine ⟨u,by omega,?_,?_⟩
  · rintro ⟨g,hg⟩
    rw [vu,hg] at hm
    omega
  · rw [hv',vu]
    dsimp [P]
    ring

/-- At this exit the height already defeats every smaller source with at most L odd steps.
The upper side keeps the constructed longer reversal affordable. -/
private theorem exit_band {q s J L y z : ℕ} (hq : 0<q) (hJ : 0<J)
    (low : 2*2^(s+J) ≤ 3^(s+1)) (high : 3^(s+1)<3*2^(s+J))
    (run : History 3 (4+81*q) (List.replicate (s+L) 1) z)
    (cut : 3*z+1=2^J*y) :
    3^(L+1)*((5+108*q)+1) < 2^(L+1)*(y+1) ∧
    2^L*(y+1) ≤ 3^(L+1)*(5+108*q) := by
  let D := 2^(s+J)
  let x := 4+81*q
  let n := 5+108*q
  have h := Handoff.run_balance run cut
  have powD : 2^(s+L+J) = D*2^L := by
    dsimp [D]
    rw [show s+L+J = s+J+L by omega, pow_add]
  have pow3 : 3^(s+L+1) = 3^(s+1)*3^L := by
    rw [show s+L+1=s+1+L by omega, pow_add]
  rw [powD,pow3] at h
  change D*2^L*y+2^(s+L+1) = 3^(s+1)*3^L*(x+1) at h
  have hD : 0<D := Nat.two_pow_pos _
  have twole : 2^(s+L+1)≤D*2^L := by
    rw [← powD]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlo : D*(3^(L+1)*(n+1)) < D*(2^(L+1)*(y+1)) := calc
    D*(3^(L+1)*(n+1)) = D*(3^L*(3*(n+1))) := by rw [pow_succ]; ring
    _ < D*(3^L*(4*(x+1))) :=
      Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_left (by dsimp [x,n];omega) (Nat.pow_pos (by decide : 0<3))) hD
    _ = 2*((2*D)*(3^L*(x+1))) := by ring
    _ ≤ 2*(3^(s+1)*(3^L*(x+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ low)
    _ ≤ D*(2^(L+1)*(y+1)) := by
      rw [← Nat.mul_assoc (3^(s+1)), ← h, pow_succ 2 L]
      rw [show D*(2^L*2*(y+1)) = 2*(D*2^L*y+D*2^L) by ring]
      omega
  have hup : D*(2^L*(y+1)) ≤ D*(3^(L+1)*n) := calc
    D*(2^L*(y+1)) ≤ 3^(s+1)*(3^L*(x+1))+D*2^L := by
      rw [← (Nat.mul_assoc (3^(s+1)) (3^L) (x+1)), ← h,
        show D*(2^L*(y+1)) = D*2^L*y + D*2^L by ring]
      exact Nat.add_le_add_right (Nat.le_add_right _ _) _
    _ ≤ (3*D)*(3^L*(x+1))+D*3^L := Nat.add_le_add
      (Nat.mul_le_mul_right _ high.le) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    _ = D*(3^L*(3*(x+1)+1)) := by ring
    _ ≤ _ := by
      rw [pow_succ]
      have e : 3*(x+1)+1≤3*n := by dsimp [x,n]; omega
      simpa only [Nat.mul_assoc, Nat.mul_comm 3 n] using
        Nat.mul_le_mul_left D (Nat.mul_le_mul_left (3^L) e)
  exact ⟨Nat.lt_of_mul_lt_mul_left hlo,Nat.le_of_mul_le_mul_left hup hD⟩

private theorem small_of_charge {n y r : ℕ} (hc : ∃ u : ℕ, 0<u ∧ ¬3∣u ∧ y+1=2*3^(r+1)*u)
    (pay : 32*2^r*(y+1)≤3^(r+1)*n) :
    ∃ p < n, p%12=5 ∧ ∃ j, (collatzStep^[j]) p=y ∧ oddMoves p j=r+1 := by
  obtain ⟨u,hu,h3,he⟩ := hc
  obtain ⟨p,b,hfive,hb,h⟩ := ancestor_from_charge hu h3 he
  have hp : 2 ≤ 2^b ∧ 2^b ≤ 32 := by rcases hb with rfl|rfl <;> decide
  have sz : 3^(r+1)*(p+1) ≤ 3^(r+1)*n := calc
    3^(r+1)*(p+1) = 3^r*(3*p+3) := by rw [pow_succ]; ring
    _ ≤ 3^r*(3*p+1+2^b) := Nat.mul_le_mul_left _ (by omega)
    _ = 2^b*2^r*(y+1) := by rw [← pow_add, h.refill_balance]
    _ ≤ 32*2^r*(y+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp.2)
    _ ≤ _ := pay
  have less := Nat.le_of_mul_le_mul_left sz (Nat.pow_pos (by decide : 0<3))
  refine ⟨p,by omega,hfive,_,h.ordinary,?_⟩
  simpa only [List.length_cons,List.length_replicate] using history_cost h

private theorem weight_during_ones {a b R : ℕ}
    (h : History 3 a (List.replicate R 1) b) (j : ℕ) (hj : j ≤ 2*R) :
    a+1 ≤ weight ((collatzStep^[j]) a) := by
  induction R generalizing a j with
  | zero =>
    have : j=0 := by omega
    simp [this,weight,h.start_odd]
  | succ R ih =>
    rw [List.replicate_succ] at h
    cases h with
    | @cons _ m _ _ _ ho _ hc tail =>
      have hs : collatzStep a=2*m := by
        simpa [collatzStep,Nat.even_iff,ho,pow_one] using hc
      have hm : a≤m := by rw [pow_one] at hc; omega
      have htwo : (collatzStep^[2]) a=m := by
        change collatzStep (collatzStep a)=m
        rw [hs]
        simp [collatzStep]
      by_cases j0 : j=0
      · simp [j0,weight,ho]
      by_cases j1 : j=1
      · simpa [j1,hs,weight] using hm
      have later := ih tail (j-2) (by omega)
      rw [show j=j-2+2 by omega,Function.iterate_add_apply,htwo]
      exact (Nat.add_le_add_right hm 1).trans later

def exitHalvings (L : ℕ) := 2*3^(L+9)+1

def exitWord (L s : ℕ) := List.replicate (s+L) 1 ++ [exitHalvings L]

/-- A prefix that admits a companion costing C, but no cheaper one at any
observation up to and including the displayed time. -/
def ExactWindow (C n i y : ℕ) : Prop :=
  n<y ∧ y%2=1 ∧ (collatzStep^[i]) n=y ∧
    (∀ t ≤ i, (collatzStep^[t]) n ≠ 1 ∧ ∀ p < n, p%12=5 → ∀ j,
      (collatzStep^[t]) n=(collatzStep^[j]) p → C ≤ oddMoves p j) ∧
    ∃ p<n, p%12=5 ∧ ∃ j, (collatzStep^[j]) p=y ∧ oddMoves p j=C

private theorem space_exact (L : ℕ) : 5*L+51 ≤ exitHalvings L := by
  unfold exitHalvings
  induction L with
  | zero => decide
  | succ L ih =>
    rw [show L+1+9=(L+9)+1 by omega,pow_succ]
    omega

/-- During the final block every extra step to the endpoint is an even step. -/
private theorem tail_free {n y p j t T J : ℕ} (atTop : (collatzStep^[T]) n=2^J*y)
    (lo : T≤t) (hi : t≤T+J) (he : (collatzStep^[t]) n=(collatzStep^[j]) p) :
    ∃ j', (collatzStep^[j']) p=y ∧ oddMoves p j'=oddMoves p j := by
  let d := t-T
  let e := T+J-t
  have ht : (collatzStep^[t]) n=2^e*y := by
    rw [show t=d+T by dsimp [d];omega, Function.iterate_add_apply,atTop,
      show J=d+e by dsimp [e,d];omega,pow_add,Nat.mul_assoc,halve_pow]
  have fromP := he.symm.trans ht
  refine ⟨e+j,?_,?_⟩
  · rw [Function.iterate_add_apply,fromP,halve_pow]
  · rw [Nat.add_comm e j,oddMoves_add,fromP,oddMoves_halves,Nat.add_zero]

/-- The rise is short enough for the congruence obstruction or already
too high for a companion limited to L+9 odd updates. -/
private theorem before_last {L q R z t j p : ℕ}
    (hrun : History 3 (4+81*q) (List.replicate R 1) z)
    (long : 5*L+51 ≤ R) (tern : 3^(5*L+51) ∣ q)
    (ht : t≤3+2*R) (hp : p < 5+108*q) (hf : p%12=5)
    (tie : (collatzStep^[t]) (5+108*q) = (collatzStep^[j]) p) :
    L+10 ≤ oddMoves p j := by
  by_contra! fail
  have cheap : oddMoves p j ≤ L+9 := by omega
  let n := 5+108*q
  let x := 4+81*q
  have p3 : (collatzStep^[3]) n=x := Handoff.three_after_seven q
  have bin : 2^(5*L+51) ∣ 5+81*q := by
    obtain ⟨u,_,hx,_⟩ := hrun.ones_parameters
    have hx' : 2^(R+1) ∣ 5+81*q := ⟨u, by omega⟩
    exact (pow_dvd_pow 2 (by omega : 5*L+51 ≤ R+1)).trans hx'
  have short : t≤2*(L+10)+3 := by
    by_contra! later
    obtain ⟨v,lead,tail⟩ := history_append_iff.mp
      (show History 3 x (List.replicate (L+10) 1 ++ List.replicate (R-(L+10)) 1) z by
        rwa [← List.replicate_add,show L+10+(R-(L+10))=R by omega])
    have earlyHeight : 3^(L+9)*(n+1)<2^(L+9)*(v+1) := by
      have hb := lead.ones_balance
      rw [show L+10=(L+9)+1 by omega, pow_succ 2 (L+9),pow_succ 3 (L+9)] at hb
      have base : 2*(n+1)<3*(x+1) := by dsimp [n,x]; omega
      have scaled := Nat.mul_lt_mul_of_pos_left base (Nat.pow_pos (by decide : 0<3) : 0<3^(L+9))
      rw [show 2^(L+9)*2*(v+1) = 2*(2^(L+9)*(v+1)) by ring,
        show 3^(L+9)*3*(x+1) = 3^(L+9)*(3*(x+1)) by ring] at hb
      rw [show 3^(L+9)*(2*(n+1)) = 2*(3^(L+9)*(n+1)) by ring] at scaled
      omega
    have atV : (collatzStep^[2*(L+10)]) x=v := by
      simpa [List.sum_replicate_nat, Nat.two_mul] using lead.ordinary
    have lower : v+1 ≤ weight ((collatzStep^[t]) n) := by
      let a := t-(3+2*(L+10))
      have te : t=a+2*(L+10)+3 := by dsimp [a]; omega
      rw [te,Function.iterate_add_apply,p3,Function.iterate_add_apply,atV]
      exact weight_during_ones tail a (by dsimp [a];omega)
    have upper := budget_growth cheap
    rw [← tie] at upper
    have small : weight p ≤ n+1 := (weight_le p).trans (by dsimp [n]; omega)
    exact (not_lt_of_ge (upper.trans (Nat.mul_le_mul_left _ small)))
      (earlyHeight.trans_le (Nat.mul_le_mul_left _ lower))
  have sj : j≤5*L+50 := by
    have := clock_lt hp tie
    omega
  exact Handoff.no_early_five_companion (T:=5*L+50) bin tern hf hp (by omega) sj tie

/-- A pointwise certificate for every realization of the indicated
word with the prescribed low ternary digits. -/
theorem exact_of_word {L s q y : ℕ} (hq : 0 < q) (tern : 3^(5*L+51) ∣ q)
    (hs : exitHalvings L ≤ s)
    (low : 2*2^(s+exitHalvings L) ≤ 3^(s+1))
    (high : 3^(s+1) < 3*2^(s+exitHalvings L))
    (hword : History 3 (4+81*q) (exitWord L s) y) :
    ∃ k, q=2187+41472*k ∧ 5+108*q=home k ∧
      ExactWindow (L+10) (5+108*q) (3+2*(s+L)+1+exitHalvings L) y := by
  let n := 5+108*q
  let R := s+L
  let J := exitHalvings L
  let r := L+9
  let i := 3+2*R+1+J
  have room : 5*L+51 ≤ J := space_exact L
  change J ≤ s at hs
  have hj : 0<J := by omega
  obtain ⟨z,run,last⟩ := history_append_iff.mp hword
  have hy := hword.end_odd
  have cut : 3*z+1=2^J*y := by
    cases last with | cons _ _ e w => cases w; exact e
  obtain ⟨u,_,hx,_⟩ := run.ones_parameters
  have bin : 512 ∣ 5+81*q :=
    (pow_dvd_pow 2 (show 9 ≤ s+L+1 by omega)).trans ⟨u,by omega⟩
  have addr := Handoff.address_of_powers bin
    ((pow_dvd_pow 3 (show 4≤5*L+51 by omega)).trans tern)
  let k := n / 4478976
  have hn : n = home k := by unfold home k n; omega
  have hk : q=2187+41472*k := by unfold n home at hn; omega
  have visit : (collatzStep^[i]) n=y := by
    have e := hword.ordinary
    simp only [exitWord,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil,List.sum_append,List.sum_cons,List.sum_nil,List.sum_replicate_nat] at e
    rw [show i=(s+L+(0+1)+(s+L+(exitHalvings L+0)))+3 by dsimp [i,R,J];omega,
      Function.iterate_add_apply,Handoff.three_after_seven]
    simpa only [Nat.mul_one] using e
  have charge := exit_charge run cut hy (show r+2≤s+L+1 by dsimp [r]; omega)
  obtain ⟨hlo,hup⟩ := exit_band hq hj low high run cut
  have pay : 32*2^r*(y+1)≤3^(r+1)*n := calc
    32*2^r*(y+1) = (32*2^9)*(2^L*(y+1)) := by dsimp [r]; rw [pow_add]; ring
    _ ≤ 3^9*(3^(L+1)*n) := Nat.mul_le_mul (by decide) hup
    _ = _ := by rw [show r+1=9+(L+1) by dsimp [r]; omega, pow_add]; ring
  have big : n<y := by
    by_contra! fail
    exact (not_lt_of_ge (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) (L+1))
      (show y+1≤n+1 by omega))) hlo
  have price (t : ℕ) (ht : t ≤ i) (a : ℕ) (ha : a<n) (hfive : a%12=5)
      (b : ℕ) (tie : (collatzStep^[t]) n=(collatzStep^[b]) a) : L+10≤oddMoves a b := by
    by_cases earlyTime : t≤3+2*(s+L)
    · exact before_last run (by omega) tern earlyTime ha hfive tie
    have atTop : (collatzStep^[3+2*(s+L)+1]) (5+108*q) = 2^J*y := by
      have atZ : (collatzStep^[2*(s+L)]) (4+81*q)=z := by
        simpa [List.sum_replicate_nat, Nat.two_mul] using run.ordinary
      rw [Function.iterate_succ_apply', Nat.add_comm 3, Function.iterate_add_apply,
        Handoff.three_after_seven, atZ]
      simpa [collatzStep,Nat.even_iff,run.end_odd] using cut
    obtain ⟨b',endVisit,price⟩ := tail_free atTop (by omega) ht tie
    obtain ⟨v,_,_,he⟩ := charge
    have div : 3^(L+10) ∣ y+1 := ⟨2*v,by rw [he]; ring⟩
    rw [← price]
    exact charged_lower (by rw [hn]; unfold home; omega) ha hfive hy big endVisit div hlo
  refine ⟨k,hk,hn,big,hy,visit,?_,small_of_charge charge pay⟩
  intro t ht
  refine ⟨?_,price t ht⟩
  intro hit
  have impossible := price t ht 5 (by dsimp [n]; omega) (by decide) 5
    (hit.trans (by decide : 1=(collatzStep^[5]) 5))
  have h : oddMoves 5 5 = 1 := by decide
  omega

/-- A finite exact window rules out its start as the least failure. -/
theorem ExactWindow.not_least {C n i y : ℕ} (h : ExactWindow C n i y) :
    ¬LeastFailingReturn n := by
  obtain ⟨_,_,visit,_,p,hp,hfive,j,hj,_⟩ := h
  exact fun hf ↦ hf.no_smaller_meeting hp hfive ⟨i,j,visit.trans hj.symm⟩

/-- For every exact price C at least ten there is an entire arithmetic
progression sharing one observation horizon. Its first member can be made
arbitrarily large and can meet any specified positive orbit. The other
members share the price. No common component for them is asserted. -/
theorem exact_progression {C target : ℕ} (price : 10 ≤ C) (B : ℕ) (pos : 0 < target) :
    ∃ k₀ stride i : ℕ, k₀ ≥ B ∧ 0 < stride ∧ Meet (home k₀) target ∧
      ∀ t : ℕ, ∃ y, ExactWindow C (home (k₀+stride*t)) i y := by
  obtain ⟨L,rfl⟩ : ∃ L, C=L+10 := ⟨C-10,by omega⟩
  let J := exitHalvings L
  have hj : 0<J := by dsimp [J,exitHalvings]; omega
  obtain ⟨s,hs,low,high⟩ := balanced J hj
  let w := exitWord L s
  have hw : ∀ e ∈ w, 0<e := by
    intro e he
    simp [w,exitWord] at he
    change 0 < exitHalvings L at hj
    omega
  let M := 3^(5*L+51)
  let D := 2^(w.sum+1)
  obtain ⟨q,hq,hqd,ht,y,hword⟩ := Handoff.word_at_index pos w hw
    (5*L+51) 0 (2188+41472*B) (Nat.pow_pos (by decide : 0<3))
  have tern : M ∣ q := Nat.dvd_iff_mod_eq_zero.mpr hqd
  obtain ⟨k₀,hk₀,hbase,_⟩ := exact_of_word (by omega : 0<q) tern hs low high hword
  have comp : Meet (home k₀) target := by
    rw [← hbase]
    exact (show Meet (5+108*q) (4+81*q) from ⟨3,0,Handoff.three_after_seven q⟩).trans ht
  refine ⟨k₀,D*M,3+2*(s+L)+1+J,by omega,Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide : 0<3)),comp,?_⟩
  intro t
  let q' := q+41472*(D*M)*t
  have more : History 3 (4+81*q') w (y+2*3^w.length*(81*41472*M*t)) := by
    have lifted := hword.translate (by decide : 3%2=1) (81*41472*M*t)
    convert lifted using 1
    dsimp [q',D]
    ring
  have tern' : M ∣ q' := dvd_add tern (by
    refine ⟨41472*D*t, ?_⟩
    ring)
  have hq' : 0<q' := by dsimp [q']; omega
  obtain ⟨k,hk,hn,good⟩ := exact_of_word hq' tern' hs low high more
  have keq : k=k₀+D*M*t := by
    have : q'=2187+41472*(k₀+D*M*t) := by dsimp [q']; rw [hk₀]; ring
    omega
  rw [hn,keq] at good
  exact ⟨_,good⟩

end CollatzMarks.Reverse
