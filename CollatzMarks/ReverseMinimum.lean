import CollatzMarks.ReverseDepth

/-! Exact reverse costs for marked paths to the 236201 progression. -/

namespace CollatzMarks.Reverse

/-- When a path starts and ends at odd states, recording its marks gives
exactly one letter per odd update and one unit of mark sum per halving. -/
theorem history_of_visit {p z j : ℕ} (hp : p%2 = 1) (hz : z%2 = 1)
    (he : (collatzStep^[j]) p = z) :
    ∃ w, History 3 p w z ∧ w.length = oddMoves p j ∧ w.length+w.sum = j := by
  suffices aux : ∀ i b x : ℕ, x%2 = 1 → (collatzStep^[i]) p = 2^b*x →
      ∃ w, History 3 p w x ∧ w.length = oddMoves p i ∧ w.length+w.sum = i+b by
    exact aux j 0 z hz (by simpa using he)
  intro i
  induction i with
  | zero =>
    intro b x _ hx
    change p = 2^b*x at hx
    cases b with
    | zero =>
      have eq : p=x := by simpa using hx
      subst x
      exact ⟨[],.nil hp,rfl,rfl⟩
    | succ b =>
      rw [pow_succ',Nat.mul_assoc] at hx
      omega
  | succ i ih =>
    intro b x hodd hx
    let y := (collatzStep^[i]) p
    rw [Function.iterate_succ_apply'] at hx
    change collatzStep y = 2^b*x at hx
    change ∃ w, History 3 p w x ∧ w.length = oddMoves p i + oddUpdate y ∧ _
    by_cases ho : y%2=0
    · have hy : y = 2^(b+1)*x := by
        rw [pow_succ',Nat.mul_assoc,← hx]
        simp only [collatzStep,Nat.even_iff,ho,if_true]
        omega
      obtain ⟨w,h,hl,ht⟩ := ih (b+1) x hodd hy
      exact ⟨w,h,by simp [oddUpdate,ho,hl],by omega⟩
    · have hy : y%2=1 := by omega
      have hc : 3*y+1 = 2^b*x := by simpa [collatzStep,Nat.even_iff,ho] using hx
      have hb : 0<b := by
        by_contra! hb
        rw [show b=0 by omega,pow_zero,one_mul] at hc
        omega
      obtain ⟨w,h,hl,ht⟩ := ih 0 y hy (by simp [y])
      have next : History 3 y [b] x := .cons hy hb hc (.nil hodd)
      refine ⟨_,h.append next,by simp [hl,oddUpdate,ho],?_⟩
      simp only [List.length_append,List.length_cons,List.length_nil,List.sum_append,
        List.sum_cons,List.sum_nil]
      omega

theorem oddMoves_add (p j k : ℕ) : oddMoves p (j+k) =
    oddMoves p j + oddMoves ((collatzStep^[j]) p) k := by
  induction k with
  | zero => simp [oddMoves]
  | succ k ih =>
    rw [← Nat.add_assoc, oddMoves, ih, Nat.add_comm j k, Function.iterate_add_apply, Nat.add_assoc]
    rfl

theorem oddMoves_halves (k x : ℕ) : oddMoves (2^k*x) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ' 2 k,show k+1=1+k by omega,oddMoves_add]
    rw [Nat.mul_assoc]
    simp [oddMoves,oddUpdate,collatzStep,ih]

theorem history_cost {p z : ℕ} {w : List ℕ} (h : History 3 p w z) :
    oddMoves p (w.length+w.sum) = w.length := by
  induction h with
  | nil => rfl
  | @cons n m y k w hn hk hc ht ih =>
    have step : collatzStep n = 2^k*m := by simp [collatzStep,Nat.even_iff,hn,hc]
    have t : (collatzStep^[1+k]) n=m := by
      rw [Nat.add_comm,Function.iterate_succ_apply,step,halve_pow]
    have cost : oddMoves n (1+k)=1 := by
      rw [oddMoves_add,Function.iterate_one,step,oddMoves_halves]
      simp [oddMoves,oddUpdate,hn]
    rw [show (k::w).length+(k::w).sum=1+k+(w.length+w.sum) by
      simp only [List.length_cons,List.sum_cons]; omega]
    rw [oddMoves_add,cost,t,ih,List.length_cons,Nat.add_comm]

/-- A lower terminal representative factors through the very same cuts.
The lifted start differs by exactly the power of two spent in the word. -/
theorem lower_endpoint {p z y : ℕ} {w : List ℕ} (h : History 3 p w z)
    (hy : y%2=1) {v : ℕ} (he : z=y+3^w.length*v) :
    ∃ x, History 3 x w y ∧ p=x+2^w.sum*v := by
  induction h generalizing v with
  | nil => exact ⟨y,.nil hy,by simpa using he⟩
  | @cons n m z k w hn hk hc tail ih =>
    have hrest : z=y+3^w.length*(3*v) := by rw [he,List.length_cons,pow_succ];ring
    obtain ⟨u,hu,hm⟩ := ih hrest
    let d := 2^(k+w.sum)*v
    have hz : 3*n+1=2^k*u+3*d := by rw [hc,hm];dsimp [d];rw [pow_add];ring
    have hpos : 0 < 2^k*u := Nat.mul_pos (Nat.two_pow_pos _) (by have := hu.start_odd; omega)
    have hd : d ≤ n := by omega
    have hx : 3*(n-d)+1=2^k*u := by omega
    have even : 2 ∣ 2^k*u := (dvd_pow_self 2 hk.ne').trans (dvd_mul_right _ _)
    have ho : (n-d)%2=1 := by omega
    exact ⟨n-d,.cons ho hk hx hu,by rw [List.sum_cons]; exact (Nat.sub_add_cancel hd).symm⟩

/-- Bounding the affine offset only uses the positivity of the marks. -/
private theorem offset_bound {w : List ℕ} (hw : ∀ k ∈ w, 0 < k) :
    offset 3 w ≤ 2^w.sum * 2^w.length := by
  induction w with
  | nil => simp [offset]
  | cons k w ih =>
    obtain ⟨hk,ht⟩ := List.forall_mem_cons.mp hw
    have hw' : w.length ≤ w.sum := List.length_le_sum_of_one_le _ ht
    have h1 : 3^w.length ≤ 2^(k+w.sum)*2^w.length := calc
      _ ≤ 4^w.length := Nat.pow_le_pow_left (by decide) _
      _ = 2^w.length*2^w.length := by rw [← mul_pow];rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : 2^k*offset 3 w ≤ 2^(k+w.sum)*2^w.length := by
      rw [pow_add,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (ih ht)
    rw [offset,List.sum_cons,List.length_cons,pow_succ 2 w.length,← Nat.mul_assoc]
    omega

private theorem small_ratio {p n : ℕ} {w : List ℕ} (h : History 3 p w n)
    (hmin : 236201 ≤ n) (hl : p<n) (hk : w.length ≤ 14) :
    9 * 2^w.sum < 10 * 3^w.length := by
  have off := offset_bound h.cuts_positive
  have small : 10*2^w.length < n :=
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by decide : 0<2) hk)).trans_lt
      ((by decide : 10*2^14 < 236201).trans_le hmin)
  have po : 10*offset 3 w < 2^w.sum*n := calc
    _ ≤ 10*(2^w.sum*2^w.length) := Nat.mul_le_mul_left _ off
    _ = 2^w.sum*(10*2^w.length) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos _)
  have hp := Nat.mul_lt_mul_of_pos_left hl (Nat.pow_pos (by decide : 0<3) (n:=w.length))
  have eq : 2^w.sum*n=3^w.length*p+offset 3 w := h.affine
  apply Nat.lt_of_mul_lt_mul_right (a:=n)
  rw [Nat.mul_assoc, Nat.mul_assoc 10]
  omega

/-- The last seven odd updates can be projected to the small target 5.
With at most 14 halvings, only the odd start 33 is possible. -/
private theorem seven_to_five {x : ℕ} {w : List ℕ} (h : History 3 x w 5)
    (h7 : w.length=7) (hh : w.sum ≤ 14) : w.sum=14 ∧ x=33 := by
  have he := h.affine
  rw [numerator,h7] at he
  have hb : 2^w.sum*5 ≤ 2^14*5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hh)
  have hx : x < 38 := by omega
  have table : ∀ a : Fin 38, ∀ t : Fin 22,
      oddMoves a.val t.val = 7 → (collatzStep^[t.val]) a.val = 5 →
      t.val = 21 ∧ a.val = 33 := by decide +kernel
  have hc := history_cost h
  have ok := table ⟨x,hx⟩ ⟨w.length+w.sum,by omega⟩ (hc.trans h7) h.ordinary
  change w.length+w.sum=21 ∧ x=33 at ok
  omega

/-- A checkpoint has to spend at least two halvings on its first update. -/
theorem leading_two {p n k : ℕ} {w : List ℕ}
    (h : History 3 p (k::w) n) (hp : p%12=5) : 2 ≤ k := by
  cases h with
  | cons _ hk he tail =>
    have ho := tail.start_odd
    by_contra! hsmall
    rw [show k=1 by omega,pow_one] at he
    omega

/-- Removing a multiple of 3 to the word length preserves the whole
word and strict comparison. Two initial halvings preserve the class modulo four. -/
theorem project_four {p n y v : ℕ} {w : List ℕ} (h : History 3 p w n)
    (hp : p%12=5) (hl : p<n) (hy : y%2=1) (he : n=y+3^w.length*v) :
    ∃ x < y, x%4=1 ∧ History 3 x w y ∧ p=x+2^w.sum*v := by
  have hsum : 2 ≤ w.sum := by
    cases w with
    | nil =>
      cases h
      exact False.elim (lt_irrefl _ hl)
    | cons a u =>
      have := leading_two h hp
      rw [List.sum_cons]
      omega
  obtain ⟨x,hx,eq⟩ := lower_endpoint h (by omega : y%2=1) he
  have hfour : 4 ∣ 2^w.sum := pow_dvd_pow 2 hsum
  have hd : 4 ∣ 2^w.sum*v := hfour.trans (dvd_mul_right _ _)
  refine ⟨x,?_,by omega,hx,eq⟩
  by_contra! hxy
  have hscale : 3^w.length ≤ 2^w.sum := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<y)
    exact (Nat.mul_le_mul_left _ hxy).trans ((Nat.le_add_right _ _).trans_eq hx.affine.symm)
  apply hl.not_ge
  rw [he,eq]
  exact Nat.add_le_add hxy (Nat.mul_le_mul_right _ hscale)

/-- If a smaller checkpoint feeds a lifted endpoint and the excess contains
one more factor of three than the odd cost, project the path back down.
The resulting ancestor is still a checkpoint and still strictly smaller. -/
theorem project_smaller {p n y v : ℕ} {w : List ℕ} (h : History 3 p w n)
    (hp : p%12=5) (hl : p<n) (hy : y%12=5)
    (he : n=y+3^w.length*v) (hv : 3 ∣ v) :
    ∃ x < y, x%12=5 ∧ History 3 x w y := by
  obtain ⟨x,hlt,h4,hx,eq⟩ := project_four h hp hl (by omega) he
  have hd : 3 ∣ 2^w.sum*v := hv.trans (dvd_mul_left _ _)
  exact ⟨x,hlt,by omega,hx⟩

/-- Six odd updates leave an extra ternary digit at the checkpoint 5. -/
private theorem six_insufficient {p n v : ℕ} {w : List ℕ} (h : History 3 p w n)
    (he : n=5+3^7*v) (hp : p%12=5) (hlen : w.length ≤ 6) : n ≤ p := by
  by_contra! hl
  let t := 3^(7-w.length)*v
  have factor : n=5+3^w.length*t := by
    dsimp [t]; rw [← Nat.mul_assoc,← pow_add,Nat.add_sub_of_le (by omega),he]
  have hd : 3 ∣ t := (dvd_pow_self 3 (by omega : 7-w.length ≠ 0)).trans (dvd_mul_right _ v)
  obtain ⟨x,hlt,h5,_⟩ := project_smaller h hp hl (by decide : 5%12=5) factor hd
  omega

private theorem ones_of_exact_sum {w : List ℕ}
    (hp : ∀ k ∈ w, 0 < k) (he : w.sum=w.length) : w=List.replicate w.length 1 := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    obtain ⟨hk,ht⟩ := List.forall_mem_cons.mp hp
    have := List.length_le_sum_of_one_le _ ht
    rw [List.length_cons,List.sum_cons] at he
    rw [List.length_cons,List.replicate_succ,show k=1 by omega]
    exact congrArg (1 :: ·) (ih ht (by omega))

/-- Only the leading mark has room for an extra halving. -/
private theorem leading_block {p z : ℕ} {w : List ℕ} (h : History 3 p w z)
    (hp : p%12=5) (hw : w.length=7) (hs : w.sum=8) :
    History 3 p (2 :: List.replicate 6 1) z := by
  cases w with
  | nil => contradiction
  | cons k w =>
    have h2 := leading_two h hp
    have hp' := (List.forall_mem_cons.mp h.cuts_positive).2
    have := List.length_le_sum_of_one_le _ hp'
    rw [List.length_cons] at hw
    rw [List.sum_cons] at hs
    have hlist : w=List.replicate 6 1 :=
      (ones_of_exact_sum hp' (by omega)).trans (by rw [show w.length=6 by omega])
    rwa [show k=2 by omega,hlist] at h

/-- If at most fourteen odd updates suffice, both halves of the path
are forced. The last seven project to 33, the first seven use [2,1,1,1,1,1,1]. -/
private theorem forced_split {n v p : ℕ} {w : List ℕ} (h : History 3 p w n)
    (hmin : 236201 ≤ n) (he : n=5+3^7*v) (hp : p%12=5) (hl : p<n) (hk : w.length ≤ 14) :
    w.length=14 ∧ w.sum=22 ∧
      History 3 p (2 :: List.replicate 6 1) (33+2^14*v) := by
  have h7 : 7 ≤ w.length := by
    by_contra! hshort
    exact hl.not_ge (six_insufficient h he hp (by omega))
  let u := w.take (w.length-7)
  let t := w.drop (w.length-7)
  have hw : u++t=w := List.take_append_drop _ _
  have ht : t.length=7 := by dsimp [t]; rw [List.length_drop];omega
  obtain ⟨z,h1,h2⟩ := history_append_iff.mp (show History 3 p (u++t) n from hw.symm ▸ h)
  have length : u.length+7=w.length := by rw [← ht,← List.length_append,hw]
  have sum : u.sum+t.sum=w.sum := by rw [← List.sum_append,hw]
  obtain ⟨x,hx,hz⟩ := lower_endpoint h2 (by decide : 5%2=1)
    (show n=5+3^t.length*v by rw [ht];exact he)
  have lower : 14 ≤ t.sum := by
    by_contra! hsmall
    exact hsmall.ne (seven_to_five hx ht hsmall.le).1
  have ratio := small_ratio h hmin hl hk
  have bound : w.sum ≤ 22 := by
    by_contra! hb
    have ha := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 23 ≤ w.sum)
    have hb' := Nat.pow_le_pow_right (by decide : 0<3) hk
    omega
  have more : u.length+1 ≤ u.sum := by
    cases hu : u with
    | nil =>
      have hu0 : u.length=0 := by rw [hu]; rfl
      have hk7 : w.length=7 := by omega
      have hf := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 14 ≤ w.sum)
      rw [hk7] at ratio
      omega
    | cons k us =>
      rw [hu] at h1
      have hstart := leading_two h1 hp
      have := List.length_le_sum_of_one_le _ (List.forall_mem_cons.mp h1.cuts_positive).2
      rw [List.length_cons,List.sum_cons]
      omega
  have exactly : w.length=14 := by
    by_contra! hnot
    have tab : ∀ i : Fin 14, 10*3^i.val ≤ 9*2^(i.val+8) := by decide +kernel
    have small : 10*3^w.length ≤ 9*2^(w.length+8) := tab ⟨_,by omega⟩
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) (by omega : w.length+8 ≤ w.sum)
    omega
  obtain ⟨hs,h33⟩ := seven_to_five hx ht (by omega)
  rw [hs,h33] at hz
  exact ⟨exactly,by omega,hz ▸ leading_block h1 hp (by omega) (by omega)⟩

/-- Above the threshold, even the least possible fourteen-odd word
fixes the quotient modulo 6561. -/
private theorem forced_residue {k p : ℕ} (hp : p%12=5)
    (h : History 3 p (2 :: List.replicate 6 1) (33+2^14*(108+2048*k))) :
    k % 6561 = 3160 := by
  obtain ⟨s,hs⟩ : ∃ s, p = 5+12*s := ⟨p/12,by omega⟩
  have bal := h.refill_balance
  have he : 452993536 + 8589934592*k = 14580 + 26244*s := calc
    _ = 2^(2+6)*(33+2^14*(108+2048*k)+1) := by ring
    _ = _ := by rw [bal,hs]; ring
  have hm : 452993536+8589934592*k ≡ 14580 [MOD 6561] := by
    rw [he,show 26244*s=6561*(4*s) by ring]
    exact Nat.add_mul_mod_self_left _ _ _
  have hind : 8589934592*k ≡ 8589934592*3160 [MOD 6561] :=
    Nat.ModEq.add_left_cancel' 452993536
      (hm.trans (by decide : 14580 ≡ 452993536+8589934592*3160 [MOD 6561]))
  exact Nat.ModEq.cancel_left_of_coprime
    (by decide : Nat.Coprime 6561 8589934592) hind

/-- A direct visit by a smaller checkpoint using at most fourteen odd
updates must have exactly fourteen odd updates, 22 halvings and this residue. -/
theorem direct_at_most_fourteen {p k j : ℕ}
    (hp : p%12=5) (hl : p<236201+4478976*k)
    (he : (collatzStep^[j]) p=236201+4478976*k) (hk : oddMoves p j ≤ 14) :
    oddMoves p j = 14 ∧ j = 36 ∧ k%6561=3160 := by
  obtain ⟨w,hw,hcount,htime⟩ := history_of_visit (by omega) (by omega) he
  obtain ⟨h14,h22,h⟩ := forced_split hw (by omega)
    (show 236201+4478976*k=5+3^7*(108+2048*k) by ring) hp hl (hcount.trans_le hk)
  exact ⟨by omega, by omega, forced_residue hp h⟩


/-- Every lift of the first feasible quotient has a concrete smaller
checkpoint ancestor. The word is read in the forward direction. -/
theorem direct_family (t : ℕ) :
    let p := 12411818153 + 25769803776*t
    let n := 236201+4478976*(3160+6561*t)
    p%12=5 ∧ p<n ∧ (collatzStep^[36]) p=n ∧ oddMoves p 36=14 := by
  let w : List ℕ := [2,1,1,1,1,1,1,2,2,1,3,1,2,3]
  have seed : History 3 12411818153 w 14153800361 := replay_iff.mp (by decide +kernel)
  have hlen : w.length=14 := by decide
  have hsum : w.sum=22 := by decide
  have horig := seed.translate (by decide) (3072*t)
  simp only [hlen, hsum, Nat.reduceAdd, Nat.reducePow, Nat.reduceMul] at horig
  have hstart : 12411818153+8388608*(3072*t) = 12411818153+25769803776*t := by ring
  have hend : 14153800361+9565938*(3072*t) = 236201+4478976*(3160+6561*t) := by ring
  rw [hstart,hend] at horig
  have count := history_cost horig
  have visit := horig.ordinary
  rw [hlen,hsum] at count visit
  dsimp only
  refine ⟨?_,?_,visit,count⟩
  · rw [show 12411818153+25769803776*t=5+12*(1034318179+2147483648*t) by ring,
      Nat.add_mul_mod_self_left]
  · clear count visit horig
    omega

/-- Exact classification across the whole home for every reverse budget
through fourteen odd updates. The time j has no independent bound. -/
theorem direct_iff (k : ℕ) :
    (∃ p < 236201+4478976*k, p%12=5 ∧ ∃ j : ℕ,
      (collatzStep^[j]) p=236201+4478976*k ∧ oddMoves p j ≤ 14) ↔ k%6561=3160 := by
  constructor
  · rintro ⟨p,hl,hp,j,he,hk⟩
    exact (direct_at_most_fourteen hp hl he hk).2.2
  · intro h
    have hk : k=3160+6561*(k/6561) := by
      have he := Nat.mod_add_div k 6561
      rw [h] at he
      exact he.symm
    obtain ⟨t,ht⟩ : ∃ t, k=3160+6561*t := ⟨_,hk⟩
    subst k
    obtain ⟨hp,hl,he,hc⟩ := direct_family t
    exact ⟨_,hl,hp,36,he,hc.le⟩

end CollatzMarks.Reverse
