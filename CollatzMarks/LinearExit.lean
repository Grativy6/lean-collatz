import CollatzMarks.MovingWindow
import CollatzMarks.RisingPrice

/-! Exact minimum companion costs with a linear time bound.

This uses the second room's affine tail identity and a choice of marks
that may retain either nonzero residue until the last lift. -/

namespace CollatzMarks.Reverse.LinearExit

open private balanced small_of_charge tail_free budget_growth weight_le
  from CollatzMarks.MovingWindow

/-- The parameter m records 2^K (y+1) = 3^C (z+m) for each suffix.
All marks are at least two, so the last seven-cut shields the earlier states. -/
inductive Tail : List ℕ → ℕ → Prop where
  | last : Tail [7] 43
  | prepend {w : List ℕ} {m a k : ℕ} (rest : Tail w m) (lo : 2 ≤ k) (hi : k ≤ 7)
      (eq : 3*a = 2^k*m+1) (unit : a%3≠0) : Tail (k::w) a

variable {w : List ℕ} {m z y : ℕ}

theorem Tail.unit (t : Tail w m) : m%3≠0 := by
  cases t with
  | last => decide
  | prepend _ _ _ _ unit => exact unit

theorem Tail.lower (t : Tail w m) : 2*w.length+5 ≤ w.sum := by
  induction t with
  | last => decide
  | prepend _ _ _ _ _ ih => rw [List.length_cons,List.sum_cons]; omega

theorem Tail.positive (t : Tail w m) : ∀ k ∈ w, 0 < k := by
  induction t with
  | last => simp
  | prepend _ low _ _ _ ih => exact List.forall_mem_cons.mpr ⟨by omega,ih⟩

/-- Retaining residue one may require one extra halving at the next lift.
The potential charges that halving when the residue first occurs. -/
def fee (m : ℕ) : ℕ := if m%3=1 then 1 else 0

def cheap (m : ℕ) : ℕ :=
  match m%9 with
  | 1 => 5
  | 2 => 4
  | 4 | 7 => 3
  | _ => 2

def finish (m : ℕ) : ℕ :=
  match m%9 with
  | 1 => 5
  | 2 => 4
  | 4 => 3
  | 5 => 6
  | 7 => 7
  | _ => 2

def extend (k m : ℕ) : ℕ := (2^k*m+1)/3

private theorem digit_table (hn : m%3 ≠ 0) :
    (2 ≤ cheap m ∧ cheap m ≤ 7 ∧
      3*extend (cheap m) m = 2^(cheap m)*m+1 ∧ extend (cheap m) m % 3 ≠ 0 ∧
      cheap m + fee (extend (cheap m) m) ≤ 4+fee m) ∧
    (2 ≤ finish m ∧ finish m ≤ 7 ∧
      3*extend (finish m) m = 2^(finish m)*m+1 ∧ extend (finish m) m % 3 = 2 ∧
      finish m ≤ 6+fee m) := by
  have h : m%9=1 ∨ m%9=2 ∨ m%9=4 ∨ m%9=5 ∨ m%9=7 ∨ m%9=8 := by omega
  rcases h with h|h|h|h|h|h <;>
    simp [cheap,finish,h,extend,fee] <;> split_ifs <;> omega

/-- Read the marks from right to left, starting with the two seven-cuts. -/
def freeTail : ℕ → List ℕ × ℕ
  | 0 => ([7,7],1835)
  | r+1 =>
    let t := freeTail r
    (cheap t.2 :: t.1, extend (cheap t.2) t.2)

theorem free_spec (r : ℕ) :
    Tail (freeTail r).1 (freeTail r).2 ∧ (freeTail r).1.length=r+2 := by
  induction r with
  | zero => exact ⟨.prepend .last (by decide) (by decide) (by decide) (by decide),rfl⟩
  | succ r ih =>
    obtain ⟨t,len⟩ := ih
    obtain ⟨lo,hi,eq,unit,_⟩ := (digit_table t.unit).1
    rw [freeTail]
    exact ⟨.prepend t lo hi eq unit,by simp [len]⟩

private theorem free_budget (L : ℕ) :
    (freeTail (L+7)).1.sum + fee (freeTail (L+7)).2 ≤ 31+4*L := by
  induction L with
  | zero => decide +kernel
  | succ L ih =>
    have step := (digit_table (free_spec (L+7)).1.unit).1.2.2.2.2
    rw [show L+1+7=L+7+1 by omega,freeTail]
    simp only [List.sum_cons]
    omega

/-- L parametrizes the price C = L+10. -/
def buildTail (L : ℕ) : List ℕ × ℕ :=
  let t := freeTail (L+7)
  (finish t.2 :: t.1, extend (finish t.2) t.2)

theorem buildTail_spec (L : ℕ) :
    let t := buildTail L
    Tail t.1 t.2 ∧ t.1.length=L+10 ∧ t.2%3=2 ∧ t.1.sum+3 ≤ 4*(L+10) := by
  obtain ⟨t,len⟩ := free_spec (L+7)
  obtain ⟨lo,hi,eq,two,cost⟩ := (digit_table t.unit).2
  have cap := free_budget L
  dsimp only [buildTail]
  exact ⟨.prepend t lo hi eq (by omega),by rw [List.length_cons,len],two,
    by rw [List.sum_cons]; omega⟩

/-- A single bound controls the affine correction for every constructed suffix. -/
theorem Tail.correction (t : Tail w m) :
    3^w.length*(m+1) ≤ 2*2^w.sum := by
  induction t with
  | last => decide
  | @prepend w m a k _ lo _ eq _ ih =>
    have hk : 4 ≤ 2^k := Nat.pow_le_pow_right (n:=2) (by decide) (show 2 ≤ k by omega)
    rw [List.length_cons,List.sum_cons,pow_succ,pow_add]
    calc _ = 3^w.length*(3*a+3) := by ring
      _ ≤ 3^w.length*(2^k*(m+1)) := by
        apply Nat.mul_le_mul_left
        rw [Nat.mul_succ]
        omega
      _ = 2^k*(3^w.length*(m+1)) := by ring
      _ ≤ 2^k*(2*2^w.sum) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem Tail.balance (t : Tail w m) (h : History 3 z w y) :
    2^w.sum*(y+1) = 3^w.length*(z+m) := by
  induction t generalizing z with
  | last =>
    cases h with
    | cons _ _ e tail =>
      cases tail
      norm_num at e ⊢
      omega
  | @prepend w m a k _ _ _ eq _ ih =>
    cases h with
    | @cons _ b _ _ _ _ _ cut rest =>
      rw [List.sum_cons,List.length_cons,pow_add,Nat.mul_assoc,ih rest,pow_succ]
      have step : 2^k*(b+m)=3*(z+a) := by rw [Nat.mul_add, ← cut]; omega
      rw [Nat.mul_left_comm,step,Nat.mul_assoc]

/-- The last mark provides a height barrier for every earlier odd state in the suffix. -/
theorem Tail.high (t : Tail w m) (h : History 3 z w y) : 128*y ≤ 3*z+1 := by
  induction t generalizing z with
  | last =>
    cases h with
    | cons _ _ e tail =>
      cases tail
      norm_num at e
      omega
  | @prepend w m a k _ lo _ _ _ ih =>
    cases h with
    | @cons _ b _ _ _ _ _ cut rest =>
      have hb := rest.start_odd
      have hk : 4 ≤ 2^k := Nat.pow_le_pow_right (n:=2) (by decide) (show 2 ≤ k by omega)
      have := Nat.mul_le_mul_right b hk
      have := ih rest
      omega

/-- Pick the number s+L of rising one-cuts. The integral inequalities
3^5 ≤ 2^8 and 2^11 ≤ 3^7 bound the ordinary clock without logarithms. -/
theorem choose_rise {L K : ℕ} (minimum : 2*(L+10)+5 ≤ K)
    (maximum : K+3 ≤ 4*(L+10)) :
    ∃ s, 8 ≤ s+L ∧
      2*2^(s+K) ≤ 3^(s+(L+10)) ∧ 3^(s+(L+10)) < 3*2^(s+K) ∧
      2*(3+2*(s+L)+(L+10)+K)+50 < 31*(L+10) := by
  let J := K+1-(L+10)
  have hJ : 0 < J := by dsimp [J]; omega
  obtain ⟨a,_,low,high⟩ := balanced J hJ
  have la : 5*(a+J+1) ≤ 8*(a+1) := by
    have h : 2^(5*(a+J+1)) ≤ 2^(8*(a+1)) := calc
      _ = (2*2^(a+J))^5 := by rw [Nat.mul_comm 5,pow_mul,pow_succ' 2 (a+J)]
      _ ≤ (3^(a+1))^5 := Nat.pow_le_pow_left low _
      _ = (3^5)^(a+1) := by rw [← pow_mul,Nat.mul_comm (a+1),pow_mul]
      _ ≤ (2^8)^(a+1) := Nat.pow_le_pow_left (by decide) _
      _ = _ := (pow_mul _ _ _).symm
    by_contra! hf
    exact (not_lt_of_ge h) (Nat.pow_lt_pow_right (by decide) hf)
  have ua : 11*a < 7*(a+J) := by
    have hh : 3^a < 2^(a+J) := by
      rw [pow_succ' 3 a] at high
      exact Nat.lt_of_mul_lt_mul_left high
    have h : 2^(11*a) < 2^(7*(a+J)) := calc
      _ = (2^11)^a := pow_mul _ _ _
      _ ≤ (3^7)^a := Nat.pow_le_pow_left (by decide) _
      _ = (3^a)^7 := by rw [← pow_mul,Nat.mul_comm 7,pow_mul]
      _ < (2^(a+J))^7 := Nat.pow_lt_pow_left hh (by decide)
      _ = _ := by rw [← pow_mul,Nat.mul_comm (a+J)]
    by_contra! hf
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) hf)) h
  have hj : J+(L+10)=K+1 := by dsimp [J]; omega
  let s := a-(L+9)
  have sa : a+1=s+(L+10) := by dsimp [s]; omega
  have sk : a+J=s+K := by omega
  rw [sa,sk] at low high
  exact ⟨s,by omega,low,high,by omega⟩

/-- One shifted ternary unit remains after exactly w.length factors of three. -/
theorem Tail.charge (t : Tail w m) (hm : m%3=2) (h : History 3 z w y) (hz : 3 ∣ z+1) :
    ∃ u : ℕ, 0<u ∧ ¬3∣u ∧ y+1=2*3^w.length*u := by
  have eq := t.balance h
  have cop : (3^w.length).Coprime (2^w.sum) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  obtain ⟨b,hb⟩ := cop.dvd_of_dvd_mul_left (show 3^w.length ∣ 2^w.sum*(y+1) from ⟨_,eq⟩)
  have oddPow : 3^w.length%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  have even : b%2=0 := by
    have hy := h.end_odd
    have e := congrArg (·%2) hb
    change (y+1)%2 = (3^w.length*b)%2 at e
    rw [Nat.mul_mod,oddPow,Nat.one_mul,Nat.mod_mod] at e
    omega
  have unit : ¬3 ∣ b := by
    intro div
    have prod : 2^w.sum*b=z+m := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3) : 0<3^w.length)
      rw [Nat.mul_left_comm,←hb,eq]
    have : 3 ∣ z+m := prod ▸ div.trans (dvd_mul_left _ _)
    omega
  obtain ⟨u,hu⟩ := Nat.dvd_iff_mod_eq_zero.mpr even
  refine ⟨u,by omega,fun d ↦ unit (hu ▸ d.trans (dvd_mul_left _ _)),?_⟩
  rw [hb,hu]
  ring

/-- Any meeting after the rise extends without a new odd update to the end
of its halving block. The odd endpoint there is either y or still very high. -/
private theorem Tail.carry {n U t p j : ℕ} (suffix : Tail w m) (h : History 3 z w y)
    (start : (collatzStep^[U]) n=z) (after : U<t) (upto : t ≤ U+w.length+w.sum)
    (tie : (collatzStep^[t]) n=(collatzStep^[j]) p) :
    ∃ b j', (collatzStep^[j']) p=b ∧ oddMoves p j'=oddMoves p j ∧
      (b=y ∨ (b%2=1 ∧ 128*y ≤ 3*b+1)) := by
  induction suffix generalizing U z with
  | last =>
    cases h with
    | cons ho _ cut last =>
      cases last
      have top : (collatzStep^[U+1]) n = 2^7*y := by
        rw [Function.iterate_succ_apply',start]
        simpa [collatzStep,Nat.even_iff,ho] using cut
      obtain ⟨j',hit,cost⟩ := tail_free top after (by simpa using upto) tie
      exact ⟨y,j',hit,cost,Or.inl rfl⟩
  | @prepend w m a k rest _ _ _ _ ih =>
    cases h with
    | @cons _ b _ _ _ ho _ cut tail =>
      have top : (collatzStep^[U+1]) n = 2^k*b := by
        rw [Function.iterate_succ_apply',start]
        simpa [collatzStep,Nat.even_iff,ho] using cut
      by_cases hit : t ≤ U+1+k
      · obtain ⟨j',visit,cost⟩ := tail_free top after hit tie
        exact ⟨b,j',visit,cost,Or.inr ⟨tail.start_odd,rest.high tail⟩⟩
      have next : (collatzStep^[U+1+k]) n=b := by
        rw [Nat.add_comm (U+1),Function.iterate_add_apply,top,halve_pow]
      rw [List.length_cons,List.sum_cons] at upto
      exact ih tail next (by omega) (by omega)

/-- The only correction to the leading rise factor is controlled by m. -/
private theorem band {s L q : ℕ} (hq : 0 < q)
    (suffix : Tail w m) (length : w.length=L+10)
    (run : History 3 (4+81*q) (List.replicate (s+L) 1) z)
    (h : History 3 z w y)
    (low : 2*2^(s+w.sum) ≤ 3^(s+(L+10)))
    (high : 3^(s+(L+10)) < 3*2^(s+w.sum)) :
    3^(L+1)*((5+108*q)+1) < 2^(L+1)*(y+1) ∧
    2^L*(y+1) ≤ 3^(L+1)*(5+108*q) := by
  let D := 2^(s+w.sum)
  let x := 4+81*q
  let n := 5+108*q
  have hD : 0<D := Nat.two_pow_pos _
  have eq : D*(2^L*(y+1)) = 3^(s+(L+10))*(3^L*(x+1)) +
      2^(s+L)*(3^w.length*(m-1)) := by
    have hm := suffix.unit
    calc D*(2^L*(y+1)) = 2^(s+L)*(2^w.sum*(y+1)) := by
            dsimp [D]
            rw [pow_add,pow_add]
            ring
      _ = 3^w.length*(2^(s+L)*(z+1)) + 2^(s+L)*(3^w.length*(m-1)) := by
            rw [suffix.balance h,show z+m=(z+1)+(m-1) by omega]
            ring
      _ = _ := by
            rw [run.ones_balance,length]
            dsimp [x]
            rw [pow_add 3 s L,pow_add 3 s (L+10)]
            ring
  have err : 2^(s+L)*(3^w.length*(m-1)) ≤ 2*(D*2^L) := calc
    _ ≤ 2^(s+L)*(3^w.length*(m+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ ≤ 2^(s+L)*(2*2^w.sum) := Nat.mul_le_mul_left _ suffix.correction
    _ = _ := by dsimp [D]; rw [pow_add,pow_add]; ring
  have lo : D*(3^(L+1)*(n+1)) < D*(2^(L+1)*(y+1)) := calc
    _ = D*(3^L*(3*(n+1))) := by rw [pow_succ]; ring
    _ < D*(3^L*(4*(x+1))) :=
      Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_left (by dsimp [x,n];omega) (Nat.pow_pos (by decide : 0<3))) hD
    _ = 2*((2*D)*(3^L*(x+1))) := by ring
    _ ≤ 2*(3^(s+(L+10))*(3^L*(x+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ low)
    _ ≤ _ := by
      rw [show D*(2^(L+1)*(y+1))=2*(D*(2^L*(y+1))) by rw [pow_succ]; ring,eq]
      omega
  have up : D*(2^L*(y+1)) ≤ D*(3^(L+1)*n) := calc
    _ ≤ (3*D)*(3^L*(x+1))+2*(D*2^L) := by
      rw [eq]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ high.le) err
    _ ≤ (3*D)*(3^L*(x+1))+2*(D*3^L) :=
      Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))) _
    _ = D*(3^L*(3*(x+1)+2)) := by ring
    _ ≤ _ := by
      rw [pow_succ]
      have e : 3*(x+1)+2 ≤ 3*n := by dsimp [x,n]; omega
      simpa only [Nat.mul_assoc,Nat.mul_comm 3 n] using
        Nat.mul_le_mul_left D (Nat.mul_le_mul_left (3^L) e)
  exact ⟨Nat.lt_of_mul_lt_mul_left lo,Nat.le_of_mul_le_mul_left up hD⟩

/-- An arrival at an intermediate odd state can already be ruled out by height. -/
private theorem too_high {L n b p j y : ℕ} (hp : p<n)
    (arrive : (collatzStep^[j]) p = b) (hb : b%2=1)
    (large : 128*y ≤ 3*b+1) (big : 2 ≤ y)
    (high : 3^(L+1)*(n+1) < 2^(L+1)*(y+1)) : L+10 ≤ oddMoves p j := by
  by_contra! cheap
  have up := budget_growth (by omega : oddMoves p j ≤ L+9)
  rw [arrive,show weight b=b+1 by simp [weight,hb]] at up
  have scale : 6561*(y+1) ≤ 256*(b+1) := by omega
  have impossible : 3^(L+9)*(n+1) < 2^(L+9)*(b+1) := calc
    _ = 6561*(3^(L+1)*(n+1)) := by
      rw [show L+9=L+1+8 by omega,pow_add 3 (L+1)]
      ring
    _ < 6561*(2^(L+1)*(y+1)) := Nat.mul_lt_mul_of_pos_left high (by decide)
    _ = 2^(L+1)*(6561*(y+1)) := by ring
    _ ≤ 2^(L+1)*(256*(b+1)) := Nat.mul_le_mul_left _ scale
    _ = _ := by rw [show L+9=L+1+8 by omega,pow_add 2 (L+1)]; ring
  have hle : weight p ≤ n+1 := (weight_le p).trans (by omega)
  exact (not_lt_of_ge (up.trans (Nat.mul_le_mul_left _ hle))) impossible

def word (L s : ℕ) (w : List ℕ) := List.replicate (s+L) 1 ++ w

def horizon (L s : ℕ) (w : List ℕ) := 3+2*(s+L)+w.length+w.sum

/-- A particular realization earns the same exact window as the integrated construction. -/
theorem exact_linear {L s q : ℕ} (hq : 0 < q) (tern : 3^(L+4) ∣ q)
    (suffix : Tail w m) (unit : m%3=2) (length : w.length=L+10) (long : 8 ≤ s+L)
    (low : 2*2^(s+w.sum) ≤ 3^(s+(L+10)))
    (high : 3^(s+(L+10)) < 3*2^(s+w.sum))
    (hw : History 3 (4+81*q) (word L s w) y) :
    ∃ k, q=2187+41472*k ∧ 5+108*q=home k ∧
      ExactWindow (L+10) (5+108*q) (horizon L s w) y := by
  let R := s+L
  let U := 3+2*R
  let n := 5+108*q
  obtain ⟨z,run,finish⟩ := history_append_iff.mp
    (show History 3 (4+81*q) (List.replicate R 1 ++ w) y from hw)
  have hy := hw.end_odd
  obtain ⟨v,_,hx,hz⟩ := run.ones_parameters
  have bin : 512 ∣ 5+81*q :=
    (pow_dvd_pow 2 (show 9≤R+1 by dsimp [R]; omega)).trans ⟨v,by omega⟩
  have addr := Handoff.address_of_powers bin
    ((pow_dvd_pow 3 (show 4≤L+4 by omega)).trans tern)
  let k := n/4478976
  have hn : n=home k := by unfold home k n; omega
  have hk : q=2187+41472*k := by unfold n home at hn; omega
  have start : (collatzStep^[U]) n=z := by
    dsimp only [U,n]
    rw [Nat.add_comm 3,Function.iterate_add_apply,Handoff.three_after_seven]
    simpa [List.sum_replicate_nat,Nat.two_mul] using run.ordinary
  have visit : (collatzStep^[horizon L s w]) n=y := by
    rw [show horizon L s w=w.length+w.sum+U by dsimp [horizon,U,R];omega,
      Function.iterate_add_apply,start]
    exact finish.ordinary
  have shifted : 3 ∣ z+1 := by
    rw [hz]
    have div : 3 ∣ 3^R := dvd_pow_self 3 (show R ≠ 0 by dsimp [R]; omega)
    exact (div.trans (dvd_mul_left _ 2)).trans (dvd_mul_right _ _)
  have charge := suffix.charge unit finish shifted
  rw [length] at charge
  obtain ⟨hlo,hup⟩ := band hq suffix length run finish low high
  have pay : 32*2^(L+9)*(y+1) ≤ 3^(L+9+1)*n := calc
    _ = (32*2^9)*(2^L*(y+1)) := by rw [pow_add]; ring
    _ ≤ 3^9*(3^(L+1)*n) := Nat.mul_le_mul (by decide) hup
    _ = _ := by rw [show L+9+1=9+(L+1) by omega,pow_add 3 9]; ring
  have big : n<y := by
    by_contra! fail
    exact (not_lt_of_ge (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) (L+1))
      (show y+1≤n+1 by omega))) hlo
  have price (t : ℕ) (ht : t ≤ horizon L s w) (p : ℕ) (hp : p<n) (hf : p%12=5)
      (j : ℕ) (tie : (collatzStep^[t]) n=(collatzStep^[j]) p) : L+10 ≤ oddMoves p j := by
    by_cases rise : t ≤ U
    · have key := price_through_rise tern run rise hp hf tie
      omega
    obtain ⟨b,j',arrive,cost,final | ⟨hb,large⟩⟩ :=
      suffix.carry finish start (by omega) ht tie
    · rw [final] at arrive
      obtain ⟨u,_,_,he⟩ := charge
      have div : 3^(L+10) ∣ y+1 := ⟨2*u,by rw [he];ring⟩
      rw [←cost]
      exact charged_lower (by rw [hn]; unfold home; omega) hp hf hy big arrive div hlo
    · rw [←cost]
      exact too_high hp arrive hb large (by dsimp [n] at big; omega) hlo
  refine ⟨k,hk,hn,big,hy,visit,?_,small_of_charge charge pay⟩
  intro t ht
  refine ⟨?_,price t ht⟩
  intro hit
  have impossible := price t ht 5 (by dsimp [n];omega) (by decide) 5
    (hit.trans (by decide : 1=(collatzStep^[5]) 5))
  have : oddMoves 5 5=1 := by decide
  omega

/-- The minimum price C across a prefix is witnessed within fewer than
16*C forward ordinary steps. This holds on an infinite arithmetic progression
within the address, with arbitrarily large first index in any positive component. -/
theorem linear_progression {C target : ℕ} (price : 10 ≤ C) (B : ℕ) (pos : 0 < target) :
    ∃ k₀ stride i : ℕ, B ≤ k₀ ∧ 0 < stride ∧ Meet (home k₀) target ∧ 2*i+50 < 31*C ∧
      ∀ t : ℕ, ∃ y, ExactWindow C (home (k₀+stride*t)) i y := by
  obtain ⟨L,rfl⟩ : ∃ L, C=L+10 := ⟨C-10,by omega⟩
  obtain ⟨w,m,hw⟩ : ∃ w m, buildTail L=(w,m) := ⟨_,_,rfl⟩
  have spec := buildTail_spec L
  rw [hw] at spec
  obtain ⟨suffix,len,unit,maximum⟩ :=
    (show Tail w m ∧ w.length=L+10 ∧ m%3=2 ∧ w.sum+3≤4*(L+10) from spec)
  have minimum := suffix.lower
  rw [len] at minimum
  obtain ⟨s,long,low,high,clock⟩ := choose_rise minimum maximum
  let whole := word L s w
  have posWord : ∀ e ∈ whole, 0<e := by
    intro e he
    rcases List.mem_append.mp he with rise | rest
    · simp only [List.mem_replicate] at rise; omega
    · exact suffix.positive e rest
  let M := 3^(L+4)
  let D := 2^(whole.sum+1)
  obtain ⟨q,hq,hqd,meet,y,hword⟩ := Handoff.word_at_index pos whole posWord
    (L+4) 0 (2188+41472*B) (Nat.pow_pos (by decide : 0<3))
  have tern : M ∣ q := Nat.dvd_iff_mod_eq_zero.mpr hqd
  obtain ⟨k₀,hk₀,hn,_⟩ := exact_linear (by omega : 0<q) tern suffix unit len long low high hword
  have comp : Meet (home k₀) target := by
    rw [← hn]
    exact (show Meet (5+108*q) (4+81*q) from ⟨3,0,Handoff.three_after_seven q⟩).trans meet
  let step := 2^(whole.sum-8)*3^L
  have height : 8≤whole.sum := by
    have h := suffix.lower
    dsimp only [whole,word]
    rw [List.sum_append]
    omega
  have stride : 41472*step=D*M := by
    unfold step D M
    have e : 2^(whole.sum+1)=512*2^(whole.sum-8) := by
      rw [show whole.sum+1=9+(whole.sum-8) by omega,pow_add]
      rfl
    rw [e,pow_add 3 L]
    ring
  refine ⟨k₀,step,horizon L s w,by omega,
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide : 0<3)),comp,?_,?_⟩
  · dsimp only [horizon]
    rw [len]
    exact clock
  intro t
  let q' := q+D*M*t
  have more : History 3 (4+81*q') whole (y+2*3^whole.length*(81*M*t)) := by
    have lifted := hword.translate (by decide : 3%2=1) (81*M*t)
    convert lifted using 1
    dsimp [q',D]
    ring
  have tern' : M ∣ q' := dvd_add tern (by
    refine ⟨D*t, ?_⟩
    ring)
  have hq' : 0<q' := by dsimp [q']; omega
  obtain ⟨k,hk,base,good⟩ := exact_linear hq' tern' suffix unit len long low high more
  have keq : k=k₀+step*t := by
    have : q'=2187+41472*(k₀+step*t) := by dsimp [q']; rw [hk₀, ←stride]; ring
    omega
  rw [base,keq] at good
  exact ⟨_,good⟩

/-! ## A fully explicit window costing ten odd updates -/

namespace Example

def q := 4162578314487027307659
def n := 449558457964598949227177
def endpoint := 999977933018696443955999
def p := 69364588962464743423997

/-- Four ternary zeros suffice here. The fifth is absent. -/
theorem ten :
    n%4478976=236201 ∧ ExactWindow 10 n 110 endpoint ∧
    (3^4 ∣ q ∧ ¬3^5 ∣ q) ∧
    p<n ∧ p%12=5 ∧ (collatzStep^[22]) p=endpoint ∧ oddMoves p 22=10 := by
  let w := (buildTail 0).1
  obtain ⟨t,len,unit,_⟩ := buildTail_spec 0
  have h : History 3 (4+81*q) (word 0 32 w) endpoint := replay_iff.mp (by decide +kernel)
  obtain ⟨_,_,_,exactPrice⟩ := exact_linear (L:=0) (s:=32) (q:=q) (by decide +kernel)
    (by decide +kernel) t unit len (by decide) (by decide +kernel) (by decide +kernel) h
  rw [show 5+108*q=n by decide +kernel,
    show horizon 0 32 w=110 by decide +kernel] at exactPrice
  exact ⟨by decide +kernel,exactPrice,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

/-- Exactly one residue of the *home index* carries this particular mark
word. The leading address has already supplied nine binary digits. -/
def tenWord := word 0 32 (buildTail 0).1

def index := 100370811981265126

theorem ten_word_iff (k : ℕ) :
    (∃ y, History 3 (4+81*(2187+41472*k)) tenWord y) ↔ k % 2^57 = index := by
  have witness : History 3 (4+81*q) tenWord endpoint := replay_iff.mp (by decide +kernel)
  rw [witness.same_start_iff (by decide)]
  have hw : 2^(tenWord.sum+1) = 512*2^57 := by decide +kernel
  have eq (t : ℕ) : 4+81*(2187+41472*t)=177151+512*(6561*t) := by ring
  rw [hw,eq,show 4+81*q=177151+512*(6561*index) by decide +kernel]
  have target : k%2^57=index ↔ k ≡ index [MOD 2^57] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (by decide : index<2^57)]
  rw [target]
  constructor
  · intro h
    have m := Nat.ModEq.add_left_cancel' 177151 h
    have u := Nat.ModEq.mul_left_cancel' (by decide : 512≠0) m
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime (2^57) 6561) u
  · intro h
    exact ((h.mul_left 6561).mul_left' 512).add_left 177151

/-- On this word the four required ternary digits are already present
for every k at this address. No extra ternary test is necessary. -/
theorem ten_family {k : ℕ} (hk : k%2^57=index) :
    (∃ y, ExactWindow 10 (home k) 110 y) ∧ ¬LeastFailingReturn (home k) := by
  obtain ⟨y,h⟩ := (ten_word_iff k).mpr hk
  obtain ⟨suffix,len,unit,_⟩ := buildTail_spec 0
  have hd : 3^(0+4) ∣ 2187+41472*k := ⟨27+512*k,by ring⟩
  obtain ⟨_,_,_,good⟩ := exact_linear (L:=0) (s:=32) (by omega) hd suffix unit len
    (by decide) (by decide +kernel) (by decide +kernel) h
  rw [show 5+108*(2187+41472*k)=home k by unfold home;ring,
    show horizon 0 32 (buildTail 0).1=110 by decide +kernel] at good
  exact ⟨⟨y,good⟩,good.not_least⟩

private theorem in_block (a b m : ℕ) (h : b<m) :
    ∃ k, a≤k ∧ k<a+m ∧ k%m=b := by
  have e := Nat.mod_add_div a m
  have r := Nat.mod_lt a (by omega : 0<m)
  by_cases tail : a%m ≤ b
  · exact ⟨b+m*(a/m),by omega,by omega,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]⟩
  · refine ⟨b+m*(a/m+1),?_,?_,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]⟩ <;>
      rw [Nat.mul_succ] <;> omega

/-- Every block of 2^57 consecutive indices contains such an exclusion. -/
theorem ten_in_every_block (a : ℕ) :
    ∃ k, a ≤ k ∧ k < a+2^57 ∧ (∃ y, ExactWindow 10 (home k) 110 y) ∧
      ¬LeastFailingReturn (home k) := by
  obtain ⟨k,lo,hi,h⟩ := in_block a index (2^57) (by decide)
  exact ⟨k,lo,hi,ten_family h⟩

end Example

end CollatzMarks.Reverse.LinearExit
