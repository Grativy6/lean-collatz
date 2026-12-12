import CollatzMarks.Returns.Nine

/-! Compare every depth on the actual original start. -/
namespace CollatzMarks.NineReturns

open private twos_pow from CollatzMarks.Trade

private theorem holds {r q : ℕ} (many : 8≤r) (endBits : q%512=51 ∨ q%512=103) :
    Trade.hold q r := by
  refine ⟨fun h => False.elim (by omega),fun h => ⟨by omega,?_⟩⟩
  let u := (81*(q/32)+51)/4
  have val : 81*(q/32)+50+1=2^2*u ∧ u%4=1 := by unfold u;omega
  have odd : Odd u := Nat.odd_iff.mpr (by omega)
  unfold Trade.long
  rw [val.1,twos_pow odd]
  change 3^2*u%4=1 ∧ 12<r+2+4
  omega

/-- For this input, the first rejection of both screens is at depth d+1. -/
def Through (q d : ℕ) := ∀ j,
    (Wide.retained j q ↔ j≤d) ∧ (Exit.Pass j q ↔ j≤d)

theorem tested {q n r d : ℕ} (src : Origin.Source q n r) (big : 4478976<n)
    (many : 8≤r) (bits : q%512=51 ∨ q%512=103)
    (static : Wide.guard q) (trits : n%27 ∈ Guards.ternary)
    (price : TernaryPrice.extra n=false)
    (ok : Guards.read 8 n d ≠ Guards.Mode.out)
    (next : Guards.read 8 n (d+1) = Guards.Mode.out) : Through q d := by
  have dec := Origin.unique src
  have start : Exit.start q=n := by simp [Exit.start,dec]
  have run : Exit.excess q=r := by simp [Exit.excess,dec]
  have no : ¬LateSwap.Scheduled q := by
    rintro ⟨k,u,_,eq⟩
    have even : 2 ∣ 55*q+36 := eq.symm ▸
      (show 2 ∣ 2^(6*k+5)*u from dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    omega
  intro j
  have prior : Exit.Pass j q ↔ j≤d := by
    rw [Exit.Pass,start,run]
    constructor
    · intro pass
      by_contra! lt
      exact (Guards.previous_live (show d+1 ≤ j by omega) pass.2.2.2.2) next
    · exact fun le => ⟨static.1,big,holds many bits,trits,Guards.previous_live le ok⟩
  refine ⟨⟨fun a => prior.mp a.1.1.1,fun le => ?_⟩,prior⟩
  refine ⟨⟨⟨prior.mpr le,by rwa [start]⟩,?_,?_,no⟩,static⟩
  · unfold Rewind.unresolved
    omega
  · exact ⟨fun h => False.elim (by omega),fun h => False.elim (by omega)⟩

theorem high_through (z : ℕ) : Through (high z) 23 := by
  have base : startH z%6561=1031 := by norm_num [startH];omega
  have same : startH z ≡ 9550847 [MOD 2^27] := by norm_num [startH,Nat.ModEq];omega
  refine tested (sources z).1 (by unfold startH;omega) (by decide) (.inl ?_) ?_ ?_ ?_ ?_ ?_
  · norm_num [high,liftIndex]
    omega
  · rw [Wide.finite,show high z%839808=182067 by norm_num [high,liftIndex];omega]
    decide
  · rw [show startH z%27=5 by omega]
    decide
  · rw [←TernaryPrice.extra_mod,base]
    decide +kernel
  · rw [Guards.read_equal 8 (same.of_dvd (by decide))]
    decide +kernel
  · rw [Guards.read_equal 8 (same.of_dvd (by decide))]
    decide +kernel

theorem low_through (z : ℕ) : Through (low z) 26 := by
  have base : startL z%6561=4663 := by norm_num [startL];omega
  have same : startL z ≡ 9239551 [MOD 2^27] := by norm_num [startL,Nat.ModEq];omega
  refine tested (sources z).2 (by unfold startL;omega) (by decide) (.inr ?_) ?_ ?_ ?_ ?_ ?_
  · norm_num [low,liftIndex]
    omega
  · rw [Wide.finite,show low z%839808=523239 by norm_num [low,liftIndex];omega]
    decide
  · rw [show startL z%27=19 by omega]
    decide
  · rw [←TernaryPrice.extra_mod,base]
    decide +kernel
  · rw [Guards.read_equal 8 (same.of_dvd (by decide))]
    decide +kernel
  · rw [Guards.read_equal 8 same]
    decide +kernel

/-- Both separate totals and the return count are public. -/
def On (d z q : ℕ) := Trip z q ∧ Wide.retained d q

theorem roster (d z q : ℕ) :
    On d z q ↔ (q=high z ∧ d≤23) ∨ (q=low z ∧ d≤26) := by
  constructor
  · rintro ⟨path,live⟩
    rcases (pair z q).mp path with e|e
    · exact .inl ⟨e,(high_through z d).1.mp (e ▸ live)⟩
    · exact .inr ⟨e,(low_through z d).1.mp (e ▸ live)⟩
  · rintro (⟨rfl,a⟩|⟨rfl,b⟩)
    · exact ⟨(both z).1,(high_through z d).1.mpr a⟩
    · exact ⟨(both z).2.1,(low_through z d).1.mpr b⟩

theorem live (d z : ℕ) : (∃ q, On d z q) ↔ d≤26 := by
  simp only [roster]
  exact ⟨by rintro ⟨_,h⟩;omega,fun h => ⟨_,.inr ⟨rfl,h⟩⟩⟩

theorem single (d z : ℕ) : (∃! q, On d z q) ↔ 24≤d ∧ d≤26 := by
  constructor
  · rintro ⟨q,h,unique⟩
    have a := (live ..).mp ⟨q,h⟩
    refine ⟨?_,a⟩
    by_contra! lt
    have f := unique (high z) ((roster ..).mpr (.inl ⟨rfl,by omega⟩))
    have s := unique (low z) ((roster ..).mpr (.inr ⟨rfl,by omega⟩))
    exact (both z).2.2 (f.trans s.symm)
  · rintro ⟨l,h⟩
    refine ⟨_,(roster ..).mpr (.inr ⟨rfl,h⟩),?_⟩
    intro q m
    rw [roster] at m
    omega

def third (q : ℕ) := decide (q%8<4)

def reconstruct (w : ℕ) (bit : Bool) :=
  (if bit then 393941192074271635828787 else 393941192074271635330151) + 2^80*(w/3^36)

theorem recover {q z : ℕ} (path : Trip z q) : reconstruct (arrival z) (third q)=q := by
  have split : arrival z/3^36=liftIndex z :=
    ((Nat.div_mod_unique (by decide : 0<(3:ℕ)^36)).mpr
      (show 48909915392245767+3^36*liftIndex z=arrival z ∧ 48909915392245767<3^36 from
        ⟨rfl,by decide⟩)).1
  obtain ⟨_,a,b,_⟩ := readings z
  rw [reconstruct,split]
  rcases (pair ..).mp path with rfl|rfl
  · rw [third,a];rfl
  · rw [third,b];rfl

/-- A useful decoder requires a live input. Rejecting both states must
never be priced as a successful zero-bit answer. -/
def CanAnswer (d n : ℕ) :=
  (∀ z, ∃ q, On d z q) ∧ ∃ (encode : ℕ → Fin n) (read : ℕ → Fin n → ℕ),
    ∀ z q, On d z q → read (arrival z) (encode q)=q

theorem price (d n : ℕ) : CanAnswer d n ↔ d≤26 ∧ (if d≤23 then 2 else 1)≤n := by
  constructor
  · rintro ⟨nonempty,tag,read,h⟩
    have bound := (live d 0).mp (nonempty 0)
    refine ⟨bound,?_⟩
    split
    · next first =>
      have x := h 0 _ ((roster ..).mpr (.inl ⟨rfl,first⟩))
      have y := h 0 _ ((roster ..).mpr (.inr ⟨rfl,bound⟩))
      by_contra! small
      have eq : tag (high 0)=tag (low 0) := Fin.ext (by
        have := (tag (high 0)).isLt
        have := (tag (low 0)).isLt
        omega)
      rw [eq,y] at x
      exact (both 0).2.2 x.symm
    · have := (tag 0).isLt
      omega
  · rintro ⟨bound,count⟩
    refine ⟨fun z => (live ..).mpr bound,?_⟩
    split at count
    · let tag (q : ℕ) : Fin n := ⟨if third q then 1 else 0,by split <;> omega⟩
      refine ⟨tag,fun w t => reconstruct w (decide (t.val=1)),?_⟩
      intro z q row
      have eq : decide ((tag q).val=1)=third q := by
        unfold tag
        cases third q <;> simp
      exact (congrArg (reconstruct _) eq).trans (recover row.1)
    · refine ⟨fun _ => ⟨0,by omega⟩,fun w _ => reconstruct w false,?_⟩
      intro z q row
      have eq : q=low z := by rw [roster] at row;omega
      have bit : third q=false := by rw [eq,third,(readings z).2.2.1];rfl
      rw [←bit]
      exact recover row.1


end CollatzMarks.NineReturns
