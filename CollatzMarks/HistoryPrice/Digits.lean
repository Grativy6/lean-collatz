import CollatzMarks.HistoryPrice.Samples

/-! Sharp low-digit cost of the yes/no question on the screened
domain. Widths count digits from the low end in each base. -/
namespace CollatzMarks.Receiver
open Cluster

def Gain (q : ℕ) := read q 0 2 < Exit.start q

theorem decision {d q : ℕ} (ok : Cluster.retained d q) :
    Gain q ↔ wins (Exit.start q) := by
  have prior := (both ok).2.1.1
  exact by_two ((Origin.exact_source ..).mp (Exit.read_source prior.1)) (clean prior)

private theorem quality {d q : ℕ} (ok : Cluster.retained d q) :
    Clean (Exit.start q) := clean (both ok).2.1.1

private theorem combine {n m : ℕ} (bits : n ≡ m [MOD 8]) (trits : n ≡ m [MOD 3^22]) :
    n ≡ m [MOD 8*3^22] :=
  (Nat.modEq_and_modEq_iff_modEq_mul
    ((by decide : Nat.Coprime 8 3).pow_right 22)).mp ⟨bits,trits⟩

private theorem control₁ : Clean 36238413905947 ∧ wins 36238413905947 := by
  have good : Clean 36238413905947 := by unfold Clean Clear;decide
  have origin : Origin.Source 2264900869121 36238413905947 0 :=
    (Origin.exact_source ..).mp (by decide +kernel)
  exact ⟨good,(by_two origin good).mp (by decide +kernel)⟩

private theorem control₂ : Clean 57661217265691 ∧ ¬wins 57661217265691 := by
  have good : Clean 57661217265691 := by unfold Clean Clear;decide
  have origin : Origin.Source 3603826079105 57661217265691 0 :=
    (Origin.exact_source ..).mp (by decide +kernel)
  exact ⟨good,mt (by_two origin good).mpr (by decide +kernel)⟩

/-- The pair may be chosen convergent and above any lower bound. -/
def Clash (d a t B : ℕ) :=
  ∃ q p, Cluster.retained d q ∧ Cluster.retained d p ∧
    B≤Exit.start q ∧ B≤Exit.start p ∧
    ReachesOne (Exit.start q) ∧ ReachesOne (Exit.start p) ∧
    Exit.start q ≡ Exit.start p [MOD 2^a] ∧
    Exit.start q ≡ Exit.start p [MOD 3^t] ∧ Gain q ∧ ¬Gain p

theorem trit (d a B : ℕ) : Clash d a 21 B := by
  obtain ⟨b,bits,live⟩ := binary_input d
  obtain ⟨q,hq,lo,cq,sq,tq,bq⟩ := sample (n:=36238413905947) bits live (by decide) a 22 B
  obtain ⟨p,hp,lp,cp,sp,tp,bp⟩ := sample (n:=57661217265691) bits live (by decide) a 22 B
  refine ⟨q,p,hq,hp,lo.le,lp.le,cq,cp,sq.trans sp.symm,?_,?_,?_⟩
  · have base : 36238413905947 ≡ 57661217265691 [MOD 3^21] := by decide
    have sub : 3^21∣3^22 := by decide
    exact (tq.of_dvd sub).trans (base.trans (tp.of_dvd sub).symm)
  · have same := combine (by rw [Nat.ModEq];omega : Exit.start q ≡ 36238413905947 [MOD 8]) tq
    exact (decision hq).mpr ((periodic (quality hq) control₁.1 same).mpr control₁.2)
  · have same := combine (by rw [Nat.ModEq];omega : Exit.start p ≡ 57661217265691 [MOD 8]) tp
    exact fun h => control₂.2 ((periodic (quality hp) control₂.1 same).mp ((decision hp).mp h))

theorem bit (d t B : ℕ) : Clash d 2 t B := by
  obtain ⟨s,lo,done,hq,_,cut,_⟩ := TwoEarlier.every_depth d B
  let n := TwoEarlier.start s
  have tr : n%6561=4735 := by norm_num [n,TwoEarlier.start];omega
  have eq : Exit.start (TwoEarlier.exitQ s)=n := by
    simp [Exit.start,Origin.unique (TwoEarlier.source s),n]
  obtain ⟨b,bits,live⟩ := binary_input d
  obtain ⟨p,hp,lp,cp,_,tp,bp⟩ := sample bits live (Or.inl tr) 0 (t+8) B
  refine ⟨_,p,hq,hp,by rw [eq];exact lo,lp.le,by rw [eq];exact done,cp,?_,?_,?_,?_⟩
  · rw [eq,Nat.ModEq]
    unfold n TwoEarlier.start
    norm_num
    omega
  · rw [eq]
    exact (tp.of_dvd (pow_dvd_pow 3 (by omega : t≤t+8))).symm
  · unfold Gain
    rw [eq]
    exact cut
  · intro gain
    obtain ⟨i,j,a,c,r,⟨h,src⟩,_⟩ := (decision hp).mp gain
    have valid := quality hp
    have rem : Exit.start p%6561=4735 :=
      (show Exit.start p%6561=n%6561 from
        tp.of_dvd (pow_dvd_pow 3 (by omega : 8≤t+8))).trans tr
    rw [h] at valid rem bp
    rcases (last_letter valid src).1 with rfl|rfl <;>
      norm_num [Wide.shape,Wide.Shape.old] at bp rem <;> omega

def Determines (d a t : ℕ) :=
  ∀ q p, Cluster.retained d q → Cluster.retained d p →
    Exit.start q ≡ Exit.start p [MOD 2^a] →
    Exit.start q ≡ Exit.start p [MOD 3^t] → (Gain q ↔ Gain p)

theorem exact_digits (d a t : ℕ) :
    Determines d a t ↔ 3≤a ∧ 22≤t := by
  constructor
  · intro h
    constructor
    · by_contra! few
      obtain ⟨q,p,l,r,_,_,_,_,x,y,u,v⟩ := bit d t 0
      exact v ((h _ _ l r (x.of_dvd (pow_dvd_pow 2 (by omega))) y).mp u)
    · by_contra! few
      obtain ⟨q,p,l,r,_,_,_,_,x,y,u,v⟩ := trit d a 0
      exact v ((h _ _ l r x (y.of_dvd (pow_dvd_pow 3 (by omega)))).mp u)
  · rintro ⟨lo,hi⟩ q p l r x y
    rw [decision l,decision r]
    exact periodic (quality l) (quality r)
      (combine (x.of_dvd (pow_dvd_pow 2 lo)) (y.of_dvd (pow_dvd_pow 3 hi)))

end CollatzMarks.Receiver
