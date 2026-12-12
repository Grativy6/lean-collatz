import CollatzMarks.Ternary.ExitDigits

/-! Exact cost in the quotient coordinate. For every requested observation
depth d, even among convergent starts, we can hide opposite answers behind
the same low quotient digits. The missing digit has an exact location. -/
namespace CollatzMarks.TernaryPrice.Ray
open Exit

def seen (d a b k : ℕ) := ray d k % (2^a*3^b)

/-- Both exits already meet every existing finite test through d. On the
first start the least direct price is six. On the second even eight fail. -/
theorem twins (d a B : ℕ) :
    ∃ k l, B≤ray d k ∧ B≤ray d l ∧
      ReachesOne (source d k) ∧ ReachesOne (source d l) ∧
      (∀ i≤d, Pass i (ray d k) ∧ Pass i (ray d l)) ∧
      source d k ≡ source d l [MOD 2^a*729] ∧
      ray d k ≡ ray d l [MOD 2^a*3^(run d+6)] ∧
      Least (source d k) 6 ∧ ¬ Direct (source d l) 8 := by
  obtain ⟨k,bk,goodk,resk,qk,sk⟩ := select d a B (z:=1162) (by decide) (by decide)
  obtain ⟨l,bl,goodl,resl,ql,sl⟩ := select d a B (z:=433) (by decide) (by decide)
  have k6 : source d k%729=433 := by rw [← Nat.mod_mod_of_dvd _ (by decide : 729∣2187),resk]
  have l6 : source d l%729=433 := by rw [← Nat.mod_mod_of_dvd _ (by decide : 729∣2187),resl]
  have eq : source d k ≡ source d l [MOD 729] := k6.trans l6.symm
  obtain ⟨hk,bigk⟩ := (identities d k).2.2.2.2
  obtain ⟨hl,bigl⟩ := (identities d l).2.2.2.2
  exact ⟨k,l,bk,bl,goodk,goodl,fun i t ↦ ⟨(retained d k).2 i t,(retained d l).2 i t⟩,
    (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 729).pow_left a)).mp
      ⟨sk.trans sl.symm,eq⟩,
    (Nat.modEq_and_modEq_iff_modEq_mul (((by decide : Nat.Coprime 2 3).pow_left a).pow_right _)).mp
      ⟨qk.trans ql.symm,(precision d k l 6).mpr eq⟩,
    (six hk bigk.le k6).1.mpr (by rw [resk];decide),(six hl bigl.le l6).2 resl⟩

/-- An explicit decoder for the first seven source trits. Use only the
retained quotient. The added 2186 implements minus one modulo 2187. -/
def recover (d j : ℕ) := (2^(run d+2)*((4*j+3)/3^(run d))+2186)%2187

theorem recovers {d a b : ℕ} (room : run d+7≤b) (k : ℕ) :
    recover d (seen d a b k)=source d k%2187 := by
  have small : 3^(run d)*2187 ∣ 2^a*3^b := by
    rw [show (2187:ℕ)=3^7 by decide,←pow_add]
    exact (pow_dvd_pow 3 room).trans (dvd_mul_left _ _)
  have same := (((Nat.mod_modEq (ray d k) (2^a*3^b)).of_dvd small).mul_left 4).add_right 3
  have quot : (4*seen d a b k+3)/3^(run d) ≡ 385+1728*k [MOD 2187] := by
    unfold Nat.ModEq seen
    rw [← Nat.mod_mul_right_div_self]
    rw [show (4*(ray d k % (2^a*3^b))+3)%(3^(run d)*2187)=_ from same,
        Nat.mod_mul_right_div_self,(identities d k).2.1,
        Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0<3))]
  have result := (quot.mul_left (2^(run d+2))).add_right 2186
  rw [←(identities d k).1,show source d k+1+2186=source d k+2187 by omega] at result
  exact (show recover d (seen d a b k)=(source d k+2187)%2187 from result).trans
    (Nat.add_mod_right _ _)

/-- Sharp even when the domain includes only large, genuinely convergent
examples and any prescribed finite number of binary digits is also given. -/
theorem cutoff (d a b B : ℕ) :
    (∃ f : ℕ → Bool, ∀ k, B≤ray d k → ReachesOne (source d k) →
      (f (seen d a b k)=true ↔ Direct (source d k) 6)) ↔ run d+7≤b := by
  constructor
  · rintro ⟨f,ok⟩
    by_contra! short
    obtain ⟨k,l,bk,bl,goodk,goodl,_,_,same,cheap,no⟩ := twins d a B
    have equal : seen d a b k=seen d a b l :=
      same.of_dvd (Nat.mul_dvd_mul_left _ (pow_dvd_pow 3 (by omega : b≤run d+6)))
    have pass := (ok k bk goodk).mpr cheap.1
    rw [equal] at pass
    obtain ⟨p,lt,unit,j,hit,c⟩ := (ok l bl goodl).mp pass
    exact no ⟨p,lt,unit,j,hit,by omega⟩
  intro room
  refine ⟨fun j ↦ accepts (recover d j) 6,?_⟩
  intro k _ _
  dsimp only
  rw [recovers room]
  obtain ⟨odd,big⟩ := (identities d k).2.2.2.2
  exact decide_direct odd big.le gap_small (by decide : 6≤7620)

/-- The old single-exit test can retain the direct-parent check too. -/
def retain (d q : ℕ) := Pass d q ∧ extra (start q)=false

theorem fixed : CollatzTarget ↔ ∀ q, ∃ d, ¬retain d q := by
  constructor
  · intro all q
    obtain ⟨i,no⟩ := Exit.fixed.mp all q
    exact ⟨i,fun h ↦ no h.1⟩
  intro stop
  apply LeastUnitFailure.iff_none.mpr
  intro n fail
  obtain ⟨q,origin,old,_⟩ := Exit.obstruction fail
  obtain ⟨d,miss⟩ := stop q
  exact miss ⟨old d,origin.symm ▸ no_extra fail⟩

end CollatzMarks.TernaryPrice.Ray
