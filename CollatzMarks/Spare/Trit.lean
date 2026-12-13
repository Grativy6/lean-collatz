import CollatzMarks.Spare.Additional

/-! Keeping any number of low binary digits cannot replace
the tenth trit for the extra visitor. The ambiguous record
can be completed in every positive component. -/
namespace CollatzMarks.Spare
open Halving
variable {n r s z : ℕ}

def More (n r s : ℕ) := ∃ p j, Additional n r s p j

theorem more (q : Stage n r s) (high : 4≤r) (long : 7≤r+s)
    (gain : Gain n r s) (both : Double n r s) :
    More n r s ↔ n%59049∈doubleTags := by
  constructor
  · rintro ⟨p,j,hit⟩;exact ((additional q high long gain both p j).mp hit).1
  intro tag
  exact ⟨_,_,(additional q high long gain both _ _).mpr ⟨tag,rfl,rfl⟩⟩

private theorem pick (tag : n%19683∈tags) :
    ∃ t<59049, t%19683=n%19683 ∧ (t∈doubleTags ↔ n%59049∉doubleTags) := by
  have options : ∀ a∈tags, a<19683 ∧ a∉doubleTags ∧
      ∃ t∈doubleTags, t<59049 ∧ t%19683=a := by decide +kernel
  obtain ⟨small,no,t,yes,bound,eq⟩ := options _ tag
  by_cases haveIt : n%59049∈doubleTags
  · exact ⟨n%19683,by omega,Nat.mod_eq_of_lt small,by simp [no,haveIt]⟩
  exact ⟨t,bound,eq,by simp [yes,haveIt]⟩

theorem trit (q : Stage n r s) (high : 4≤r) (long : 7≤r+s)
    (gain : Gain n r s) (both : Double n r s) (pos : 0<z) (k B : ℕ) :
    ∃ x>B, Stage x r s ∧ Double x r s ∧ Gain x r s ∧ x%19683=n%19683 ∧
      x ≡ n [MOD 2^k] ∧ Meet x z ∧ (More x r s ↔ ¬More n r s) := by
  obtain ⟨t,small,eq,flip⟩ := pick gain.member
  let u := r+(s+3)+k
  let a := Nat.chineseRemainder (((by decide : Nat.Coprime 2 3).pow_left u).pow_right 10) n t
  obtain ⟨j,large,_,join⟩ := Progression.meets_every_address pos u 10 a.val (max B n+1)
  let x := a.val+2^u*3^10*j
  have big : max B n<x := by
    have := Nat.le_mul_of_pos_left j (by positivity : 0<2^u*3^10)
    unfold x;omega
  have bits : x ≡ n [MOD 2^u] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) _)).trans a.property.1
  have full : x%59049=t :=
    (show x%59049=t%59049 from
      (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) _)).trans
        a.property.2).trans (Nat.mod_eq_of_lt small)
  have last : x%19683=n%19683 := by
    rw [←Nat.mod_mod_of_dvd x (by decide : 19683∣59049),full,eq]
  have gx : Gain x r s := by rw [Gain,last];exact gain
  have diff := Nat.modEq_iff_dvd' (by omega : n≤x) |>.mp bits.symm
  obtain ⟨j',sum⟩ := (pow_dvd_pow 2 (by unfold u;omega : r+(s+2)≤u)).trans diff
  have stage : Stage x r s := by
    rw [show x=n+2^(r+(s+2))*j' by omega]
    exact (q.shift j').1
  have dbl := (stage.stable q (bits.of_dvd (pow_dvd_pow 2 (by unfold u;omega)))).mpr both
  refine ⟨x,by omega,stage,dbl,gx,last,bits.of_dvd (pow_dvd_pow 2 (by unfold u;omega)),join,?_⟩
  rw [more stage high long gx dbl,more q high long gain both,full]
  exact flip

end CollatzMarks.Spare
