import CollatzMarks.MinusFive.Quarter

/-! There are two distinct first-meeting deadlines. For the
starts still clear at both deadlines the ordinary Collatz
question remains unrestricted. -/
namespace CollatzMarks.MinusFive
open Beyond IntervalMap
variable {n u k d : ℕ}

def time (k u : ℕ) : Option ℕ :=
  if k≤9 then some (5*k)
  else if (k≤11 ∧ u%4=1) ∨ (k≤21 ∧ u%8=5) then some (5*k+2)
  else none

def Reads (n k d : ℕ) : Option ℕ → Prop
  | none => Clear n d (5*k+2)
  | some j => j≤5*k+2 ∧ ∀ i, Clear n d i ↔ i<j

private theorem first {j : ℕ} (before : Clear n d (j-1)) (after : ¬Clear n d j) (i : ℕ) :
    Clear n d i ↔ i<j := by
  constructor
  · intro clear;by_contra! late;exact after (clear.earlier late)
  intro early;exact before.earlier (by omega)

theorem exact_time (pos : 0<k) (src : n+5=2^(3*k)*u) (odd : u%2=1) (tag : n%3^d≤1) :
    Reads n k d (time k u) := by
  rw [time]
  split
  · rename_i early
    exact ⟨by omega,first (prior pos src tag) ((decision pos src tag).mpr ⟨early,odd⟩)⟩
  have big : 10≤k := by omega
  have result := second src big odd tag
  split
  · rename_i yes
    have before := (after_one src big odd tag).2.2.2
    exact ⟨le_rfl,first (by rw [show 5*k+2-1=5*k+1 by omega];exact before) (result.mpr yes)⟩
  rename_i no
  exact of_not_not (fun h => no (result.mp h))

theorem survives (src : n+5=2^(3*k)*u) (late : 22≤k) (odd : u%2=1) (tag : n%3^d≤1) :
    Clear n d (5*k+2) :=
  of_not_not fun found => by have := (second src (by omega) odd tag).mp found;omega

theorem miss_needed (bad : Minimum n) (pos : 0<k) (src : n+5=2^(3*k)*u)
    (odd : u%2=1) : time k u=none := by
  have big := least bad pos src odd
  have clear : Clear n 0 (5*k+2) := by
    rintro p hp low ⟨i,_,j,eq,_⟩
    exact low.not_ge (bad.floor hp ⟨i,j,eq.symm⟩)
  rw [time,if_neg (by omega)]
  exact if_neg (fun yes => (second src big odd (d:=0) (by norm_num;omega)).mpr yes clear)

theorem residual (k d B : ℕ) (big : 22≤k) :
    CollatzTarget ↔ ∀ n>B, (∃ u, n+5=2^(3*k)*u ∧ u%2=1) →
      n%3^d=0 → Clear n d (5*k+2) → ReachesOne n := by
  constructor
  · exact fun all n high _ _ _ => all n (by omega)
  intro test z pos
  let M := 2^(3*k)
  have two : 8≤M := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤3*k)
  let r := M-5
  obtain ⟨t,large,_,join⟩ :=
    Progression.meets_every_address pos (3*k+1) d (Nat.chineseRemainder
      (((by decide : Nat.Coprime 2 3).pow_left (3*k+1)).pow_right d) r 0).val (B+1)
  let x := Nat.chineseRemainder (((by decide : Nat.Coprime 2 3).pow_left (3*k+1)).pow_right d) r 0
  let y := x.val+2^(3*k+1)*3^d*t
  have low : B<y := by
    have := Nat.le_mul_of_pos_left t (by positivity : 0<2^(3*k+1)*3^d)
    unfold y;omega
  have same : y ≡ r [MOD 2^(3*k+1)] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) _)).trans x.property.1
  have trits : y ≡ 0 [MOD 3^d] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) _)).trans x.property.2
  have tag : y%3^d=0 := (show y%3^d=0%3^d from trits).trans (Nat.zero_mod _)
  have up : r<2^(3*k+1) := by rw [pow_succ];change M-5<M*2;omega
  have le : r≤y := by
    have rem : y%2^(3*k+1)=r := (show _=r%_ from same).trans (Nat.mod_eq_of_lt up)
    exact rem ▸ Nat.mod_le y (2^(3*k+1))
  obtain ⟨b,eq⟩ := (Nat.modEq_iff_exists_eq_add le).mp same.symm
  have src : y+5=2^(3*k)*(2*b+1) := by
    rw [eq,pow_succ,Nat.mul_assoc,Nat.mul_add,Nat.mul_one]
    change M-5+M*(2*b)+5=M*(2*b)+M
    omega
  apply join.reachesOne_iff.mp
  exact test y low ⟨_,src,by omega⟩ tag (survives src big (by omega) (by omega))

end CollatzMarks.MinusFive
