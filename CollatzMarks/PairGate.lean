import CollatzMarks.Trade

/-! What the least failing unit forces on its single-even exit.
This restriction concerns the particular failing implication that
would arise from a global minimum. -/

namespace CollatzMarks.PairGate
open RunPair
open private growth from CollatzMarks.Origin

def keep (q : ℕ) : Prop :=
  q%9=6 ∨ (q%9=0 ∧ (q%27≠9 ∨ q%81=63)) ∨
  (q%6=5 ∧ q%27≠17 ∧ q%27≠26) ∨ q%18=3

instance (q : ℕ) : Decidable (keep q) := by unfold keep;infer_instance

theorem periodic (q : ℕ) : keep q ↔ keep (q%162) := by
  unfold keep
  simp only [Nat.mod_mod_of_dvd q (by decide : 9 ∣ 162),
    Nat.mod_mod_of_dvd q (by decide : 27 ∣ 162),
    Nat.mod_mod_of_dvd q (by decide : 81 ∣ 162),
    Nat.mod_mod_of_dvd q (by decide : 6 ∣ 162),
    Nat.mod_mod_of_dvd q (by decide : 18 ∣ 162)]

theorem size : ((Finset.range 162).filter keep).card=62 := by decide +kernel

private theorem short {n q : ℕ} (fail : LeastUnitFailure n) (eq : n=16*q+11)
    (current : (shortcut^[3]) n=18*q+13) : keep q := by
  have odd : q%2≠0 := by
    intro even
    have ge := fail.high 5
    rw [show 5=2+3 by decide,Function.iterate_add_apply,current] at ge
    change n ≤ shortcut (shortcut (18*q+13)) at ge
    simp only [shortcut,if_neg (by omega : ¬(18*q+13)%2=0),
      if_pos (by omega : ((3*(18*q+13)+1)/2)%2=0)] at ge
    omega
  have phase := fail.phases
  have rem : n%9=4 → n%27=4 := fun h => (surviving_parent fail h).1
  unfold keep
  omega

private theorem medium {n q : ℕ} (fail : LeastUnitFailure n) (eq : 3*n=32*q+21) :
    keep q := by
  have un := fail.unit
  have rem : n%9=4 → n%27=4 := fun h => (surviving_parent fail h).1
  unfold keep
  omega

theorem restricted {n r q : ℕ} (fail : LeastUnitFailure n)
    (up : Rising n (r+2)) (even : (shortcut^[r+2]) n%2=0)
    (left : (shortcut^[r+3]) n=18*q+13) : keep q := by
  have step : shortcut ((shortcut^[r+2]) n)=18*q+13 := by
    rw [←left,Function.iterate_succ_apply' shortcut (r+2)]
  rw [shortcut,if_pos even] at step
  have eq : (shortcut^[r+2]) n=36*q+26 := by omega
  rcases r with _|_|r
  · have e := growth up
    rw [eq] at e
    norm_num at e
    exact short fail (by omega) left
  · have e := growth up
    rw [eq] at e
    norm_num at e
    exact medium fail (by omega)
  · have last : Rising ((shortcut^[r]) n) 4 := by
      intro i hi
      rw [←Function.iterate_add_apply]
      exact up _ (by omega)
    have e := growth last
    rw [←Function.iterate_add_apply,show 4+r=r+1+1+2 by omega,eq] at e
    norm_num at e
    exact Or.inl (by omega)


def active (q : ℕ) : Prop := keep q ∧
  (if q%81=60 then q%64≠36 ∧ q%128≠19 else q%16≠4 ∧ q%32≠19)
instance (q : ℕ) : Decidable (active q) := by
  unfold active
  split <;> infer_instance

theorem active_period (q : ℕ) : active q ↔ active (q%10368) := by
  unfold active
  rw [periodic q,periodic (q%10368)]
  simp only [Nat.mod_mod_of_dvd q (by decide : 162 ∣ 10368),
    Nat.mod_mod_of_dvd q (by decide : 16 ∣ 10368),Nat.mod_mod_of_dvd q (by decide : 81 ∣ 10368),
    Nat.mod_mod_of_dvd q (by decide : 64 ∣ 10368),Nat.mod_mod_of_dvd q (by decide : 128 ∣ 10368),
    Nat.mod_mod_of_dvd q (by decide : 32 ∣ 10368)]

theorem picked {n q r : ℕ} (fail : LeastUnitFailure n) (src : Origin.Source q n r) :
    active q := by
  obtain ⟨_,up,e,left,right⟩ := Origin.replay (Origin.unique src)
  have forbid := Roll.forbidden fail left right
  refine ⟨restricted fail up (by omega) left,?_⟩
  split
  · exact ⟨forbid.1,forbid.2.1⟩
  · rename_i rem
    have lim : r<4 := by
      by_contra! hi
      obtain ⟨_,u,fac,_⟩ := src
      have dv : 81 ∣ 4*q+3 := fac.symm ▸ (show 3^4 ∣ 3^r*u from
        (pow_dvd_pow _ hi).trans (dvd_mul_right _ _))
      omega
    obtain ⟨a,b⟩ := Trade.necessary fail src
    exact ⟨fun h => lim.not_ge (by have := (a h).1; omega),
      fun h => lim.not_ge (by have := (b h).1;omega)⟩
open Finset

private def across (b : ℕ) : ℕ := if b%64≠36 ∧ b%128≠19 then 1 else 0
private def rolling (b : ℕ) : ℕ := if (b%16≠4 ∧ b%32≠19) then 1 else 0
private def rollingOdd (b : ℕ) : ℕ := if b%2=1 ∧ (b%16≠4 ∧ b%32≠19) then 1 else 0

private def cost (a b : ℕ) : ℕ :=
  if a=60 then across b
  else if a%9=6 ∨ (a%9=0 ∧ (a%27≠9 ∨ a=63)) then rolling b
  else if a%9=3 ∨ (a%3=2 ∧ a%27≠17 ∧ a%27≠26) then rollingOdd b
  else 0

private def total (a : ℕ) : ℕ :=
  if a=60 then 125
  else if a%9=6 ∨ (a%9=0 ∧ (a%27≠9 ∨ a=63)) then 116
  else if a%9=3 ∨ (a%3=2 ∧ a%27≠17 ∧ a%27≠26) then 60
  else 0

private theorem same_cost (q : ℕ) :
    (if active q then 1 else 0) = cost (q%81) (q%128) := by
  simp only [cost,across,rolling,rollingOdd,
    Nat.mod_mod_of_dvd q (by decide : 9 ∣ 81),
    Nat.mod_mod_of_dvd q (by decide : 27 ∣ 81),
    Nat.mod_mod_of_dvd q (by decide : 3 ∣ 81),
    Nat.mod_mod_of_dvd q (by decide : 2 ∣ 128),
    Nat.mod_mod_of_dvd q (by decide : 64 ∣ 128),
    Nat.mod_mod_of_dvd q (by decide : 128 ∣ 128)]
  have k : ((q%128)%16≠4 ∧ (q%128)%32≠19) ↔ (q%16≠4 ∧ q%32≠19) := by omega
  by_cases first : q%81=60
  · have prior : q%9=6 := by omega
    simp [active,keep,first,prior]
  simp only [active,keep,if_neg first,k]
  split_ifs <;> omega

set_option maxRecDepth 8192 in
private theorem price (a : ℕ) : (∑ b ∈ range 128, cost a b)=total a := by
  have one : (∑ b ∈ range 128, across b)=125 := by decide +kernel
  have two : (∑ b ∈ range 128, rolling b)=116 := by decide +kernel
  have three : (∑ b ∈ range 128, rollingOdd b)=60 := by decide +kernel
  by_cases first : a=60
  · simp only [total,cost,if_pos first,one]
  by_cases middle : a%9=6 ∨ (a%9=0 ∧ (a%27≠9 ∨ a=63))
  · simp only [total,cost,if_neg first,if_pos middle,two]
  by_cases last : a%9=3 ∨ (a%3=2 ∧ a%27≠17 ∧ a%27≠26)
  · simp only [total,cost,if_neg first,if_neg middle,if_pos last,three]
  simp only [total,cost,if_neg first,if_neg middle,if_neg last,sum_const_zero]

private theorem rectangle (m n : ℕ) (co : Nat.Coprime m n) (hm : 0<m) (hn : 0<n)
    (f : ℕ → ℕ → ℕ) :
    (∑ q ∈ range (m*n), f (q%m) (q%n)) = ∑ a ∈ range m, ∑ b ∈ range n, f a b := by
  let g : ℕ × ℕ → ℕ := fun p => f p.1 p.2
  calc
    _ = ∑ p ∈ range m ×ˢ range n, g p := by
      refine sum_bij (fun q _ => (q%m,q%n)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro q _
        exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),mem_range.mpr (Nat.mod_lt _ hn)⟩
      · intro a ha b hb eq
        have same := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
          (show a ≡ b [MOD m] ∧ a ≡ b [MOD n] from Prod.mk.inj eq)
        exact same.eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
      · rintro ⟨a,b⟩ hab
        obtain ⟨ha,hb⟩ := mem_product.mp hab
        let x := Nat.chineseRemainder co a b
        exact ⟨x.val,mem_range.mpr (Nat.chineseRemainder_lt_mul co a b hm.ne' hn.ne'),
          Prod.ext ((show x.val%m=a%m from x.property.1).trans (Nat.mod_eq_of_lt (mem_range.mp ha)))
            ((show x.val%n=b%n from x.property.2).trans (Nat.mod_eq_of_lt (mem_range.mp hb)))⟩
    _ = _ := sum_product _ _ g

theorem count_active : ((range 10368).filter active).card=3665 := by
  rw [card_filter]
  calc
    _ = ∑ q ∈ range (81*128), cost (q%81) (q%128) := sum_congr rfl fun q _ => same_cost q
    _ = ∑ a ∈ range 81, ∑ b ∈ range 128, cost a b :=
      rectangle 81 128 (by decide) (by decide) (by decide) cost
    _ = ∑ a ∈ range 81, total a := sum_congr rfl fun a _ => price a
    _ = 3665 := by decide +kernel


end CollatzMarks.PairGate
