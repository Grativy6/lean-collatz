import CollatzMarks.ExitBudget.Three

/-! The auxiliary comparison is a six-trit test on the original index. -/
namespace CollatzMarks.ExitBudget
open Reverse Mirror Mirror.Seventeen Finset

def early (e x : ℕ) :=
  let f := 2*e + extra e
  At53.test false f e x || At53.test false (f-1) e (2*x+1) ||
    At53.test false (f-2) e (4*x+1)

private theorem glue {e j x i : ℕ} (lo : 2≤e) (hi : i≤2)
    (yes : Entry j (115+i) x) (pre : At53.Pre false (2*e+extra e-i) e x) : Budget j e := by
  obtain ⟨p,t,res,le,go,ct⟩ := pre
  change p%9%3≠0 at res
  rw [Nat.mod_mod_of_dvd _ (by decide : 3∣9)] at res
  obtain ⟨endAt,cost⟩ := realize_entry yes
  refine ⟨p,t+(115+i),res,by omega,?_,?_⟩
  · rw [Nat.add_comm,Function.iterate_add_apply,go,endAt]
  rw [oddMoves_add,go,ct,cost,Nat.add_comm]

private theorem early_iff {e j : ℕ} (low : 2≤e) (high : e≤5) :
    early e (firstSeed j)=true ↔ Budget j e := by
  simp only [early,Bool.or_eq_true,At53.correct]
  constructor
  · rintro ((one|two)|three)
    · exact glue low (i:=0) (by decide) (.inl ⟨rfl,rfl⟩) one
    · exact glue low (i:=1) (by decide) (.inr (.inl ⟨rfl,rfl⟩)) two
    exact glue low (i:=2) (by decide) (.inr (.inr ⟨rfl,rfl⟩)) three
  rintro ⟨p,t,unit,le,go,bill⟩
  obtain ⟨i,v,sum,odd,ct⟩ := odd_suffix (by decide : 0<49) (by omega : 49≤oddMoves p t)
  rw [sum,Nat.add_comm,Function.iterate_add_apply] at go
  rw [sum,oddMoves_add,ct] at bill
  have paid : oddMoves p i=e := by omega
  have hi := Alternates.spacing_end odd paid
  have ok : At53.Accept false (p%9) := by
    change p%9%3≠0
    rwa [Nat.mod_mod_of_dvd _ (by decide : 3∣9)]
  have bound : v≤117 := by unfold extra at le;omega
  rcases only_three odd go ct bound with ⟨time,hit⟩|⟨time,hit⟩|⟨time,hit⟩
  · exact .inl (.inl ⟨p,i,ok,by omega,hit,paid⟩)
  · exact .inl (.inr ⟨p,i,ok,by omega,hit,paid⟩)
  exact .inr ⟨p,i,ok,by omega,hit,paid⟩

def accepted (j : ℕ) :=
  let x := firstSeed j
  early 2 x || early 3 x || early 4 x || early 5 x

theorem accepted_iff (j : ℕ) : accepted j=true ↔ Reach (source j) (anchor j) 54 := by
  rw [budget_iff]
  simp only [accepted,Bool.or_eq_true,early_iff (by decide : 2≤2) (by decide),
    early_iff (by decide : 2≤3) (by decide),early_iff (by decide : 2≤4) (by decide),
    early_iff (by decide : 2≤5) (by decide)]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨2,by decide,by decide,h⟩
    · exact ⟨3,by decide,by decide,h⟩
    · exact ⟨4,by decide,by decide,h⟩
    exact ⟨5,by decide,by decide,h⟩
  rintro ⟨e,a,b,h⟩
  interval_cases e
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  exact .inr h

private theorem congruent {i j e : ℕ} (le : e≤5) (same : i ≡ j [MOD 729]) :
    early e (firstSeed i)=early e (firstSeed j) := by
  have equiv : firstSeed i ≡ firstSeed j [MOD 2*3^(e+1)] := by
    have shift := (same.mul_left' (2^67)).add_left 41161551287240622073
    exact shift.of_dvd (Nat.mul_dvd_mul (dvd_pow_self _ (by decide))
      (pow_dvd_pow 3 (by omega : e+1≤6)))
  unfold early
  dsimp only
  rw [At53.stable false _ e equiv,
      At53.stable false _ e ((equiv.mul_left 2).add_right 1),
      At53.stable false _ e ((equiv.mul_left 4).add_right 1)]

def alternatives := (range 729).filter fun j => accepted j=true

theorem anchor_test (j : ℕ) (b : ℕ) (lo : 36≤b) (hi : b≤37) :
    Reach (source j) (anchor j) (18+b) ↔ j%729∈alternatives := by
  have changeCost : Reach (source j) (anchor j) (18+b) ↔ Reach (source j) (anchor j) 54 := by
    rcases show b=36 ∨ b=37 by omega with rfl|rfl
    · exact Iff.rfl
    exact anchor_plateau j
  have same : j ≡ j%729 [MOD 729] := (Nat.mod_mod _ _).symm
  have eq : accepted j=accepted (j%729) := by
    unfold accepted
    dsimp only
    rw [congruent (by decide : 2≤5) same,congruent (by decide : 3≤5) same,
      congruent (by decide : 4≤5) same,congruent (by decide : 5≤5) same]
  rw [changeCost,←accepted_iff,eq,alternatives,mem_filter,mem_range]
  exact ⟨fun ok => ⟨Nat.mod_lt _ (by decide),ok⟩,And.right⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem extra_classes : alternatives \ At53.units =
    {9,153,165,234,261,396,477,495,504,639,651,720} := by decide +kernel

theorem alternative_count : alternatives.card=82 := by decide +kernel

theorem combined : (At53.units ∪ alternatives).card=512 := by
  rw [union_comm,←card_sdiff_add_card,extra_classes,At53.unit_count]
  decide +kernel

end CollatzMarks.ExitBudget
