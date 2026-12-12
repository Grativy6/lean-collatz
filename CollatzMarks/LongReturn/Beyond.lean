import CollatzMarks.LongReturn.OldScreen

/-! Choose inputs outside the earlier screen. Their smaller
checkpoints still meet every positive orbit somewhere. -/
namespace CollatzMarks.LongReturn
open Mirror RunPair
open private shift_multiple from CollatzMarks.DeepAncestors
open private untouched from CollatzMarks.LongReturn.OldScreen

private theorem address (e : ℕ) :
    ∃ v, start v%19683=6193 ∧ 2^e∣raised v+1 := by
  have cp := ((by decide : Nat.Coprime 3 2).pow_left 17).pow_right e
  obtain ⟨t,h⟩ := shift_multiple cp (Nat.two_pow_pos e) (3^8*8391+5088)
  refine ⟨8391+3^9*t,?_,?_⟩
  · rw [start,Nat.mul_add,Nat.mul_left_comm 4096 (3^9),Nat.add_right_comm]
    rw [show (3:ℕ)^9=19683 by decide,Nat.add_mul_mod_self_left]
  · rw [show raised (8391+3^9*t)+1=4*(3^8*8391+5088+3^17*t) by unfold raised;ring]
    exact dvd_mul_of_dvd_right h _

/-- Arbitrarily far beyond any fixed finite window there are
certified returns which none of the previous screens caught. -/
theorem beyond (r depth window B : ℕ) (pos : 0<r) :
    ∃ l : Line r (r+1), ∀ i, B<l.original i ∧
      Survives depth window (l.original i) ∧
      2^(17+depth+window)∣raised (l.parameter i)+1 := by
  let e := 17+depth+window+r
  obtain ⟨v,addr,long⟩ := address e
  have er : r≤e := Nat.le_add_left ..
  obtain ⟨l,ok⟩ := within pos ((pow_dvd_pow 2 er).trans long) e 1 (B+4478976)
  refine ⟨l,fun i => ?_⟩
  obtain ⟨gt,res,_⟩ := ok i
  have same := res.of_dvd (dvd_mul_right (2^e) (3^(1+8)))
  have top : 2^e∣raised (l.parameter i)+1 := by
    rw [raised,Nat.add_assoc]
    apply Nat.modEq_zero_iff_dvd.mp
    exact ((same.mul_left 26244).add_right (20351+1)).trans
      (by simpa only [raised,Nat.add_assoc] using Nat.modEq_zero_iff_dvd.mpr long)
  have digit : start (l.parameter i)%19683=6193 :=
    Eq.trans (same_start (res.of_dvd (dvd_mul_left (3^(1+8)) (2^e)))) addr
  have le : 17+depth+window≤e := Nat.le_add_right ..
  have large : 4478976<start (l.parameter i) := (Nat.le_add_left ..).trans_lt gt
  exact ⟨(Nat.le_add_right ..).trans_lt gt,untouched large digit top le,(pow_dvd_pow 2 le).trans top⟩

theorem Return.excludes {v r R p j : ℕ} (hit : Return v r R p j) :
    ¬LeastUnitFailure (start v) := by
  intro fail
  have := hit.mark
  exact fail.no_meeting hit.less (by omega) ⟨_,_,hit.fresh.1⟩

/-- Every positive component has one of these returns, even when
the previous tests had arbitrarily large fixed search budgets. -/
theorem every_component (r depth window B x : ℕ) (pos : 0<r) (hx : 0<x) :
    ∃ v p j, B<start v ∧ Survives depth window (start v) ∧
      Return v r (r+1) p j ∧ Meet (start v) x ∧ Meet p x := by
  obtain ⟨l,all⟩ := beyond r depth window B pos
  obtain ⟨i,_,a,b⟩ := l.carries hx 0
  exact ⟨l.parameter i,l.partner i,l.time,(all i).1,(all i).2.1,l.ticket i,a,b⟩

/-- It suffices to solve the smaller side of all the surviving
pairs for one rise. Doing this is already as strong as Collatz. -/
theorem partner_target (r depth window B : ℕ) (pos : 0<r) :
    CollatzTarget ↔ ∀ v p j, B<start v → Survives depth window (start v) →
      Return v r (r+1) p j → ReachesOne p := by
  constructor
  · intro all v p j _ _ hit
    have := hit.mark
    exact all p (by omega)
  intro certify x hx
  obtain ⟨v,p,j,gt,prior,hit,_,same⟩ := every_component r depth window B x pos hx
  exact same.reachesOne_iff.mp (certify v p j gt prior hit)

end CollatzMarks.LongReturn
