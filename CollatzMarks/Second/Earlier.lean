import CollatzMarks.Second.NinetyFive

/-! Any contact through 94 advances to the observation there.
Remove either the entire ternary part of the endpoint, or as much
as the incoming odd count permits. -/
namespace CollatzMarks.Second.Line
open Entrance Reverse Thin Incoming
open private envelope from CollatzMarks.Window

variable {n p q d j t u w e C : ℕ}

def Visit (n budget H : ℕ) := ∃ p>0, p<n ∧ Seen p n budget H

theorem full_price (low : p<start d q) (go : (collatzStep^[j]) p=height d q) :
    d+37<oddMoves p j := by
  by_contra! fee
  have res : height d q%3≠1 := by
    have h : 3∣3^(d+37)*(4*q) :=
      dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    unfold height;omega
  obtain ⟨s,len,reach⟩ := AfterTurn.finish res go
  have cost := (profile_bill s p).1
  unfold odds at cost
  rw [len] at cost
  let e := oddMoves p j
  have price : odds s p=e := cost.symm
  let K := 3^(d+37-e)
  have join : (shortcut^[s]) p=3^e*(K*(4*q))+92 := by
    unfold height at reach
    rw [←Nat.mul_assoc,show 3^e*K=3^(d+37) by
      unfold K;rw [←pow_add,Nat.add_sub_of_le fee]]
    exact reach
  obtain ⟨a,_,eq,proof⟩ := peel (by decide : 0<92) join price
  have trace := (path proof 0).1
  simp only [Nat.mul_zero,Nat.zero_add] at trace
  have hit : (shortcut^[s]) a=92 := by
    have pay : odds s a=e := congrArg Prod.fst proof
    simpa only [pay,trace] using (profile_bill s a).2.symm
  obtain ⟨big,bound⟩ := charge hit (show odds s a=e from congrArg Prod.fst proof)
  have scale : 2^57*3^d≤2^s*K := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^37)
    calc
      _ = 3^e*2^57*K := by
        have h : 3^e*K=3^(d+37) := by unfold K;rw [←pow_add,Nat.add_sub_of_le fee]
        rw [Nat.mul_right_comm (3^e),h,pow_add];ring
      _ ≤ 2^s*3^37*K := Nat.mul_le_mul_right _ bound
      _ = _ := by ring
  exact low.not_ge (calc
    start d q = 2^57*3^d*(4*q)+27 := by unfold start;ring
    _ ≤ 2^s*K*(4*q)+a := Nat.add_le_add (Nat.mul_le_mul_right _ scale) big
    _ = p := by rw [eq,Nat.mul_assoc])

theorem through (small : p<start d q) (hit : Seen p (start d q) (d+C) 94) :
    ∃ w t, w%2=1 ∧ (shortcut^[t]) w=92 ∧ odds t w=d+37 ∧
      2^C*(w+1)<30*3^C ∧ AtCost p (2^t*(4*q)+w) C := by
  rw [at_last,(at_94 ..).1,(at_94 ..).2] at hit
  obtain ⟨j,go,bill⟩ := hit
  have high := full_price small go
  obtain ⟨i,l,parts,odd,cnt⟩ := Mirror.odd_suffix (by omega : 0<d+37) high.le
  rw [parts,Nat.add_comm,Function.iterate_add_apply] at go
  rw [parts,oddMoves_add,cnt] at bill
  have res : height d q%3≠1 := by
    have h : 3∣3^(d+37)*(4*q) :=
      dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    unfold height;omega
  obtain ⟨t,len,visit⟩ := AfterTurn.finish res go
  have cost := (profile_bill t ((collatzStep^[i]) p)).1
  unfold odds at cost
  rw [len,cnt] at cost
  have fee : odds t ((collatzStep^[i]) p)=d+37 := cost.symm
  obtain ⟨w,pos,eq,trace⟩ := peel (by decide : 0<92) (k:=4*q) visit fee
  have par : w%2=1 := by
    rw [eq] at odd
    have : 2∣2^t*(4*q) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 2∣4) _) _
    omega
  have used : odds t w=d+37 := congrArg Prod.fst trace
  have earlier : (shortcut^[t]) w=92 := by
    have h := (path trace 0).1
    simp only [Nat.mul_zero,Nat.zero_add] at h
    simpa only [used,h] using (profile_bill t w).2.symm
  refine ⟨w,t,par,earlier,used,?_,i,eq,by omega⟩
  have gain := (envelope t w).1
  rw [earlier,show (shortcutProfile t w).1=d+37 from used] at gain
  have height := paid (j:=i) small rfl odd (show oddMoves p i≤C by omega)
  rw [eq] at height
  by_contra! bad
  have step : 3^C*(2^57*3^d) ≤ 2^C*2^t := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0<(93:ℕ))
    calc
      _ = (3^C*3^d)*(2^57*93) := by ring
      _ ≤ (3^C*3^d)*(3^37*30) := Nat.mul_le_mul_left _ (by decide)
      _ = 3^(d+37)*(30*3^C) := by rw [pow_add];ring
      _ ≤ 3^(d+37)*(2^C*(w+1)) := Nat.mul_le_mul_left _ bad
      _ = 2^C*(3^(d+37)*(w+1)) := by ring
      _ ≤ _ := by rw [Nat.mul_assoc (2^C) (2^t)];exact Nat.mul_le_mul_left _ gain
  apply (lt_irrefl (3^C*start d q))
  exact lt_of_lt_of_le (calc
    3^C*start d q = 3^C*(2^57*3^d)*(4*q)+27*3^C := by unfold start;ring
    _ < 2^C*2^t*(4*q)+2^C*(w+1) := Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul_right _ step)
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 27<30) (by positivity)) bad)
    _ = 2^C*(2^t*(4*q)+w+1) := by ring) height

end CollatzMarks.Second.Line
