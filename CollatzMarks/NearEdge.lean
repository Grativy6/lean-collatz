import CollatzMarks.Near
import CollatzMarks.Exit

/-! An infinite family making the 64-step implication sharp.
S^65(p) is below p and above n. S^66(p) is below both. -/
namespace CollatzMarks.Near.Edge
open Thin Origin RunPair Roll
open private score_rise from CollatzMarks.RunGate
open private residue_odds from CollatzMarks.GateCount
open private odds_next reachable from CollatzMarks.Thin
open private envelope profile_end profile_shift from CollatzMarks.Window

def z (t : ℕ) := 9435722952525819861037511 + 2^65*3^18*t
def q (t : ℕ) := 64*z t+4
def w (t : ℕ) := 9*z t
def n (t : ℕ) := 167556988783344579698339839 + 2^85*3^8*t
def p (t : ℕ) := 2*w t+1

theorem source (t : ℕ) : Source (q t) (n t) 10 := by
  refine ⟨Or.inl ?_,40907467964683735277915 + 2^73*3^8*t,?_,?_⟩
  · norm_num [n];omega
  · unfold q z;ring
  · unfold n;ring

theorem trace (t : ℕ) : Trade.Trace (n t) (q t) 10 0 3 63 (w t) :=
  Trade.first_trace (a:=4*z t) (u:=108*z t+9) (source t)
    (by unfold q;ring) (by ring) (by unfold w;ring)

theorem price (t : ℕ) : 4478976 < n t ∧ n t ≤ p t ∧ 72*p t ≤ 73*n t := by
  have hi : 4478976<n t := by unfold n;omega
  have no := (Trade.one_parent (trace t) hi).not.mpr (by decide)
  exact ⟨hi,le_of_not_gt no,price_thirteen (trace t) hi rfl⟩

theorem meeting (t : ℕ) :
    (collatzStep^[33]) (n t)=(collatzStep^[2]) (p t) := by
  have hi := (Origin.replay (Origin.unique (source t))).2
  have run : (shortcut^[13]) (n t)=left (q t) := hi.2.2.1
  have score : odds 13 (n t)=12 := by
    rw [show 13=12+1 by decide,odds_next]
    have first : odds 12 (n t)=12 := score_rise hi.1
    have out : (shortcut^[12]) (n t)=36*q t+26 := hi.2.1
    rw [first,out,oddUpdate,if_pos (by omega)]
  have h := ordinary_profile 13 0 (n t)
  change (collatzStep^[13+odds 13 (n t)]) _ = _ at h
  rw [score,Nat.mul_zero,Nat.zero_add,Nat.mul_zero,Nat.zero_add,profile_end,run] at h
  rw [show 33=8+(13+12) by decide,Function.iterate_add_apply,h,show p t=2*w t+1 by rfl,
    Trade.parent_hit]
  exact (swap_eight (z t)).1

private theorem shifted (d t : ℕ) (le : d≤66) :
    p t ≡ p 0 [MOD 2^d] := by
  have eq : p t=p 0 + 2^66*(3^20*t) := by unfold p w z;ring
  rw [eq]
  exact (show p 0 + 2^66*(3^20*t) ≡ p 0 [MOD 2^66] from Nat.add_mul_mod_self_left _ _ _).of_dvd
    (pow_dvd_pow _ le)

private theorem first41 (t : ℕ) : odds 41 (p t)=41 := by
  have eq := shifted 41 t (by decide)
  rw [←residue_odds 41 (p t),show p t%2^41=p 0%2^41 from eq,residue_odds]
  decide +kernel

theorem early (t i : ℕ) (le : i≤64) : p t ≤ (shortcut^[i]) (p t) := by
  let x := p t
  have e : 2^i ≤ 3^(odds i x) := by
    by_cases short : i≤41
    · have reach (j : ℕ) (h : i≤j) : odds j x+i ≤ odds i x+j := by
        induction h with
        | refl => simp
        | step _ ih => rw [odds_next]; unfold oddUpdate;split <;> omega
      have hi := reach 41 short
      have first : odds 41 x=41 := first41 _
      exact (Nat.pow_le_pow_left (by decide : 2≤3) i).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    · have many : 41≤odds i x := by
        have grow (j : ℕ) (h : 41≤j) : 41≤odds j x := by
          induction h with
          | refl => exact (first41 t).ge
          | step _ ih => rw [odds_next];omega
        exact grow i (by omega)
      exact (Nat.pow_le_pow_right (by decide : 0<2) le).trans
        ((by decide : (2:ℕ)^64≤3^41).trans (Nat.pow_le_pow_right (by decide) many))
  have lo := (envelope i x).1
  have := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right (x+1) e).trans lo) (Nat.two_pow_pos i)
  exact Nat.le_of_succ_le_succ this

theorem split_65 (t : ℕ) :
    n t < (shortcut^[65]) (p t) ∧ (shortcut^[65]) (p t)<p t ∧
    (shortcut^[66]) (p t)<n t := by
  have ht : p t=2^65*(2*3^20*t)+p 0 := by unfold p w z;ring
  have hp : shortcutProfile 65 (p 0) = (41,167907235509680523200160164) := by decide +kernel
  have h : (shortcut^[65]) (p t)=3^41*(2*3^20*t)+167907235509680523200160164 := by
    rw [←profile_end,ht,profile_shift,hp]
  have e : (shortcut^[65]) (p t)%2=0 := by rw [h];norm_num;omega
  have next : (shortcut^[66]) (p t)=(shortcut^[65]) (p t)/2 := by
    rw [show 66=65+1 by decide,Function.iterate_succ_apply' shortcut 65,shortcut,if_pos e]
  rw [next,h]
  norm_num [n,p,z,w]
  omega

theorem sharp (t : ℕ) :
    (shortcut^[65]) (p t)<p t ∧ (∀ i≤65, n t ≤ (shortcut^[i]) (p t)) ∧
    (shortcut^[66]) (p t) < n t := by
  obtain ⟨lt,a,b⟩ := split_65 t
  refine ⟨a,?_,b⟩
  intro i hi
  rcases hi.eq_or_lt with rfl|less
  · exact lt.le
  · exact (price t).2.1.trans (early t i (by omega))

theorem settled (t : ℕ) : Settled (n t) := by
  obtain ⟨i,hi⟩ := reachable (p t) 66
  have unit : (shortcut^[66]) (p t)%3≠0 := by
    have steps (k : ℕ) : (shortcut^[k]) (p t)%3≠0 := by
      induction k with
      | zero => exact Trade.parent_unit (trace t)
      | succ k ih =>
        rw [Function.iterate_succ_apply',shortcut]
        split <;> omega
    exact steps _
  have paths : Meet (n t) (p t) := ⟨33,2,meeting t⟩
  have out : Meet (p t) ((shortcut^[66]) (p t)) := ⟨i,0,by rw [Function.iterate_zero_apply];exact hi⟩
  exact Or.inr ⟨(shortcut^[66]) (p t),(split_65 t).2.2,unit,paths.trans out⟩

/-- The examples can be forced to lie on the eventual tail of a
chosen positive input. Choosing one gives genuine convergent cases. -/
theorem arbitrary {x : ℕ} (hx : 0<x) (B : ℕ) :
    ∃ t, B≤n t ∧ Meet (n t) x ∧ Settled (n t) := by
  obtain ⟨t,lo,_,hit⟩ := Progression.meets_every_address hx 85 8 (n 0) B
  refine ⟨t,?_,?_,settled t⟩
  · have := Nat.le_mul_of_pos_left t (show 0<2^85*3^8 by positivity)
    unfold n
    omega
  · simpa only [n,Nat.mul_zero,Nat.add_zero] using hit

end CollatzMarks.Near.Edge
