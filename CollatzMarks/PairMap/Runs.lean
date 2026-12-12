import CollatzMarks.PairMap.Family
import CollatzMarks.PairMap.Charge
import CollatzMarks.Returns.SixReturns

/-! Consecutive starts can have exactly the same first hitting time
and the same number of odd operations up to that time. -/
namespace CollatzMarks.PairMap
open Reverse SixReturns
open private unique_time from CollatzMarks.Roll.PairReturn
open private forward_floor from CollatzMarks.ReverseDepth

/-- Parallel initial lines meeting on a whole progression must use the
same ordinary clock. Their common slope also determines the odd count. -/
theorem parallel_clocks {x y i j s : ℕ} (pos : 0<s)
    (all : ∀ t : ℕ, (collatzStep^[i]) (x+s*t)=(collatzStep^[j]) (y+s*t)) (t : ℕ) :
    i=j ∧ oddMoves (x+s*t) i=oddMoves (y+s*t) j := by
  let h := max i j
  have eq := all (t+2^(h+1))
  rw [Nat.mul_add,←Nat.add_assoc,←Nat.add_assoc,
      show s*2^(h+1)=s*(2^(h+1)*1) by rw [Nat.mul_one],
      translate (le_max_left i j),translate (le_max_right i j),all t] at eq
  have same := Nat.add_left_cancel eq
  simp only [Nat.mul_one,rate] at same
  have powers := Nat.eq_of_mul_eq_mul_right pos same
  rw [Nat.mul_comm (2^_),Nat.mul_comm (2^_)] at powers
  have time := unique_time powers
  have hi := le_max_left i j
  have hj := le_max_right i j
  rw [time] at powers
  exact ⟨by omega,Nat.pow_right_injective (by decide : 1<6)
    (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) powers)⟩

private theorem first_after {x y i j : ℕ} (large : 2^i<x)
    (eq : (collatzStep^[i]) x=y) (hit : FirstOne y j) : FirstOne x (i+j) := by
  refine ⟨by rw [Nat.add_comm,Function.iterate_add_apply,eq,hit.1],?_⟩
  intro t lt one
  rcases lt_or_ge t i with before|after
  · have low := forward_floor x t
    rw [one,Nat.mul_one] at low
    exact large.not_ge (low.trans (Nat.pow_le_pow_right (by decide) before.le))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le after
  rw [Nat.add_comm,Function.iterate_add_apply,eq] at one
  exact hit.2 d (by omega) one

/-- The block start can be arbitrarily large in any prescribed
2,3-address. Length, address and floor are fixed before choosing n. -/
theorem runs (a b r L floor : ℕ) :
    ∃ n t o : ℕ, floor<n ∧ n ≡ r [MOD 2^a*3^b] ∧
      ∀ k≤L, FirstOne (n+k) t ∧ oddMoves (n+k) t=o := by
  obtain ⟨n,s,p,u,i,ps,_,⟨e,eq⟩,address,hit⟩ :=
    blocks (show 0<2^a*3^b by positivity) r (L+1) 1 floor
  obtain ⟨j,atZero⟩ := hit 0 (by omega)
  obtain ⟨t,large,_,yes⟩ := Progression.meets_every_address (by decide : 0<1)
    (a+e) (b+1) p (2^j+1)
  rw [show 2^(a+e)*3^(b+1)=u by rw [eq,pow_add,pow_succ 3 b];ring] at yes
  let y := (collatzStep^[i]) (p+u*t)
  have reaches : ReachesOne y := (reachesOne_iterate_iff _ _).mpr
    (yes.reachesOne_iff.mpr ⟨0,rfl⟩)
  obtain ⟨d,done⟩ : ∃ d, FirstOne y d :=
    ⟨Nat.find reaches,Nat.find_spec reaches,fun _ lt => Nat.find_min reaches lt⟩
  obtain ⟨res,big,_,_⟩ := address t
  refine ⟨n+s*t,j+d,oddMoves (n+s*t) j+oddMoves y d,big,res,?_⟩
  intro k hk
  obtain ⟨l,atK⟩ := hit k (by omega)
  have same (q : ℕ) : (collatzStep^[l]) (n+k+s*q)=(collatzStep^[j]) (n+s*q) := by
    rw [Nat.add_right_comm]
    simpa only [Nat.add_zero] using (atK q).symm.trans (atZero q)
  obtain ⟨rfl,num⟩ := parallel_clocks ps same t
  rw [Nat.add_right_comm n k] at num
  have eqY : (collatzStep^[l]) (n+s*t+k)=y := (atK t).symm
  have := Nat.le_mul_of_pos_left t ps
  exact ⟨first_after (by omega) eqY done,by rw [oddMoves_add,eqY,num]⟩

end CollatzMarks.PairMap
