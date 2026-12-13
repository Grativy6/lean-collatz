import CollatzMarks.ClockGap.Detector
import CollatzMarks.OrdinaryPeriod

/-! A fresh alignment compares the two ordinary paths fifteen ticks
apart, with six more odd updates on the smaller path. Once the
clocks align, the same relation holds forever. -/
namespace CollatzMarks.ClockGap
open Thin Reverse
variable {n p i j x v h a : ℕ}

def together (n p i : ℕ) :=
  (collatzStep^[i+15]) p=(collatzStep^[i]) n ∧ oddMoves p (i+15)=oddMoves n i+6

def fresh (n p i : ℕ) := together n p i ∧ ∀ j < i, ¬together n p j

theorem forwards (yes : together n p i) (le : i≤j) : together n p j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨go,cost⟩ := yes
  rw [together,show i+k+15=i+15+k by omega,oddMoves_add,oddMoves_add n,go,cost,
    Nat.add_comm (i+15),Nat.add_comm i k,Function.iterate_add_apply collatzStep k (i+15),Function.iterate_add_apply collatzStep k i,go]
  exact ⟨rfl,by omega⟩

theorem unique (u : fresh n p i) (v : fresh n p j) : i=j := by
  rcases lt_trichotomy i j with lt|eq|lt
  · exact (v.2 i lt u.1).elim
  · exact eq
  exact (u.2 j lt v.1).elim

theorem fresh_last (n p i : ℕ) : fresh n p (i+1) ↔ together n p (i+1) ∧ ¬together n p i :=
  ⟨fun h => ⟨h.1,h.2 _ (by omega)⟩,
    fun h => ⟨h.1,fun j lt yes => h.2 (forwards yes (by omega))⟩⟩

private theorem final_tick (p n i : ℕ) (atN : (collatzStep^[i]) n=2*v)
    (paid : oddMoves n i=h) (parity : v%2=0) :
    fresh n p (i+1) ↔ 3*((collatzStep^[i+15]) p)+1=v ∧ oddMoves p (i+15)=h+5 := by
  rw [fresh_last,together,together,show i+1+15=i+15+1 by omega,
    Function.iterate_succ_apply' collatzStep (i+15),Function.iterate_succ_apply' collatzStep i,
    oddMoves.eq_2 p (i+15),oddMoves.eq_2 n i,
    atN,paid]
  simp only [collatzStep,Nat.even_iff,oddUpdate]
  split_ifs <;> omega

theorem ordinary_ends (even : v%2=0) :
    ends x j a v ↔
    3*((collatzStep^[j+a]) x)+1=v ∧ oddMoves x (j+a)=a := by
  constructor
  · rintro ⟨price,hit⟩
    have h := Incoming.profile_bill j x
    rw [price] at h
    rw [h.1,h.2,hit]
    exact ⟨rfl,rfl⟩
  rintro ⟨go,cost⟩
  obtain ⟨b,endpt,time⟩ := Cycle.ordinary_to_short
    (by omega : (collatzStep^[j+a]) x%2=1) (rfl : (collatzStep^[j+a]) x=_)
  have bill := (Incoming.profile_bill b x).1
  rw [time,cost] at bill
  have eq : b=j := by omega
  subst b
  exact ⟨bill.symm,by rw [endpt,go]⟩

theorem cross (first : (collatzStep^[i]) n=2*v)
    (cost : oddMoves n i=h) (even : v%2=0)
    (enter : (collatzStep^[37]) p=x) (start : oddMoves p 37=16)
    (len : i+15=37+(j+a)) (fee : h+5=16+a) :
    fresh n p (i+1) ↔ ends x j a v := by
  rw [final_tick p n i first cost even,ordinary_ends even,len,
    oddMoves_add,enter,start,fee,Nat.add_comm 37,Function.iterate_add_apply,enter]
  simp

end CollatzMarks.ClockGap
