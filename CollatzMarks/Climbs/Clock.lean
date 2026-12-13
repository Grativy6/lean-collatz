import CollatzMarks.Climbs.Lock

/-! Scan a whole family of smaller starts 2^s u − 1. The leading
climb takes 2s ordinary ticks. After that climb the observation
fixes the total price and the visitor clock. -/
namespace CollatzMarks.Climbs
open Reverse ExitBudget
variable {u s i t y H R b : ℕ}

def start (u s : ℕ) := 2^s*u-1

theorem initial (pos : 0<u) (s : ℕ) : start u s+1=2^s*u :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) pos)

theorem climb (pos : 0<u) (le : i≤s) :
    (collatzStep^[2*i]) (start u s)+1=3^i*(2^(s-i)*u) ∧
      oddMoves (start u s) (2*i)=i := by
  have eq : start u s+1=2^i*(2^(s-i)*u) := by
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le le,initial pos]
  exact ⟨end_eq eq,rise_count ⟨_,eq⟩⟩

def Early (u y : ℕ) := (y%2=1 ∧ u∣y+1) ∨ (y%2=0 ∧ u∣y+2)

theorem early (pos : 0<u) (small : t<2*s) (hit : (collatzStep^[t]) (start u s)=y) :
    Early u y := by
  let i := t/2
  have hi : i<s := by unfold i;omega
  have h := (climb pos hi.le).1
  have even := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (dvd_pow_self 2 (by omega : s-i≠0)) u) (3^i)
  have div := dvd_mul_of_dvd_right (dvd_mul_left u (2^(s-i))) (3^i)
  rw [←h] at even div
  have cases : t=2*i ∨ t=2*i+1 := by unfold i;omega
  rcases cases with eq|eq
  · rw [eq] at hit
    rw [hit] at even div
    exact .inl ⟨by omega,div⟩
  rw [eq,Function.iterate_succ_apply',collatzStep,if_neg (by rw [Nat.even_iff];omega)] at hit
  refine .inr ⟨by omega,?_⟩
  rw [←hit,show 3*((collatzStep^[2*i]) (start u s))+1+2 =
    3*((collatzStep^[2*i]) (start u s)+1) by ring]
  exact dvd_mul_of_dvd_right div _

def Hit (u s y R t : ℕ) :=
  (collatzStep^[t]) (start u s)=y ∧ oddMoves (start u s) t≤R

def Last (u s y H b : ℕ) :=
  (collatzStep^[H+b]) (3^s*u-1)=y ∧ oddMoves (3^s*u-1) (H+b)=b

theorem Near.cut (near : Near u R H y) (live : 3≤u) (odd : u%2=1)
    (hit : Hit u s y R t) :
    (t<2*s ∧ Early u y) ∨
      ∃ b≤H, s+b=R ∧ t=s+R+H ∧ Last u s y H b ∧ 3^R*u≤2^H*y+1 := by
  by_cases short : t<2*s
  · exact .inl ⟨short,early (by omega) short hit.1⟩
  right
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*s≤t)
  have high := live.trans (Nat.le_mul_of_pos_left u (by positivity : 0<3^s))
  have par := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=s)).mul (Nat.odd_iff.mpr odd))
  obtain ⟨go,paid⟩ := climb (by omega : 0<u) (le_refl s)
  rw [Nat.sub_self,pow_zero,one_mul] at go
  obtain ⟨reach,cap⟩ := hit
  rw [oddMoves_add,paid,show (collatzStep^[2*s]) (start u s)=3^s*u-1 by omega] at cap
  rw [Nat.add_comm,Function.iterate_add_apply,show (collatzStep^[2*s]) (start u s)=3^s*u-1 by omega] at reach
  have obs := envelope (by omega : (3^s*u-1)%2=0) j
  rw [Nat.sub_add_cancel (by omega : 1≤3^s*u),reach] at obs
  obtain ⟨eq,cost⟩ := near.lock obs cap high
  have lim := obs.pairs
  have floor := obs.floor
  rw [eq,←Nat.mul_assoc,←pow_add,Nat.add_comm _ s,cost] at floor
  have dur := Mirror.moves_le (3^s*u-1) j
  exact ⟨_,by omega,cost,by omega,by
    rw [Last,show H+oddMoves (3^s*u-1) j=j by omega];exact ⟨reach,rfl⟩,floor⟩

theorem arrives (pos : 0<u) (bill : s+b=R) (endpt : Last u s y H b) :
    Hit u s y R (s+R+H) := by
  have go := climb pos (le_refl s)
  have tip : (collatzStep^[2*s]) (start u s)=3^s*u-1 := by
    have h := go.1
    rw [Nat.sub_self,pow_zero,one_mul] at h;omega
  rw [Hit,show s+R+H=2*s+(H+b) by omega,oddMoves_add,go.2,tip,endpt.2,bill,
    Nat.add_comm (2*s),Function.iterate_add_apply,tip,endpt.1]
  exact ⟨rfl,le_rfl⟩

end CollatzMarks.Climbs
