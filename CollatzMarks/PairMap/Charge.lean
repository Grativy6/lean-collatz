import CollatzMarks.PairMap.Density
import CollatzMarks.Roll.PairReturn
import CollatzMarks.RunPair

/-! For the ordinary partner (3w-1)/4 a meeting which extends to its
neighbours has two exact clock differences. On convergent starts the
single signed integer t - 3·oddMoves detects both differences. -/
namespace CollatzMarks.PairMap
open Reverse
open private unique_time from CollatzMarks.Roll.PairReturn

variable {x y i j m : ℕ}

theorem Balanced.meet {A B : ℕ} (ok : Balanced A B x y) : Meet x y := by
  obtain ⟨i,j,_,_,_,go,_⟩ := ok
  exact ⟨i,j,go⟩

/-- Equal rates fix the difference in odd moves as well as the time shift. -/
theorem partner_iff (pos : 0<m) (x y : ℕ) :
    Balanced (4*m) (3*m) x y ↔ ∃ i j : ℕ, (collatzStep^[i]) x=(collatzStep^[j]) y ∧
      i=j+3 ∧ oddMoves x i=oddMoves y j+1 := by
  have eq (i j h : ℕ) : rate (4*m) x i h=rate (3*m) y j h ↔
      6^(oddMoves x i)*2^(h+1-i+3)=6^(oddMoves y j+1)*2^(h+1-j) := by
    have a : 2*rate (4*m) x i h=6^(oddMoves x i)*2^(h+1-i+3)*m := by
      unfold rate;rw [pow_add];ring
    have b : 2*rate (3*m) y j h=6^(oddMoves y j+1)*2^(h+1-j)*m := by
      unfold rate;rw [pow_succ];ring
    constructor
    · intro same
      exact Nat.eq_of_mul_eq_mul_right pos (a.symm.trans (by rw [same,b]))
    intro same
    exact Nat.eq_of_mul_eq_mul_left (show 0<2 by decide) (by rw [a,b,same])
  constructor
  · rintro ⟨i,j,h,hi,hj,hit,rates⟩
    have rel := (eq i j h).mp rates
    have clock := unique_time rel
    rw [clock] at rel
    exact ⟨i,j,hit,by omega,Nat.pow_right_injective (by decide : 1<6)
      (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) rel)⟩
  rintro ⟨i,j,hit,time,moves⟩
  exact ⟨i,j,i,le_rfl,by omega,hit,(eq i j i).mpr
    (by rw [moves,show i+1-i+3=i+1-j by omega])⟩

def charge (x t : ℕ) : ℤ := (t:ℤ)-3*(oddMoves x t:ℤ)

private theorem laps (t : ℕ) : (collatzStep^[3*t]) 1=1 ∧ oddMoves 1 (3*t)=t := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [Nat.mul_succ,oddMoves_add,ih.1,ih.2,Function.iterate_add_apply,
      show (collatzStep^[3]) 1=1 by decide,ih.1]
    exact ⟨rfl,rfl⟩

private theorem loop {t : ℕ} (one : (collatzStep^[t]) 1=1) : t=3*oddMoves 1 t := by
  induction t using Nat.strong_induction_on with
  | h t rec =>
    by_cases small : t<3
    · interval_cases t <;> first | rfl | contradiction
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3≤t)
    rw [Nat.add_comm,Function.iterate_add_apply,show (collatzStep^[3]) 1=1 by decide] at one
    have := rec s (by omega) one
    rw [oddMoves_add,show (collatzStep^[3]) 1=1 by decide,show oddMoves 1 3=1 by decide]
    omega

/-- The chosen visit to 1 need not be the first. -/
theorem charge_unique (u : (collatzStep^[i]) x=1) (v : (collatzStep^[j]) x=1) :
    charge x i=charge x j := by
  wlog le : i≤j generalizing i j
  · exact (this v u (by omega)).symm
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm,Function.iterate_add_apply,u] at v
  have := loop v
  unfold charge
  rw [oddMoves_add,u]
  omega

theorem charge_iff (pos : 0<m) (u : (collatzStep^[i]) x=1) (v : (collatzStep^[j]) y=1) :
    Balanced (4*m) (3*m) x y ↔ charge x i=charge y j := by
  rw [partner_iff pos]
  constructor
  · rintro ⟨a,b,meet,time,moves⟩
    obtain ⟨s,hit⟩ := (reachesOne_iterate_iff x a).mpr ⟨i,u⟩
    have l : (collatzStep^[a+s]) x=1 := by rw [Nat.add_comm,Function.iterate_add_apply,hit]
    have r : (collatzStep^[b+s]) y=1 := by rw [Nat.add_comm,Function.iterate_add_apply,←meet,hit]
    rw [charge_unique u l,charge_unique v r]
    unfold charge
    rw [oddMoves_add,oddMoves_add,meet]
    omega
  intro equal
  unfold charge at equal
  refine ⟨i+3*(oddMoves y j+1),j+3*oddMoves x i,?_,by omega,?_⟩
  · rw [Nat.add_comm i,Nat.add_comm j,Function.iterate_add_apply,Function.iterate_add_apply
      collatzStep _ j,u,v,(laps _).1,(laps _).1]
  rw [oddMoves_add,oddMoves_add,u,v,(laps _).2,(laps _).2]
  omega

/-- The remaining obligation concerns the supplied parameter on the
exceptional set. Constructing hits on refinements does not discharge it. -/
theorem remaining : CollatzTarget ↔ ∀ n : ℕ, n%4=3 →
    ¬Bounded 4 3 n (RunPair.partner n) → Meet n (RunPair.partner n) := by
  rw [RunPair.collatz_iff_partner]
  refine ⟨fun all n res _ => all n res,fun rest n res => ?_⟩
  by_cases ok : Bounded 4 3 n (RunPair.partner n)
  · exact ok.balanced.meet
  exact rest n res ok

end CollatzMarks.PairMap
