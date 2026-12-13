import CollatzMarks.Side.Landing

/-! Between the top and the fourth halving there is only one
possible side entrance for a checkpoint. The immediate predecessor
is odd and reads 1 modulo 12. Trace back one more step. -/
namespace CollatzMarks.Side
open Thin Entrance Reverse
variable {p x k t z r : ℕ}

private theorem unit (mark : p%12=5) (j : ℕ) : (collatzStep^[j]) p%3≠0 := by
  induction j with
  | zero => rw [Function.iterate_zero_apply];omega
  | succ j ih =>
    rw [Function.iterate_succ_apply',collatzStep]
    split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega

theorem back (mark : p%12=5) (no : x%12≠5) (hit : AtCost p x k) :
    AtCost p (2*x) k ∨ ∃ y, y%2=1 ∧ y%3≠0 ∧ 3*y+1=x ∧ AtCost p y (k-1) := by
  obtain ⟨j,eq,price⟩ := hit
  cases j with
  | zero => rw [Function.iterate_zero_apply] at eq;omega
  | succ j =>
    rw [Function.iterate_succ_apply',collatzStep] at eq
    rw [oddMoves,oddUpdate] at price
    split at eq
    · next h =>
      rw [Nat.even_iff] at h
      exact .inl ⟨j,by omega,by omega⟩
    next h =>
      rw [Nat.even_iff] at h
      rw [if_neg h] at price
      exact .inr ⟨_,by omega,unit mark j,eq,j,rfl,by omega⟩

theorem four_back (rem : z%9=2) (mark : p%12=5) (hit : AtCost p (16*z) k) :
    AtCost p (256*z) k ∨ ∃ u, 3*u+2=256*z ∧ AtCost p u (k-1) := by
  have a : AtCost p (32*z) k := by
    rcases back mark (by omega) hit with h|⟨u,_,_,eq,_⟩
    · rwa [show 2*(16*z)=32*z by ring] at h
    omega
  have b : AtCost p (64*z) k := by
    rcases back mark (by omega) a with h|⟨u,_,u3,eq,_⟩
    · rwa [show 2*(32*z)=64*z by ring] at h
    omega
  have c : AtCost p (128*z) k := by
    rcases back mark (by omega) b with h|⟨u,_,_,eq,_⟩
    · rwa [show 2*(64*z)=128*z by ring] at h
    omega
  rcases back mark (by omega) c with h|⟨u,odd,_,eq,enter⟩
  · exact .inl (by rwa [show 2*(128*z)=256*z by ring] at h)
  rcases back mark (by omega) enter with old|⟨v,_,_,bad,_⟩
  · exact .inr ⟨2*u,by omega,old⟩
  omega

def base (r t : ℕ) := high r t/256

theorem top (long : 3≤r) (s : selected r k t) :
    high r t=256*base r t ∧ base r t%9=2 := by
  have w : 8≤width r := by unfold width;omega
  have div : 256∣high r t := (pow_dvd_pow 2 w).trans ⟨_,(shape s).1⟩
  have eq : high r t=256*base r t := (Nat.mul_div_cancel' div).symm
  have h : 9∣3^r*(turn t+1) := dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : 2≤r)) _
  rw [←height (run s)] at h
  have := ((by decide : Nat.Coprime 9 2).pow_right _).dvd_of_dvd_mul_left h
  exact ⟨eq,by omega⟩

theorem halved (long : 3≤r) (s : selected r k t) (i a : ℕ) (mul : 2^i*a=256) :
    (collatzStep^[20+2*r+i]) (home t)=a*base r t ∧
    oddMoves (home t) (20+2*r+i)=8+r := by
  have eq : (collatzStep^[20+2*r]) (home t)=2^i*(a*base r t) := by
    rw [←Nat.mul_assoc,mul]
    exact (top long s).1
  rw [oddMoves_add,(price_point (run s)).2,Nat.add_comm (20+2*r),Function.iterate_add_apply,
    eq,halve_pow,oddMoves_halves,Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem missed (long : 3≤r) (s : selected r k t) (small : p<home t) (mark : p%12=5) :
    ¬Seen p (home t) (6+k) (20+2*r+4) := by
  obtain ⟨cap,rem⟩ := top long s
  have bal := height (run s)
  rw [cap] at bal
  obtain ⟨go,bill⟩ := halved long s 4 16 (by decide)
  rw [at_last,go,bill]
  intro hit
  rcases four_back rem mark hit with backTop|⟨u,eq,j,arrive,price⟩
  · apply (delayed s).1 p small mark
    rw [at_last,(price_point (run s)).2]
    change AtCost p (high r t) _
    rwa [cap]
  obtain ⟨m,time,reach⟩ := AfterTurn.finish (by omega : u%3≠1) arrive
  change m+odds m p=j at time
  rw [←time,(Incoming.profile_bill ..).1] at price
  have scale : 3*(2^r*(u+1))=3^r*(turn t+1) := by
    rw [Nat.mul_left_comm,show 3*(u+1)=256*base r t+1 by omega,bal]
  exact no_entrance (by unfold input turn;omega) (run s) long scale
    (by unfold home at small;unfold input;omega) mark reach (by omega) (cost_free s)

end CollatzMarks.Side
