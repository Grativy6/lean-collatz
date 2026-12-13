import CollatzMarks.PairArrival.Word
import CollatzMarks.ExitBudget.Toll
import CollatzMarks.Mirror.Margin

/-! Compress a visit anywhere on a long initial run to the first
few steps. The partner is fixed throughout. Halvings have no cap. -/
namespace CollatzMarks.Entrance
open Reverse Mirror PairArrival ExitBudget
open private raised from CollatzMarks.ExitBudget.Carry
variable {k n p d r m i j a x : ℕ}

def AtCost (p x a : ℕ) := ∃ j, (collatzStep^[j]) p=x ∧ oddMoves p j≤a

def Seen (p n d H : ℕ) :=
  ∃ i≤H, AtCost p ((collatzStep^[i]) n) (oddMoves n i+d)

theorem at_last : Seen p n d i ↔ AtCost p ((collatzStep^[i]) n) (oddMoves n i+d) := by
  constructor
  · rintro ⟨j,le,t,hit,paid⟩
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le le
    refine ⟨t+u,?_,?_⟩
    · rw [Nat.add_comm t u,Nat.add_comm j u,Function.iterate_add_apply,
        Function.iterate_add_apply,hit]
    rw [oddMoves_add,oddMoves_add,hit];omega
  exact fun h => ⟨_,le_rfl,h⟩

theorem Seen.extend (h : Seen p n d i) (le : i≤j) : Seen p n d j := by
  obtain ⟨b,lo,yes⟩ := h
  exact ⟨b,lo.trans le,yes⟩

theorem blocks (small : p<k) : Stops k a x p ↔ ¬AtCost p x a := by
  constructor
  · rintro h ⟨j,e,c⟩
    exact small.not_ge (h j e c)
  exact fun h j e c => (h ⟨j,e,c⟩).elim

theorem last_even (small : p<n) (run : 2^(r+1)∣n+1) :
    Seen p n d (2*(r+1)) ↔ Seen p n d (2*r+1) := by
  refine ⟨?_,fun h => h.extend (by omega)⟩
  have ge := raised run
  obtain ⟨_,_,even,rem⟩ := branch run
  have bill : oddMoves n (2*(r+1))=oddMoves n (2*r+1) := by
    rw [show 2*(r+1)=2*r+1+1 by omega,oddMoves,even,oddUpdate,if_pos (by omega),add_zero]
  rw [at_last,at_last,even,bill]
  exact fun yes => by
    by_contra no
    exact (blocks small).mp (((blocks small).mpr no).halve ge (.inr rem)) yes

theorem previous (small : p<n) (run : 2^(r+1)∣n+1)
    (toll : ¬Possible false (r+1) d) :
    Seen p n d (2*(r+1)) ↔ Seen p n d (2*r) := by
  refine ⟨?_,fun h => h.extend (by omega)⟩
  rw [last_even small run,at_last,at_last]
  have earlier := (pow_dvd_pow 2 (Nat.le_succ r)).trans run
  have ge := raised earlier
  obtain ⟨odd,rel,_,_⟩ := branch run
  rw [oddMoves,rise_count earlier,oddUpdate,if_neg (by omega),Function.iterate_succ_apply',
    collatzStep,if_neg (by rw [Nat.even_iff];omega),show r+1+d=r+d+1 by omega]
  intro yes
  by_contra no
  have side : Stops n (r+d+1) (2*(3*(collatzStep^[2*r]) n+1)) p := by
    intro j hit cost
    apply False.elim
    apply toll
    exact charges (by omega) run small (t:=j) (by rw [hit,rel];ring) (by omega)
  exact (blocks small).mp (((blocks small).mpr no).join side ge) yes

theorem compress (small : p<n) (run : 2^r∣n+1) (pos : 0<m)
    (long : m≤r) (toll : ¬Possible false (m+1) d) :
    Seen p n d (2*r) ↔ Seen p n d (2*m-1) := by
  induction r,long using Nat.le_induction with
  | base =>
    obtain ⟨b,rfl⟩ : ∃ b, m=b+1 := ⟨m-1,by omega⟩
    rw [last_even small run,show 2*(b+1)-1=2*b+1 by omega]
  | succ i le ih =>
    have no : ¬Possible false (i+1) d := fun h => toll (shorten (by omega) (by omega) h)
    rw [previous small run no,ih ((pow_dvd_pow 2 (Nat.le_succ i)).trans run)]

theorem finite_prefix (d : ℕ) : ∃ m, 0<m ∧ ¬Possible false (m+1) d := by
  obtain ⟨R,high⟩ := unbounded_margin d
  refine ⟨R+1,by omega,?_⟩
  rintro ⟨_,w,p,j,small,_,long,fresh,cost⟩
  have := high _ (by omega) w p j small long fresh
  omega

end CollatzMarks.Entrance
