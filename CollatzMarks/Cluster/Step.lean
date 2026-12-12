import CollatzMarks.Rewind

/-! Group an initial odd run and its first even exit into one
ordinary-clock observation. All definitions include zero. -/
namespace CollatzMarks.Cluster

open private twos_pow from CollatzMarks.Trade

/-- At the first even value, z is the value plus one. There is one
extra odd update exactly when z is three modulo four. -/
def extra (z : ℕ) : ℕ := if z%4=1 then 0 else 1

def index (n : ℕ) : ℕ :=
  let (e,u) := Trade.twos (n+1)
  2*e + extra (3^e*u)

def jump (n : ℕ) : ℕ :=
  let (e,u) := Trade.twos (n+1)
  let z := 3^e*u
  (3^extra z*z-1)/4

theorem decode {n e u : ℕ} (fac : n+1=2^e*u) (odd : Odd u) :
    index n=2*e+extra (3^e*u) ∧ 4*jump n+1=3^extra (3^e*u)*(3^e*u) := by
  have h := Nat.odd_iff.mp ((show Odd ((3:ℕ)^e) from (by decide : Odd (3:ℕ)).pow).mul odd)
  simp only [index,jump,fac,twos_pow odd]
  constructor
  · trivial
  · unfold extra
    split <;> norm_num <;> omega

theorem rise {n e u : ℕ} (fac : n+1=2^e*u) (odd : Odd u) :
    (collatzStep^[2*e]) n + 1 = 3^e*u := by
  have h := Nat.odd_iff.mp ((show Odd ((3:ℕ)^e) from (by decide : Odd (3:ℕ)).pow).mul odd)
  have eq : 3^e*u-1+1=3^e*u := Nat.sub_add_cancel (by omega)
  suffices (collatzStep^[2*e]) n=3^e*u-1 by omega
  apply Rewind.through_odds
  rw [eq,fac];ring

theorem clock (n : ℕ) : (collatzStep^[index n+2]) n = jump n := by
  obtain ⟨e,u,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n+1≠0)
  obtain ⟨count,last⟩ := decode fac odd
  have h := Nat.odd_iff.mp ((show Odd ((3:ℕ)^e) from (by decide : Odd (3:ℕ)).pow).mul odd)
  have first := rise fac odd
  rw [count,Nat.add_assoc,Nat.add_comm,Function.iterate_add_apply]
  unfold extra at last ⊢
  split at last
  · rename_i a
    rw [if_pos a]
    norm_num at last
    change collatzStep (collatzStep ((collatzStep^[2*e]) n))=_
    simp only [collatzStep,Nat.even_iff]
    split_ifs <;> omega
  · rename_i a
    rw [if_neg a]
    norm_num at last
    change collatzStep (collatzStep (collatzStep ((collatzStep^[2*e]) n)))=_
    simp only [collatzStep,Nat.even_iff]
    split_ifs <;> omega

theorem reaches (n : ℕ) : ReachesOne (jump n) ↔ ReachesOne n := by
  rw [←clock,reachesOne_iterate_iff]

theorem small : jump 0=0 ∧ jump 1=2 ∧ jump 2=2 ∧ jump 4=1 := by decide +kernel

private theorem positive_step {x : ℕ} (a : 0<x) : 0<collatzStep x := by
  simp only [collatzStep,Nat.even_iff]
  split <;> omega

theorem positive {n : ℕ} (h : 0<n) : 0<jump n := by
  rw [←clock]
  suffices ∀ d : ℕ, 0<(collatzStep^[d]) n from this _
  intro d
  induction d with
  | zero => exact h
  | succ d ih => rw [Function.iterate_succ_apply'];exact positive_step ih

private theorem loop (d : ℕ) :
    (collatzStep^[d]) 1=1 ∨ (collatzStep^[d]) 1=4 ∨ (collatzStep^[d]) 1=2 := by
  induction d with
  | zero => exact .inl rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h|h|h <;> rw [h] <;> decide

/-- Grouping may skip the first visit to one. The grouped trajectory
reaches two exactly when the ordinary trajectory reaches one. -/
theorem target (n : ℕ) : ReachesOne n ↔ ∃ k, (jump^[k]) n=2 := by
  constructor
  · rintro ⟨d,hit⟩
    induction d using Nat.strongRecOn generalizing n with
    | ind d ih =>
      by_cases le : index n+2 ≤ d
      · have eq : (collatzStep^[d-(index n+2)]) (jump n)=1 := by
          rw [←clock,←Function.iterate_add_apply,Nat.sub_add_cancel le,hit]
        obtain ⟨k,hk⟩ := ih _ (by omega) _ eq
        exact ⟨k+1,by rw [Function.iterate_succ_apply,hk]⟩
      · have e : (collatzStep^[index n+2-d]) 1 = jump n := by
          rw [←hit,←Function.iterate_add_apply,Nat.sub_add_cancel (by omega),clock]
        obtain ⟨_,h1,_,h4⟩ := small
        rcases loop (index n+2-d) with h|h|h <;> rw [e] at h
        · exact ⟨2,by change jump (jump n)=2;rw [h,h1]⟩
        · exact ⟨3,by change jump (jump (jump n))=2;rw [h,h4,h1]⟩
        · exact ⟨1,h⟩
  · rintro ⟨k,hk⟩
    induction k generalizing n with
    | zero =>
      change n=2 at hk
      exact ⟨1,by rw [hk];decide⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      exact (reaches _).mp (ih _ hk)

end CollatzMarks.Cluster
