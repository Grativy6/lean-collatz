import CollatzMarks.Seventh.Scale

/-! Screen the possible halving counts before checking an orbit.
An entry (b,c) asks whether a visitor reaches 2^b n+c in the old
inverse tree. The stored list can include redundant paths. -/
namespace CollatzMarks.Seventh
open Across Fifth

abbrev Rules := List (ℕ × ℕ)
def one : Rules := [(3,9),(5,37),(6,77),(5,43),(6,87)]
def other : Rules := [(6,113),(5,57),(7,229)]
def narrow : Rules := [(1,7),(5,117),(7,469),(2,15),(6,245)]

def Enter (n : ℕ) (rules : Rules) :=
  ∃ p ∈ rules, Reach p.1 0 (2^p.1*n+p.2)

def Tested (a b c d : ℕ) (rules : Rules) :=
  ∃ p ∈ rules, p.1=b ∧ a*p.2+d=2^b*c

instance (a b c d : ℕ) (rules : Rules) : Decidable (Tested a b c d rules) := by
  unfold Tested;infer_instance

private theorem use_test {n y a b c d : ℕ} {rules : Rules}
    (pos : 0<a) (mark : n%12=5) (odd : y%2=1)
    (eq : a*y+d=2^b*(a*n+c)) (hit : Reach b 0 y)
    (ok : accepts a b c d=true → Tested a b c d rules) : Enter n rules := by
  obtain ⟨⟨k,v⟩,mem,rfl,h⟩ := ok (test mark odd (bounds hit).1 eq)
  refine ⟨(k,v),mem,?_⟩
  have value : 2^k*n+v=y := by
    change a*v+d=2^k*c at h
    change a*y+d=2^k*(a*n+c) at eq
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [Nat.mul_add]
    rw [Nat.mul_add (2^_) (a*n),Nat.mul_left_comm (2^_) a] at eq
    omega
  change Reach k 0 (2^k*n+v)
  rwa [value]

theorem pair_test : ∀ r ∈ List.range 10, ∀ s ∈ List.range 9,
    2≤r → 1≤s → r+s≤10 →
    accepts 9 (r+s-3) 35 (3+2^s)=true → Tested 9 (r+s-3) 35 (3+2^s) narrow := by
  decide +kernel

theorem triple_test : ∀ p ∈ [(37,one),(49,other)], ∀ r ∈ List.range 8,
    ∀ s ∈ List.range 9, ∀ t ∈ List.range 9, 1≤s → 1≤t → r+s+t≤9 →
    accepts 27 (r+s+t-2) p.1 (9+3*2^t+2^(s+t))=true →
    Tested 27 (r+s+t-2) p.1 (9+3*2^t+2^(s+t)) p.2 := by
  decide +kernel

theorem read_pair {n : ℕ} (mark : n%12=5)
    (route : ∃ r s y, Pair n r s y ∧ Comes n 12 y) : Enter n narrow := by
  obtain ⟨r,s,y,door,yes⟩ := route
  have hit := pair_gain mark door yes
  have cap := (bounds hit).2.2
  obtain ⟨a,b,eq⟩ := pair_scale door
  rw [Nat.add_assoc] at eq
  exact use_test (by decide : 0<9) mark door.1 eq hit
    (pair_test r (List.mem_range.mpr (by omega)) s (List.mem_range.mpr (by omega)) a b (by omega))

theorem read_triple {n c : ℕ} {rules : Rules} (mark : n%12=5)
    (arm : (c,rules) ∈ [(37,one),(49,other)])
    (route : ∃ r s t z, Triple n c r s t z ∧ Comes n 12 z) : Enter n rules := by
  have lo : 37≤c := by simp at arm;omega
  obtain ⟨r,s,t,z,door,yes⟩ := route
  have hit := triple_gain mark lo door yes
  have cap := (bounds hit).2.2
  obtain ⟨a,b,eq⟩ := triple_scale door
  rw [Nat.add_assoc (27*z) 9,Nat.add_assoc (27*z)] at eq
  exact use_test (by decide : 0<27) mark door.1 eq hit
    (triple_test _ arm r (List.mem_range.mpr (by omega)) s (List.mem_range.mpr (by omega))
      t (List.mem_range.mpr (by omega)) a b (by omega))

end CollatzMarks.Seventh
