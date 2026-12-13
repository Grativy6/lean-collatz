import CollatzMarks.Full158.Transfer

/-! Test only mirror lengths and starting offsets that the total
cost can pay for. Each of the finite tests represents a full class
of possible visitor paths. -/
namespace CollatzMarks.Full158
open ClockGap Thin First158
variable {a r h v j x c y : ℕ}

def bound (r h : ℕ) := Nat.sqrt (2^(156+2*h-r))

def passes (r h a : ℕ) :=
  let z := mirror (r+h) a
  let j := r-z.1
  decide (a < 5 ∨ a%2=0 ∨ a%3=0 ∨ z.2 ≤ 1 ∨ odds 78 (prior j z.2) ≠ j)

def testRow (r : ℕ) :=
  (List.range 11).all fun h =>
    (List.range (bound r h + 1)).all fun a => passes r h a

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
set_option Elab.async false in
theorem rows (i : Fin 17) : testRow (156+i.val)=true := by
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem radius (cost : 2^(3*r)*price a ≤ 2^(2*v+156))
    (pos : 5 ≤ a) (large : 156 ≤ r) (small : v ≤ r+10) :
    156 ≤ r ∧ r ≤ 172 ∧ r ≤ v ∧ a ≤ bound r (v-r) := by
  have lo : 2^4 ≤ price a :=
    (Nat.mul_le_mul (by omega : 4 ≤ a) (by omega : 4 ≤ a)).trans (at_least a)
  have floor := (Nat.mul_le_mul_left (2^(3*r)) lo).trans cost
  rw [←pow_add] at floor
  have depth := ordered floor
  refine ⟨large,by omega,by omega,Nat.le_sqrt.mpr ?_⟩
  apply (at_least a).trans
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (3*r))
  rw [←pow_add,show 3*r+(156+2*(v-r)-r)=2*v+156 by omega]
  exact cost

theorem no_window (profile : mirror v a=(r-j,c)) (hit : 3^j*(x+c)=2^78*y+1)
    (count : odds 78 x=j) (live : 2 ≤ c) (low : c < modulus) (cap : j ≤ 78)
    (pos : 5 ≤ a) (odd : a%2=1) (unit : a%3≠0)
    (cost : 2^(3*r)*price a ≤ 2^(2*v+156)) (large : 156 ≤ r) (small : v ≤ r+10) :
    False := by
  obtain ⟨_,top,len,size⟩ := radius cost pos large small
  have cert : testRow r=true := by
    have h := rows ⟨r-156,by omega⟩
    change testRow (156+(r-156))=true at h
    rwa [Nat.add_sub_of_le large] at h
  have row := List.all_eq_true.mp cert (v-r) (List.mem_range.mpr (by omega))
  have check := List.all_eq_true.mp row a (List.mem_range.mpr (by omega))
  rw [passes,Nat.add_sub_of_le len,profile] at check
  dsimp only at check
  rw [show r-(r-j)=j by omega,First158.read hit low,count] at check
  have := of_decide_eq_true check
  omega

end CollatzMarks.Full158
