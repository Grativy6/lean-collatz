import CollatzMarks.Mixed.Slope

/-! Test an observation at the top of either initial run using
only the incoming odd allowance and a ternary residue. -/
namespace CollatzMarks.Entrance
open Mirror Incoming Reverse AfterTurn IntervalMap ExitBudget Thin
open private envelope from CollatzMarks.Window
variable {k n d m c s y : ℕ}

def Sender (k y a : ℕ) := ∃ p>0, p<k ∧ AtCost p y a

private theorem fuel (pos : 0<c) (hi : 3^m*c*2^s<2^m*3^y) (le : y≤m+d) :
    s≤2*(m+d) := by
  have cmp : 2^m≤3^m*c := (Nat.pow_le_pow_left (by decide : 2≤3) _).trans
    (Nat.le_mul_of_pos_right _ pos)
  have strict := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ cmp) hi)
  have bound : 2^s < 2^(2*(m+d)) := by
    rw [pow_mul]
    exact strict.trans_le ((Nat.pow_le_pow_right (by decide : 0<3) le).trans
      (Nat.pow_le_pow_left (by decide) _))
  exact Nat.le_of_not_gt (fun h => bound.not_ge (Nat.pow_le_pow_right (by decide) h.le))

theorem meter (pos : 0<c) (size : 6^d≤k) (res : y%3≠1)
    (height : 2^m*(y+1)=3^m*(c*(k+1))) :
    Sender k y (m+d) ↔ Wins y (m+d) (3^m*c) (2^m) (2*(m+d)) := by
  constructor
  · rintro ⟨p,hp,small,j,hit,bill⟩
    obtain ⟨s,len,reach⟩ := finish res hit
    have paid := (profile_bill s p).1
    unfold odds at paid
    rw [len] at paid
    have cost : odds s p≤m+d := paid.ge.trans bill
    have gain := advantage pos height size small reach cost
    exact ⟨p,hp,s,fuel pos gain cost,reach,cost,gain⟩
  rintro ⟨p,hp,s,_,hit,cost,gain⟩
  have low := (envelope s p).1
  rw [hit] at low
  change 3^(odds s p)*(p+1)≤_ at low
  have strict : 2^m*3^(odds s p)*(p+1)<2^m*3^(odds s p)*(k+1) := calc
    _ ≤ 2^m*(2^s*(y+1)) := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ low
    _ = 3^m*c*2^s*(k+1) := by rw [Nat.mul_left_comm,height];ring
    _ < _ := Nat.mul_lt_mul_of_pos_right gain (by omega)
  have lt := Nat.lt_of_mul_lt_mul_left strict
  obtain ⟨price,reach⟩ := profile_bill s p
  exact ⟨p,hp,by omega,_,reach.trans hit,price.le.trans cost⟩

def column (m d c k : ℕ) := (endValue (c*(k+1)-1) m)%3^(m+d)

def test (m d c k : ℕ) :=
  smaller (column m d c k) (m+d) (3^m*c) (2^m) (2*(m+d))

theorem arrive (pos : 0<c) (size : 6^d≤k) (active : 0<m)
    (scale : n+1=c*(k+1)) (run : 2^m∣n+1) :
    Sender k (endValue n m) (m+d) ↔ test m d c k=true := by
  have height : 2^m*(endValue n m+1)=3^m*(c*(k+1)) := by rw [←scale];exact row run
  have ge : n≤endValue n m := by
    have := Nat.mul_le_mul_right (n+1) (Nat.pow_le_pow_left (by decide : 2≤3) m)
    rw [←row run] at this
    have := Nat.le_of_mul_le_mul_left this (Nat.two_pow_pos _)
    unfold endValue;omega
  have large := Nat.le_mul_of_pos_left (k+1) pos
  have positive : 0<endValue n m := by have := lt_of_lt_of_le (by positivity) size;omega
  have rem : endValue n m%3≠1 := by
    obtain ⟨v,eq⟩ := run
    have hd := end_eq eq
    have := dvd_mul_of_dvd_left (dvd_pow_self 3 active.ne') v
    omega
  have same : c*(k+1)-1=n := by omega
  rw [meter pos size rem height,test,column,same]
  exact (semantics positive (Nat.mod_add_div _ (3^(m+d))).symm).symm

theorem column_eq {b : ℕ} (same : k ≡ b [MOD 3^d]) (u v : ℕ)
    (first : c*(k+1)=2^m*u) (second : c*(b+1)=2^m*v) (pos : 0<c) :
    column m d c k=column m d c b := by
  have eq := (same.add_right 1).mul_left c
  rw [first,second] at eq
  have co : Nat.Coprime (3^d) (2^m) := ((by decide : Nat.Coprime 3 2).pow_left d).pow_right m
  have share := (Nat.ModEq.cancel_left_of_coprime co eq).mul_left' (3^m)
  have a := end_eq (show c*(k+1)-1+1=2^m*u from
    (Nat.sub_add_cancel (Nat.mul_pos pos (Nat.succ_pos k))).trans first)
  have z := end_eq (show c*(b+1)-1+1=2^m*v from
    (Nat.sub_add_cancel (Nat.mul_pos pos (Nat.succ_pos b))).trans second)
  rw [←pow_add,←a,←z] at share
  exact share.add_right_cancel' 1

end CollatzMarks.Entrance
