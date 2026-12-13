import CollatzMarks.Mixed.Recurring

/-! Put every observation in the same integer units. Before the
forced run ends the formula is exact. In the next t shortcuts the
rounding term is strictly below 3^t, independently of the exponent. -/
namespace CollatzMarks.Spectrum
open ExitBudget AfterTurn
open private envelope growth count_le from CollatzMarks.Window

def start (u r : ℕ) := 2^r*u-1
def exitValue (u r : ℕ) := 3^r*u-1
def value (u r t i : ℕ) := 2^t*((shortcut^[i]) (start u r)+1)
def reading (u r t : ℕ) := value u r t (r+t)

variable {u r t i j k : ℕ}

theorem start_eq (pos : 0<u) (r : ℕ) : start u r+1=2^r*u :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos r) pos)

theorem exit_eq (pos : 0<u) (r : ℕ) : exitValue u r+1=3^r*u :=
  Nat.sub_add_cancel (Nat.mul_pos (by positivity) pos)

theorem rise (pos : 0<u) (h : i≤r) :
    (shortcut^[i]) (start u r)+1=2^(r-i)*(3^i*u) := by
  have eq : start u r+1=2^i*(2^(r-i)*u) := by
    rw [start_eq pos,←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le h]
  have step := growth (show 2^i∣start u r+1 from ⟨_,eq⟩)
  rw [eq] at step
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i)
  rw [step];ring

theorem terminal (pos : 0<u) (r : ℕ) : (shortcut^[r]) (start u r)=exitValue u r := by
  have h := rise (r:=r) pos le_rfl
  rw [Nat.sub_self,pow_zero,one_mul,←exit_eq pos] at h
  exact Nat.add_right_cancel h

theorem after (pos : 0<u) (r i : ℕ) :
    (shortcut^[r+i]) (start u r)=(shortcut^[i]) (exitValue u r) := by
  rw [Nat.add_comm,Function.iterate_add_apply,terminal pos]

theorem early (pos : 0<u) (h : i≤r) (t : ℕ) :
    value u r t i=2^(r+t-i)*3^i*u := by
  rw [value,rise pos h,show r+t-i=t+(r-i) by omega,pow_add]
  ring

theorem late (pos : 0<u) (h : r ≤ i) (le : i≤r+t) :
    ∃ b e : ℕ, r≤b ∧ b ≤ i ∧ e<3^t ∧
      value u r t i=2^(r+t-i)*3^b*u+e := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  have ls : s≤t := by omega
  let z := exitValue u r
  let a := (shortcutProfile s z).1
  let p := (shortcut^[s]) z
  have top : 0<3^a := by positivity
  have eq : z+1=3^r*u := exit_eq pos _
  obtain ⟨lo,hi⟩ := envelope s z
  change 3^a*(z+1) ≤ 2^s*(p+1) at lo
  change 2^s*(p+1) ≤ 3^a*z+3^s at hi
  have edge : 2^s*(p+1)<3^a*(z+1)+3^s := by
    rw [Nat.mul_add (3^a),Nat.mul_one];omega
  rw [eq,←Nat.mul_assoc,←pow_add] at lo edge
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lo
  have small : d<3^s := by omega
  refine ⟨a+r,2^(t-s)*d,by omega,Nat.add_le_add (count_le s z) le_rfl |>.trans_eq (Nat.add_comm _ _),?_,?_⟩
  · calc
      _ < 2^(t-s)*3^s := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos _)
      _ ≤ 3^(t-s)*3^s := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) _)
      _ = _ := by rw [←pow_add,Nat.sub_add_cancel ls]
  · rw [value,after pos,show r+t-(r+s)=t-s by omega]
    have shift : 2^t=2^(t-s)*2^s := by rw [←pow_add,Nat.sub_add_cancel ls]
    rw [shift,Nat.mul_assoc]
    change 2^(t-s)*(2^s*(p+1))=_
    rw [hd];ring

/-- The same loose range works on the entire rectangle, including
observations strictly before the end of the forced rise. -/
theorem bounds (pos : 0<u) (h : i≤r+t) :
    2^r*u≤value u r t i ∧ value u r t i≤3^(r+t)*u := by
  have eq := start_eq pos r
  have b := (envelope i (start u r)).2
  let z := (shortcut^[i]) (start u r)+1
  have hi : 2^i*z≤3^i*(2^r*u) := by
    rw [←eq,Nat.mul_add,Nat.mul_one]
    exact b.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0<3) (count_le i (start u r)))) _)
  constructor
  · by_cases pre : i≤r
    · rw [early pos pre]
      have gain := Nat.mul_le_mul_left (2^(r+t-i)) (Nat.pow_le_pow_left (by decide : 2≤3) i)
      rw [←pow_add,Nat.sub_add_cancel h] at gain
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide : 0<2)
        (Nat.le_add_right r t)).trans gain)
    obtain ⟨b,e,base,_,_,price⟩ := late pos (by omega : r ≤ i) h
    rw [price]
    have g := (Nat.pow_le_pow_left (by decide : 2≤3) r).trans
      (Nat.pow_le_pow_right (by decide : 0<3) base)
    exact Nat.le_add_right_of_le (Nat.mul_le_mul_right _ (g.trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))
  · have gain := Nat.mul_le_mul_right (3^i) (Nat.pow_le_pow_left (by decide : 2≤3) (r+t-i))
    rw [←pow_add,Nat.sub_add_cancel h] at gain
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos i)
    calc
      _ = 2^t*(2^i*z) := by unfold value;unfold z;ring
      _ ≤ 2^t*(3^i*(2^r*u)) := Nat.mul_le_mul_left _ hi
      _ = 2^i*((2^(r+t-i)*3^i)*u) := by
        have f : 2^i*2^(r+t-i)=2^(r+t) := by rw [←pow_add,Nat.add_sub_of_le h]
        rw [←Nat.mul_assoc (2^i),←Nat.mul_assoc (2^i),f,pow_add];ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ gain)

end CollatzMarks.Spectrum
