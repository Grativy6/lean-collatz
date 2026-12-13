import CollatzMarks.Mixed.Slots

/-! For large odd cores, a common observation inside the two
rectangles forces equality at their last corners. The extra times
need not be chosen in advance or assumed equal. -/
namespace CollatzMarks.Spectrum
open private power_cancel from CollatzMarks.Mixed.Remainder
open private profile_end from CollatzMarks.Window

def atEnd (u t r : ℕ) := (shortcutProfile t (exitValue u r)).2
def detects (u t r : ℕ) :=
  (exitValue u r%4 == 2) &&
    (List.range t).any fun h => decide (h < r) && (atEnd u t r == atEnd u t (r-(h+1)))

variable {u r t i j k h : ℕ}

theorem final_time (pos : 0<u) (t r : ℕ) :
    (shortcut^[r+t]) (start u r)=atEnd u t r := by
  rw [after pos,atEnd,profile_end]

theorem equal_corners (large : 3^t≤u) (hi : i≤r+t) (hj : j≤k+t)
    (meet : (shortcut^[i]) (start u r)=(shortcut^[j]) (start u k)) :
    atEnd u t r=atEnd u t k := by
  have pos : 0<u := lt_of_lt_of_le (by positivity) large
  obtain ⟨a,e,_,lt,_,first⟩ := frame pos hi
  obtain ⟨b,f,_,lt',_,last⟩ := frame pos hj
  have eq : value u r t i=value u k t j := by rw [value,value,meet]
  rw [first,last] at eq
  have left : 2^(r+t-i)*3^a*u+e ≡ e [MOD u] :=
    Nat.add_modEq_right_iff.mpr (dvd_mul_left ..)
  have right : 2^(k+t-j)*3^b*u+f ≡ f [MOD u] :=
    Nat.add_modEq_right_iff.mpr (dvd_mul_left ..)
  rw [eq] at left
  have same := (left.symm.trans right).eq_of_lt_of_lt (lt.trans_le large) (lt'.trans_le large)
  rw [same] at eq
  have le := power_cancel pos (Nat.add_right_cancel eq)
  rw [←final_time pos,←final_time pos (r:=k)]
  calc
    _ = (shortcut^[r+t-i]) ((shortcut^[i]) (start u r)) := by
      rw [←Function.iterate_add_apply,Nat.sub_add_cancel hi]
    _ = _ := by rw [meet,le,←Function.iterate_add_apply,Nat.sub_add_cancel hj]

theorem distance (pos : 0<u) (same : atEnd u t r=atEnd u t k) : r≤k+t := by
  have eq : reading u r t=reading u k t := by
    unfold reading value
    rw [final_time pos,final_time pos,same]
  obtain ⟨b,e,lo,_,_,price⟩ := late (r:=r) (t:=t) (i:=r+t) pos (by omega) le_rfl
  have cheap : 3^r*u≤reading u r t := by
    unfold reading;rw [price]
    exact Nat.le_add_right_of_le (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_right (by decide : 0<3) lo).trans
        (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))
  have cap := (bounds (r:=k) (t:=t) (i:=k+t) pos le_rfl).2
  by_contra! late
  exact (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (by decide : 1<3) late) pos).not_ge (cheap.trans (eq.le.trans cap))

theorem complete (large : 3^t≤u) (tall : 3^t<2^r) :
    Slot u t r ↔ detects u t r=true := by
  have pos : 0<u := lt_of_lt_of_le (by positivity) large
  simp only [detects,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨side,h,positive,i,hi,j,hj,hit⟩
    by_cases le : h≤r
    · have fall := drop_bits (r:=r) (k:=r-h) pos (by omega)
      rw [show r-(r-h)=h by omega] at fall
      rw [fall] at hit
      have last := equal_corners large hi hj hit
      have bound := distance pos last
      exact ⟨side,h-1,by omega,by omega,by rwa [Nat.sub_add_cancel positive]⟩
    let p := start u r/2^h
    have small : p<u := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)).mpr
      rw [Nat.mul_comm]
      exact lt_of_lt_of_le (by have := start_eq pos r;omega : start u r<2^r*u)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))
    have same : value u r t i=value (p+1) 0 t j := by
      rw [value,value,show start (p+1) 0=p by simp [start],hit]
    have lt : 3^(0+t)*(p+1)<2^r*u := by
      rw [Nat.zero_add]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ small) (Nat.mul_lt_mul_of_pos_right tall pos)
    exact (lt.not_ge ((bounds pos hi).1.trans (same.le.trans
      (bounds (i:=j) (r:=0) (t:=t) (Nat.succ_pos p) (by omega)).2))).elim
  rintro ⟨side,i,_,le,same⟩
  refine ⟨side,i+1,by omega,r+t,le_rfl,r-(i+1)+t,le_rfl,?_⟩
  have fall := drop_bits (r:=r) (k:=r-(i+1)) pos (by omega)
  rw [show r-(r-(i+1))=i+1 by omega] at fall
  rw [fall,final_time pos,final_time pos,same]

end CollatzMarks.Spectrum
