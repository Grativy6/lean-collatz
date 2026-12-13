import CollatzMarks.Mixed.Partners

/-! A meeting missed by the endpoint test must be isolated.
The allowance used to separate two exceptional records can be
much larger than the original shortcut allowance. -/
namespace CollatzMarks.Spectrum
variable {u r t w m T : ℕ}

theorem isolated (pos : 0<u) (time : 0<T) (budget : t≤T) (far : 20*T≤r)
    (hit : Slot u t r) (blind : ¬detects u t r=true) : SmallRemainder u T r := by
  obtain ⟨side,h,step,i,hi,j,hj,same⟩ := hit
  have fall : h≤r := by
    by_contra! big
    let p := start u r/2^h
    have small : p<u := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)).mpr
      rw [Nat.mul_comm]
      exact lt_of_lt_of_le (by have := start_eq pos r;omega : start u r<2^r*u)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) big.le))
    have eq : value u r T i=value (p+1) 0 T j := by
      rw [value,value,show start (p+1) 0=p by simp [start],same]
    have lower := (bounds pos (by omega : i≤r+T)).1
    have upper := (bounds (r:=0) (Nat.succ_pos p) (by omega : j≤0+T)).2
    rw [Nat.zero_add] at upper
    have high : 3^T<2^r := calc
      _ < (2^20)^T := Nat.pow_lt_pow_left (by decide) time.ne'
      _ = _ := (pow_mul (2:ℕ) 20 T).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) far
    have less := lt_of_le_of_lt (Nat.mul_le_mul_left _ small) (Nat.mul_lt_mul_of_pos_right high pos)
    exact less.not_ge (lower.trans (eq.le.trans upper))
  have change := drop_bits (r:=r) (k:=r-h) pos (by omega)
  rw [show r-(r-h)=h by omega] at change
  rw [change] at same
  refine unequal_clocks pos far (k:=r-h) (by omega) (by omega : i≤r+T)
    (by omega : j≤r-h+T) same ?_
  intro sync
  have last : atEnd u t r=atEnd u t (r-h) := by
    rw [←final_time pos,←final_time pos (r:=r-h)]
    calc
      _ = (shortcut^[r+t-i]) ((shortcut^[i]) (start u r)) := by
        rw [←Function.iterate_add_apply,Nat.sub_add_cancel hi]
      _ = _ := by
        rw [same,show r+t-i=r-h+t-j by omega,←Function.iterate_add_apply,Nat.sub_add_cancel hj]
  have dist := distance pos last
  apply blind
  simp only [detects,Bool.and_eq_true,List.any_eq_true,List.mem_range,beq_iff_eq,decide_eq_true_eq]
  exact ⟨side,h-1,by omega,by omega,by rwa [Nat.sub_add_cancel step]⟩

def Blank (u t w m : ℕ) := ∀ r, m≤r → r<m+w → ¬Slot u t r
def Blind (u t w m : ℕ) := ∀ r, m≤r → r<m+w → ¬detects u t r=true

theorem blocks (pos : 0<u) (time : 0<T) (budget : t≤T) (wide : w≤T) (far : 20*T≤m)
    (a : Blind u t w m) (b : Blind u t w (m+6*T)) :
    Blank u t w m ∨ Blank u t w (m+6*T) := by
  by_cases h : Blank u t w m
  · exact .inl h
  unfold Blank at h
  push Not at h
  obtain ⟨r,lo,hi,meet⟩ := h
  right
  intro s low high hit
  exact separated time (show r+5*T≤s by omega) (by omega)
    (isolated pos time budget (by omega) meet (a r lo hi))
    (isolated pos time budget (by omega) hit (b s low high))

theorem gaps_eight (res : u%8=5 ∨ u%8=7) (w a : ℕ) :
    ∃ m, a≤m ∧ Blank u 8 w m := by
  let T := w+8
  let m := a+20*T
  have time : 0<T := by unfold T;omega
  have budget : 8≤T := by unfold T;omega
  have wide : w≤T := by unfold T;omega
  have far : 20*T≤m := Nat.le_add_left ..
  have absent (k : ℕ) (lo : m≤k) : Blind u 8 w k :=
    fun _ hr _ => no_phase res (by omega)
  have ge : a≤m := Nat.le_add_right ..
  rcases blocks (by omega : 0<u) time budget wide far (absent m le_rfl)
    (absent _ (Nat.le_add_right ..)) with first|secondGap
  · exact ⟨m,ge,first⟩
  exact ⟨m+6*T,by omega,secondGap⟩

end CollatzMarks.Spectrum
