import CollatzMarks.Mixed.ScaleWindow

/-! A record among equally delayed observations is a concrete
obstruction to rejoining any previous member at aligned times. -/
namespace CollatzMarks.Spectrum
variable {u r k t i j : ℕ}

def High (u t r : ℕ) := ∀ k<r, reading u k t < reading u r t

def Hit (u t r : ℕ) :=
  ∃ k<r, ∃ i≤r+t, ∃ j≤k+t, (shortcut^[i]) (start u r)=(shortcut^[j]) (start u k)

theorem record_above (pos : 0<u) (t m : ℕ) :
    ∃ r, m≤r ∧ r≤m+t ∧ High u t r := by
  let goal := 3^(m+t)*u
  have ok : goal≤reading u (m+t) t := by
    obtain ⟨b,e,h,_,_,eq⟩ := late (r:=m+t) (t:=t) (i:=m+t+t) pos (by omega) le_rfl
    unfold reading
    rw [eq]
    exact Nat.le_add_right_of_le (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_right (by decide : 0<3) h).trans
        (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))
  have exists_level : ∃ r, goal≤reading u r t := ⟨m+t,ok⟩
  let r := Nat.find exists_level
  have hr : goal≤reading u r t := Nat.find_spec exists_level
  refine ⟨r,?_,Nat.find_min' exists_level ok,?_⟩
  · by_contra! low
    have hi := (bounds (r:=r) (t:=t) (i:=r+t) pos le_rfl).2
    have lt : 3^(r+t)*u<goal := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1<3) (by omega)) pos
    exact lt.not_ge (hr.trans hi)
  intro k lt
  exact (lt_of_not_ge (Nat.find_min exists_level lt)).trans_le hr

private theorem bridge {v : ℕ} (side : v%4=2) :
    (shortcut^[2]) v=(shortcut^[2]) (3*v+2) := by
  change shortcut (shortcut v)=shortcut (shortcut (3*v+2))
  simp only [shortcut];split_ifs <;> omega

theorem hard (odd : u%2=1) (old : 0<r) (two : 2≤t) (fresh : High u t r) :
    exitValue u r%4=2 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero old.ne'
  have pos : 0<u := by omega
  have prev := exit_eq pos d
  have last := exit_eq pos (d+1)
  rw [pow_succ',Nat.mul_assoc,←prev] at last
  have parity := Nat.odd_iff.mp (((show Odd (3:ℕ) by decide).pow (n:=d)).mul
    (Nat.odd_iff.mpr odd))
  by_contra bad
  change exitValue u (d+1)%4≠2 at bad
  have side : exitValue u d%4=2 := by omega
  have eq : exitValue u (d+1)=3*exitValue u d+2 := by omega
  have rise := fresh d (by omega)
  unfold reading value at rise
  rw [after pos,after pos,eq] at rise
  have same : (shortcut^[t]) (exitValue u d)=(shortcut^[t]) (3*exitValue u d+2) := by
    obtain ⟨a,rfl⟩ : ∃ a, t=a+2 := ⟨t-2,by omega⟩
    conv_lhs => rw [Function.iterate_add_apply,bridge side]
    conv_rhs => rw [Function.iterate_add_apply]
  rw [same] at rise;omega

theorem misaligned (fresh : High u t r) (lower : k<r) (a : i≤r+t) (b : j≤k+t)
    (hit : (shortcut^[i]) (start u r)=(shortcut^[j]) (start u k)) :
    r+t-i≠k+t-j := by
  intro wait
  have same : (shortcut^[r+t]) (start u r)=(shortcut^[k+t]) (start u k) := calc
    _ = (shortcut^[r+t-i]) ((shortcut^[i]) (start u r)) := by
      rw [←Function.iterate_add_apply,Nat.sub_add_cancel a]
    _ = _ := by rw [hit,wait,←Function.iterate_add_apply,Nat.sub_add_cancel b]
  have lt := fresh k lower
  unfold reading value at lt
  rw [same] at lt;omega

end CollatzMarks.Spectrum
