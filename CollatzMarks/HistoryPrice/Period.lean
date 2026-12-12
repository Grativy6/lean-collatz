import CollatzMarks.HistoryPrice.TwoSwapTest

/-! The decision, not the identity of a cheaper ancestor, descends
to low digits of the original n. -/
namespace CollatzMarks.Receiver
open Origin Cluster Wide

private theorem transport {m L r a y : ℕ} (pos : r<m)
    (same : m*a+r ≡ y [MOD m*L]) :
    y=m*(y/m)+r ∧ a≡y/m [MOD L] := by
  have eq := same.of_dvd (dvd_mul_right m L)
  rw [Nat.ModEq,Nat.mul_add_mod,Nat.mod_eq_of_lt pos] at eq
  have digit := congrArg (· / m) (show (m*a+r)%(m*L)=y%(m*L) from same)
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
    Nat.mul_add_div (by omega),Nat.div_eq_of_lt pos,Nat.add_zero] at digit
  exact ⟨by rw [eq,Nat.add_comm,Nat.mod_add_div],digit⟩

private theorem phase_old (j : Fin 6) (b : ℕ) : phase ((shape j).old b) := by
  fin_cases j <;> norm_num [phase,shape,Shape.old] <;> omega

private theorem cost_bound {i j : Fin 6} {s : ℕ}
    (last : i=0 ∨ i=3) (cap : s≤4) :
    (shape j).stride * 3^(cutoff i j-s+1) ∣ 8*3^(19-s) := by
  rcases last with rfl|rfl <;> fin_cases j <;> interval_cases s <;> decide

theorem carries {n n' : ℕ} (ok : Clean n) (same : n ≡ n' [MOD 8*3^22]) :
    wins n → wins n' := by
  rintro ⟨i,j,a,b,s,⟨rfl,mid⟩,yes⟩
  obtain ⟨last,cap⟩ := last_letter ok mid
  have ds : (shape i).stride * 3^19 ∣ 8*3^22 := by
    rcases last with rfl|rfl <;> decide
  have sm (l : Fin 6) : (shape l).base+1 < (shape l).stride := by fin_cases l <;> decide
  obtain ⟨sing,pair⟩ := transport (Nat.lt_of_succ_lt (sm i)) (same.of_dvd ds)
  let a' := n'/(shape i).stride
  have M : 4*(shape i).start a+3 ≡ 4*(shape i).start a'+3 [MOD 3^s*(8*3^(19-s))] := by
    rw [show 3^s*(8*3^(19-s))=8*3^19 by
      rw [Nat.mul_left_comm,←pow_add,Nat.add_sub_of_le (by omega)]]
    have div : 8*3^19 ∣ 2^(shape i).k*3^19 :=
      Nat.mul_dvd_mul (show 8∣2^(shape i).k by fin_cases i <;> decide) (dvd_refl _)
    have pre : (shape i).start a ≡ (shape i).start a' [MOD 8*3^19] :=
      ((pair.mul_left' (2^(shape i).k)).of_dvd div).add_right _
    exact (pre.mul_left 4).add_right 3
  obtain ⟨_,u,fac,h⟩ := mid
  rw [fac,←Nat.add_zero (3^s*u)] at M
  obtain ⟨f',bits⟩ := transport (Nat.pow_pos (by decide : 0<3)) M
  have carry := (bits.mul_left (2^(s+2))).of_dvd (cost_bound (i:=i) (j:=j) last cap)
  rw [←h,Shape.old,Nat.add_assoc] at carry
  obtain ⟨g',keep⟩ := transport (sm j) carry
  let v := (4*(shape i).start a'+3)/3^s
  let c := 2^(s+2)*v/(shape j).stride
  refine ⟨i,j,a',c,s,⟨sing,phase_old j c,v,f',?_⟩,?_⟩
  · rw [Shape.old,Nat.add_assoc]
    exact g'.symm
  · exact (same_digit ((keep.mul_left (2^(shape j).k)).add_right _)).mp yes

theorem periodic {n n' : ℕ} (ok : Clean n) (ok' : Clean n')
    (same : n ≡ n' [MOD 8*3^22]) : wins n ↔ wins n' :=
  ⟨carries ok same,carries ok' same.symm⟩

end CollatzMarks.Receiver
