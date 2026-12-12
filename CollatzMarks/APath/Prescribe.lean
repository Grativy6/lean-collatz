import CollatzMarks.APath.Forced

/-! Prescribe the far end of a string of forced A returns by a
single congruence on the original start. -/
namespace CollatzMarks.APath
open Wide Roll Origin Cluster Receiver

/-- z is a target residue for the source after k earlier returns. -/
def Aligned (k l z n : ℕ) :=
  128^k*key n ≡ 27^k*key z [MOD 3^(3*k+l)]

theorem shift (k : ℕ) : 27^k=3^(3*k) := by rw [pow_mul];rfl

theorem shared {n z k l : ℕ} (a : Aligned k l z n)
    (lane : z%3=1) (pos : 1≤l) : 3^(3*k+1) ∣ key n := by
  have eq := a.of_dvd (pow_dvd_pow 3 (Nat.add_le_add_left pos (3*k)))
  have div : 3 ∣ key z := by unfold key;omega
  have d : 3^(3*k+1) ∣ 27^k*key z := by
    rw [shift,pow_succ]
    exact Nat.mul_dvd_mul (dvd_refl _) div
  have h := eq.trans (Nat.modEq_zero_iff_dvd.mpr d)
  have co : Nat.Coprime (3^(3*k+1)) (128^k) :=
    ((by decide : Nat.Coprime 3 128).pow_left _).pow_right _
  exact co.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp h)

theorem step {n z k l : ℕ} (a : Aligned (k+1) l z n) (bits : n%8=7)
    (lane : z%3=1) (pos : 1≤l) :
    n%81=37 ∧ Aligned k l z (further n) := by
  have raw : 81 ∣ key n :=
    (show 3^4 ∣ 3^(3*(k+1)+1) from pow_dvd_pow 3 (by omega)).trans (shared a lane pos)
  have cond : n%81=37 := by unfold key at raw;omega
  have h := (advance bits cond).2.2.2.2
  refine ⟨cond,?_⟩
  unfold Aligned at *
  rw [pow_succ 128 k,Nat.mul_assoc,←h,←Nat.mul_assoc,Nat.mul_comm _ 27,
    Nat.mul_assoc, pow_succ' 27,Nat.mul_assoc 27 (27^k),show 3*(k+1)+l=3+(3*k+l) by omega,pow_add,
    show (3:ℕ)^3=27 by decide] at a
  exact Nat.ModEq.mul_left_cancel' (by decide : (27:ℕ)≠0) a

theorem finish {n l z : ℕ} (a : Aligned 0 l z n) (hi : 0<n) (hz : 0<z) :
    n ≡ z [MOD 3^l] := by
  simp only [Aligned,mul_zero,zero_add,pow_zero,one_mul] at a
  have eq := a.add_right 11
  rw [show key n+11=101*n by unfold key;omega,
      show key z+11=101*z by unfold key;omega] at eq
  exact eq.cancel_left_of_coprime (((by decide : Nat.Coprime 3 101).pow_left l).gcd_eq_one)

def Kept (q n k : ℕ) :=
  ∀ j, 0<j → j≤k → ∀ x b h, Path x j b h q → ∀ o, n≤priceAt o x

/-- No cheaper intermediate route was skipped. Both orientations
and every possible choice of counters are included. -/
theorem segment {n q r k l z : ℕ} (src : Source q n r) (bits : n%8=7)
    (align : Aligned k l z n) (lane : z%3=1) (pos : 1≤l) :
    Kept q n k ∧
    ∃ w m u b h, Path w k b h q ∧ Source w m u ∧ m%8=7 ∧
      m ≡ z [MOD 3^l] ∧ m≤5^k*n := by
  induction k generalizing q n r with
  | zero =>
    refine ⟨fun j gt le => False.elim (by omega),q,n,r,_,_,.stop _,src,bits,
      finish align (by omega) (by omega),by simp⟩
  | succ k ih =>
    obtain ⟨cond,next⟩ := step align bits lane pos
    obtain ⟨source,form,le,cap,_⟩ := advance bits cond
    obtain ⟨b,h,edge⟩ := a_edge src bits (by omega)
    obtain ⟨prior,w,m,u,i,j,p,orig,y,same,bound⟩ := ih source form next
    refine ⟨?_,_,_,_,_,_,p.trans (Path.step edge (.stop _)),orig,y,same,?_⟩
    · rintro (_|t) gt lim x c d hx o
      · omega
      obtain ⟨v,a,b,i,j,part,final⟩ := last hx
      have eq := forced src cond final
      subst v
      cases t with
      | zero =>
        cases part
        exact dear bits cond o
      | succ t => exact le.trans (prior (t+1) (by omega) (by omega) _ _ _ part o)
    · rw [pow_succ,Nat.mul_assoc]
      exact bound.trans (Nat.mul_le_mul_left _ cap)

theorem same_price {n q r k : ℕ} (src : Source q n r) (h : Kept q n k) :
    read q 0 k=n := by
  have top := (stable src (Path.stop q) (k:=0) rfl (Nat.zero_le k)).1
  apply top.antisymm
  obtain ⟨j,le,x,b,v,p,eq⟩ := (options ..).mp (available q 0 k)
  rw [←eq]
  cases j with
  | zero => cases p;rw [priceAt,if_pos (by decide),recovered src]
  | succ j => exact h _ (by omega) le x b v p _

end CollatzMarks.APath
