import CollatzMarks.AfterTurn.Rectangle

/-! The first adjacent pair can have a *fixed* early meeting time
while the first opportunity to meet a smaller start is arbitrarily late. -/
namespace CollatzMarks.AfterTurn
open PairMap IntervalMap

theorem prescribe {z : ℕ} (pos : 0<z) (a b p s d e target floor : ℕ) :
    ∃ v>floor, 3^e∣v ∧ (3^s*v+b+1) ≡ target [MOD 2^d] ∧ Meet (2^p*v+a) z := by
  let m := 2^d
  let n := 3^(s+e)
  have pm : 0<m := Nat.two_pow_pos d
  have pn : 0<n := by unfold n;positivity
  let co := ((by decide : Nat.Coprime 2 3).pow_left d).pow_right (s+e)
  let root := Nat.chineseRemainder co target (b+1)
  let y := root.val+n*m*(b+1)
  have large : b+1≤y :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos pn pm)).trans (Nat.le_add_left ..)
  have congr : b+1 ≡ y [MOD n] :=
    root.property.2.symm.trans (Nat.left_modEq_add_iff.mpr
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _))
  obtain ⟨u,eq⟩ := (Nat.modEq_iff_dvd' large).mp congr
  have start : y=b+1+n*u := by rw [←eq];omega
  let first := 3^e*u
  obtain ⟨t,big,_,hit⟩ :=
    Progression.meets_every_address pos (p+d) e (2^p*first+a) (floor+1)
  let v := first+m*3^e*t
  have ge : floor<v := by
    have := Nat.le_mul_of_pos_left t (Nat.mul_pos pm (by positivity : 0<3^e))
    unfold v;omega
  refine ⟨v,ge,⟨u+m*t,by unfold v first;ring⟩,?_,?_⟩
  · have read : y ≡ target [MOD m] :=
      (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) _)).trans root.property.1
    have write : 3^s*v+b+1=y+m*(n*t) := by
      rw [start]
      unfold v first n
      rw [pow_add];ring
    rw [write]
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)).trans read
  convert hit using 1
  unfold v m;rw [pow_add];ring

def start (v : ℕ) := 32*v+7
def exitValue (v : ℕ) := 81*v+20

theorem pair (v : ℕ) : Turn (start v) 3 := by
  have eq : start v+1=2^3*(4*v+1) := by unfold start;ring
  refine ⟨4*v+1,eq,by omega,?_⟩
  have h := ExitBudget.end_eq eq
  norm_num at h;omega

theorem entry (v : ℕ) : (collatzStep^[9]) (start v)=exitValue v := by
  have hit := ordinary_profile 5 v 7
  rw [show shortcutProfile 5 7=(4,20) by decide +kernel] at hit
  exact hit

theorem other_pair (v : ℕ) : Turn (16*v+27) 2 := by
  have eq : 16*v+27+1=2^2*(4*v+7) := by ring
  refine ⟨4*v+7,eq,by omega,?_⟩
  have h := ExitBudget.end_eq eq
  norm_num at h;omega

theorem other_entry (v : ℕ) : (collatzStep^[7]) (16*v+27)=27*v+47 := by
  have hit := ordinary_profile 4 v 27
  rw [show shortcutProfile 4 27=(3,47) by decide +kernel] at hit
  exact hit

theorem pay_trits {J v : ℕ} (div : 3^((J+1)/2)∣v) (s : ℕ) :
    3^((J+(2*s+1))/2)∣3^s*v := by
  rw [show (J+(2*s+1))/2=s+(J+1)/2 by omega,pow_add]
  exact Nat.mul_dvd_mul_left _ div

/-- Both limits can be set *after* choosing the first meeting time. -/
theorem delayed {z : ℕ} (pos : 0<z) (H J b d floor : ℕ) :
    ∃ v>floor, 3^d∣v ∧ 2^b∣exitValue v+1 ∧ Meet (start v) z ∧
      (∀ h, Box (2*start v) (2*start v+1) h ↔ 9≤h) ∧ Clear (start v) H J := by
  let D := b+H+1
  obtain ⟨v,gt,tri,read,join⟩ := prescribe pos 7 20 5 4 D ((J+1)/2+d) 0 floor
  have bin : 2^D∣exitValue v+1 := Nat.modEq_zero_iff_dvd.mp read
  have clear := seven.clear (entry v) (by unfold D;omega : 0<D) bin
    (pay_trits (J:=J) ((pow_dvd_pow 3 (Nat.le_add_right _ d)).trans tri) 4)
  exact ⟨v,gt,(pow_dvd_pow _ (by omega : d≤(J+1)/2+d)).trans tri,
    (pow_dvd_pow _ (by unfold D;omega : b≤D)).trans bin,join,
    (pair v).clocks (by decide),fun p lt i li => clear p lt i (by unfold D;omega)⟩

theorem other_delay {z : ℕ} (pos : 0<z) (H J floor : ℕ) :
    ∃ v>floor, Meet (16*v+27) z ∧ Turn (16*v+27) 2 ∧ Clear (16*v+27) H J := by
  obtain ⟨v,gt,tri,read,join⟩ := prescribe pos 27 47 4 3 (H+1) ((J+1)/2) 0 floor
  have bin : 2^(H+1)∣27*v+47+1 := Nat.modEq_zero_iff_dvd.mp read
  have clear := twenty_seven.clear (other_entry v) (Nat.succ_pos H) bin (pay_trits (J:=J) tri 3)
  exact ⟨v,gt,join,other_pair v,fun p lt i li => clear p lt i (by omega)⟩

end CollatzMarks.AfterTurn
