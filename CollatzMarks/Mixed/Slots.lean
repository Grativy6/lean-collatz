import CollatzMarks.Mixed.Span
import CollatzMarks.Mixed.Divisions

/-! Which exponent windows must contain an affordable meeting?
A hit includes the hard exit (2 modulo 4), and allows arbitrary
integer power-of-two divisions and independent shortcut clocks. -/
namespace CollatzMarks.Spectrum
open private profile_end profile_shift from CollatzMarks.Window

variable {u r t i j k d h b v : ℕ}

/-- After two runs, give each side at most t extra shortcuts. -/
def Slot (u t r : ℕ) := exitValue u r%4=2 ∧
  ∃ h>0, ∃ i≤r+t, ∃ j≤r-h+t,
    (shortcut^[i]) (start u r)=(shortcut^[j]) (start u r/2^h)

def Covers (t width : ℕ) :=
  ∀ u, u%2=1 → ∀ m≥4, ∃ r, m≤r ∧ r<m+width ∧ Slot u t r

/-- The quotient may discard at most cap bits. -/
def Within (u t cap r : ℕ) := exitValue u r%4=2 ∧
  ∃ h>0, h≤cap ∧ ∃ i≤r+t, ∃ j≤r-h+t,
    (shortcut^[i]) (start u r)=(shortcut^[j]) (start u r/2^h)

def Limited (t cap width : ℕ) :=
  ∀ u, u%2=1 → ∀ m≥4, ∃ r, m≤r ∧ r<m+width ∧ Within u t cap r

theorem Limited.unrestricted {cap w : ℕ} (g : Limited t cap w) : Covers t w := by
  intro u odd m size
  obtain ⟨r,lo,hi,side,h,pos,_,hit⟩ := g u odd m size
  exact ⟨r,lo,hi,side,h,pos,hit⟩

private theorem lift_end (pos : 0<v%2^b) (k : ℕ) :
    (shortcut^[b]) (3^k*v-1)=3^(row b k v).1*(3^k*(v/2^b))+(row b k v).2 := by
  have first : 3^k*v=2^b*(3^k*(v/2^b))+3^k*(v%2^b) := by
    conv_lhs => rw [←Nat.div_add_mod v (2^b)]
    ring
  have ok : 1≤3^k*(v%2^b) := Nat.mul_pos (by positivity) pos
  rw [←profile_end,first,Nat.add_sub_assoc ok,profile_shift]
  rfl

private theorem catch_up (pos : 0<v%2^b) (le : h≤4) (hit : ties b h v=true) :
    (shortcut^[b]) (3^4*v-1)=(shortcut^[b]) (3^(4-h)*v-1) := by
  simp only [ties,Bool.and_eq_true,beq_iff_eq] at hit
  rw [lift_end pos,lift_end pos,hit.1,hit.2]
  rw [←Nat.mul_assoc,←Nat.mul_assoc,←pow_add,←pow_add]
  rw [show (row b 4 v).1+h+(4-h)=(row b 4 v).1+4 by omega]

open private bridge from CollatzMarks.Mixed.Records

private theorem pair (pos : 0<u) (two : 2≤b) (side : exitValue u k%4=2) :
    (shortcut^[k+b]) (start u k)=(shortcut^[k+1+b]) (start u (k+1)) := by
  have e : exitValue u (k+1)=3*exitValue u k+2 := by
    have a := exit_eq pos k
    have c := exit_eq pos (k+1)
    rw [pow_succ',Nat.mul_assoc,←a] at c
    omega
  rw [after pos,after pos,e]
  obtain ⟨a,rfl⟩ : ∃ a, b=a+2 := ⟨b-2,by omega⟩
  conv_lhs => rw [Function.iterate_add_apply,bridge side]
  conv_rhs => rw [Function.iterate_add_apply]

private theorem step {cap : ℕ} (pos : 0<u) (side : 3^d*u%4=3)
    (bits : 2≤b) (afford : b≤t) (choice : h=2 ∨ h=4) (small : h-1≤cap)
    (hit : ties b h (3^d*u)=true) : Within u t cap (d+4) := by
  have le : h≤4 := by omega
  have a := exit_eq pos (d+4)
  have c := exit_eq pos (d+4-h)
  rw [pow_add,Nat.mul_comm (3^d),Nat.mul_assoc] at a
  rw [show d+4-h=d+(4-h) by omega,pow_add,Nat.mul_comm (3^d),Nat.mul_assoc] at c
  have first : exitValue u (d+4)=3^4*(3^d*u)-1 := by omega
  have second : exitValue u (d+4-h)=3^(4-h)*(3^d*u)-1 := by
    rw [show d+4-h=d+(4-h) by omega];omega
  have base : 0<(3^d*u)%2^b := by
    by_contra! no
    have top := Nat.mod_mod_of_dvd (3^d*u) (pow_dvd_pow 2 bits)
    norm_num at top;omega
  have hard : exitValue u (d+4-h)%4=2 := by
    rw [second];rcases choice with rfl|rfl <;> norm_num <;> omega
  have meet : (shortcut^[d+4+b]) (start u (d+4))=
      (shortcut^[d+4-h+b]) (start u (d+4-h)) := by
    rw [after pos,after pos,first,second]
    exact catch_up base le hit
  refine ⟨by norm_num at a;omega,h-1,by omega,small,d+4+b,by omega,d+4-h+1+b,by omega,?_⟩
  have value := drop_bits (r:=d+4) (k:=d+4-h+1) pos (by omega)
  rw [show d+4-(d+4-h+1)=h-1 by omega] at value
  rw [value,meet,pair pos bits hard]

theorem near_fourteen : Limited 14 3 102 := by
  intro u odd m big
  have par := Nat.odd_iff.mp (((show Odd (3:ℕ) by decide).pow (n:=m-4)).mul
    (Nat.odd_iff.mpr odd))
  obtain ⟨j,lo,ok⟩ := select par
  rw [←Nat.mul_assoc,←pow_add] at ok
  simp only [gate,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  refine ⟨j+(m-4)+4,by omega,by omega,?_⟩
  rcases ok.2 with (a|a)|a
  · exact step (by omega) ok.1 (by decide : 2≤9) (by decide) (by decide : 2=2 ∨ 2=4) (by decide) a
  · exact step (by omega) ok.1 (by decide : 2≤14) (by decide) (by decide : 2=2 ∨ 2=4) (by decide) a
  · exact step (by omega) ok.1 (by decide : 2≤14) (by decide) (by decide : 4=2 ∨ 4=4) (by decide) a

private theorem anchor {v : ℕ} (old : Quarter.passes (9*v)=true) :
    v%4=3 ∧ ties 9 2 v=true := by
  have eq : (9*v)%512=(9*(v%512))%512 := ((Nat.mod_modEq v 512).mul_left 9).symm
  rw [Quarter.passes,eq,decide_eq_true_eq] at old
  have list : v%512=187 ∨ v%512=251 ∨ v%512=407 ∨ v%512=443 := by omega
  simp only [ties,row,show v%2^9=v%512 by rfl]
  rw [←Nat.mod_mod_of_dvd v (by decide : 4∣512)]
  rcases list with e|e|e|e <;> rw [e] <;> decide +kernel

theorem near_nine : Limited 9 1 128 := by
  intro u odd m big
  obtain ⟨k,lo,hi,ok⟩ := Quarter.repeated odd (m-2)
  obtain ⟨d,rfl⟩ : ∃ d, k=2+d := ⟨k-2,by omega⟩
  rw [pow_add,Nat.mul_assoc] at ok
  have p := anchor (v:=3^d*u) ok
  exact ⟨d+4,by omega,by omega,step (by omega) p.1 (by decide : 2≤9) le_rfl
    (by decide : 2=2 ∨ 2=4) (by decide) p.2⟩

theorem nine : Covers 9 128 := near_nine.unrestricted

theorem fourteen : Covers 14 102 := near_fourteen.unrestricted

end CollatzMarks.Spectrum
