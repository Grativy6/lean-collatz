import CollatzMarks.Side.Length
import CollatzMarks.Side.Longer
import CollatzMarks.Side.Checked
import CollatzMarks.AfterTurn.Prefix

/-! Both targets have the same comparison with a small checkpoint.
Align the last r+5 shortcuts, then optionally keep an initial
segment of those shortcuts to sharpen the additive term. -/
namespace CollatzMarks.Side
open Thin
open private profile_end count_le from CollatzMarks.Window
variable {p z x r e q d c i y : ℕ}

def Level (c r q y : ℕ) := 27*(2^(r+5)*(y+1))=3^r*c*(675807+6561*q)

theorem segment (bal : Level c r q ((shortcut^[r+5]) z))
    (count : odds (r+5) z+e=r+5) (le : i≤r+5) :
    let u := odds i z
    let a := (shortcut^[i]) z
    6561*2^i*(a+1)≤3^(e+u)*c*(675807+6561*q) ∧
    3^(e+u)*c*(675807+6561*q)≤6561*2^i*(a+2^(e+u-i)) := by
  let j := r+5-i
  let a := (shortcut^[i]) z
  let u := odds i z
  let h := odds j a
  have sum : i+j=r+5 := Nat.add_sub_of_le le
  have ha : u+h+e=r+5 := by
    unfold u h a;rw [←LocalFloor.score_add,sum,count]
  have cap : h≤j := count_le ..
  have lo := scaled (t:=j) (n:=a) (e:=e+u-i) (by change h+_=j;omega)
  have eq : 3^(e+u)*(27*2^i*(2^j*((shortcut^[j]) a+1))) =
      3^r*(3^(e+u)*c*(675807+6561*q)) := by
    unfold a
    rw [←Function.iterate_add_apply,Nat.add_comm j,sum,Nat.mul_assoc 27,
      ←Nat.mul_assoc (2^i),←pow_add,sum]
    unfold Level at bal
    rw [bal]
    ring
  have norm (l : ℕ) :
      3^(e+u)*(27*2^i*(3^h*l))=3^r*(6561*2^i*l) := by
    rw [show 3^(e+u)*(27*2^i*(3^h*l))=3^(e+u)*3^h*(27*2^i*l) by ring,
      ←pow_add,show e+u+h=r+5 by omega,pow_add];ring
  have a1 := Nat.mul_le_mul_left (3^(e+u)) (Nat.mul_le_mul_left (27*2^i) lo.1)
  have a2 := Nat.mul_le_mul_left (3^(e+u)) (Nat.mul_le_mul_left (27*2^i) lo.2)
  change 3^(e+u)*(27*2^i*(3^h*(a+1))) ≤ _ at a1
  change _ ≤ 3^(e+u)*(27*2^i*(3^h*(a+2^(e+u-i)))) at a2
  rw [eq,norm] at a1 a2
  exact ⟨Nat.le_of_mul_le_mul_left a1 (by positivity),Nat.le_of_mul_le_mul_left a2 (by positivity)⟩

theorem pull (mode : c=27 ∨ c=9) (bal : Level c r q ((shortcut^[r+5]) ((shortcut^[d]) p)))
    (count : odds (r+5) ((shortcut^[d]) p)+e=r+5)
    (div : 3^odds d p∣3^e*c*q) :
    ∃ a v, p=2^d*v+a ∧ 3^odds d a*v=3^e*c*q ∧
      NearPower c e ((shortcut^[d]) a) := by
  have band := segment bal count (Nat.zero_le _)
  change 6561*2^0*((shortcut^[d]) p+1)≤3^(e+0)*c*(675807+6561*q) ∧
    3^(e+0)*c*(675807+6561*q)≤6561*2^0*((shortcut^[d]) p+2^(e+0-0)) at band
  simp only [pow_zero,mul_one,Nat.add_zero,Nat.sub_zero,Nat.mul_add (3^e*c) 675807,
    show 3^e*c*(6561*q)=6561*(3^e*c*q) by ring] at band
  let y := (shortcut^[d]) p
  have high : 6561*2^e ≤ 3^e*c*675807 := by
    rw [Nat.mul_comm 6561,Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by omega)
  have lo : 3^e*c*q≤y := by unfold y;omega
  let m := y-3^e*c*q
  have eq : 3^0*(3^e*c*q+m)=(shortcutProfile d p).2 := by
    rw [profile_end,pow_zero,one_mul]
    exact Nat.add_sub_of_le lo
  have dv : 3^(shortcutProfile d p).1 ∣ 3^0*(3^e*c)*q := by rw [pow_zero,one_mul];exact div
  obtain ⟨a,v,path,bill,h1,h2⟩ := AfterTurn.reduce dv eq.le
    (show (shortcutProfile d p).2+1≤3^0*(3^e*c*q+m+1) by rw [pow_zero,one_mul,←eq,pow_zero,one_mul])
  rw [pow_zero,one_mul] at bill h1 h2
  rw [profile_end] at h1 h2
  refine ⟨a,v,path,bill,?_⟩
  unfold m y at h1 h2
  unfold y at lo
  unfold NearPower;omega

end CollatzMarks.Side
