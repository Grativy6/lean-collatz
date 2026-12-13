import CollatzMarks.Side.Bound

/-! At least seven more shortcuts than the new run are compulsory.
The first odd update has to be followed by an even shortcut. One
lone even step would leave too many factors of three at the end. -/
namespace CollatzMarks.Side
open Thin
open private count_le growth short_meeting from CollatzMarks.Window
variable {p x r b d h : ℕ}

private theorem compare (rise : 2^r∣x+1)
    (hit : (shortcut^[r]) x=(shortcut^[r+d]) p)
    (charge : odds (r+d) p+h≤r+d) :
    3^h*2^d*(x+1) ≤ 3^d*(p+2^h) := by
  have est := slack _ _ charge
  rw [←hit,pow_add 2,Nat.mul_comm (2^r),Nat.mul_assoc,growth rise] at est
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^r)
  calc
    _ = 3^h*(2^d*(3^r*(x+1))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ est
    _ = _ := by
      rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le (by omega : h≤r+d),pow_add]
      ring

private theorem one_even (rise : 2^r∣x+1) (rem : x%9=2)
    (full : odds b p=b) (hit : (shortcut^[r]) x=(shortcut^[b]) p) : b≤r+1 := by
  by_contra! extra
  have a := straight full
  rw [←hit] at a
  have eq : 2^b*(3^r*(x+1))=2^r*(3^b*(p+1)) := by
    rw [←growth rise, Nat.mul_left_comm, a]
  have dv : 3^(r+2)∣2^b*(3^r*(x+1)) := by
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  have factor := (((by decide : Nat.Coprime 3 2).pow_left (r+2)).pow_right b).dvd_of_dvd_mul_left dv
  rw [pow_add] at factor
  have := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<3^r) factor
  omega

theorem length (rise : 2^r∣x+1) (tag : x%9=2)
    (gap : 8*p+32≤5*x) (mark : p%12=5)
    (hit : (shortcut^[r]) x=(shortcut^[b]) p) : r+7≤b := by
  have after : r<b := by
    by_contra! no
    have := short_meeting rise no hit
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le after.le
  by_contra! near
  have high : d≤6 := by omega
  have start : p%2≠0 := by omega
  by_cases tiny : r+d=1
  · have h := hit
    rw [show r=0 by omega,Function.iterate_zero_apply] at h
    rw [show d=1 by omega,Nat.zero_add,Function.iterate_one,shortcut,if_neg start] at h
    omega
  let w := (3*p+1)/4
  let k := r+d-2
  have eq : r+d=k+2 := by unfold k;omega
  have path : (shortcut^[2]) p=w := by
    change shortcut (shortcut p)=w
    simp only [shortcut,if_neg start,if_pos (show (3*p+1)/2%2=0 by omega)]
    unfold w;omega
  have seen : (shortcut^[r]) x=(shortcut^[k]) w := by
    rw [eq,Function.iterate_add_apply] at hit
    rwa [path] at hit
  have cost : odds (r+d) p=1+odds k w := by
    rw [eq,Nat.add_comm,LocalFloor.score_add]
    have h : shortcutProfile 2 p=(1,w) := by
      simp only [shortcutProfile,shortcut,oddUpdate,if_neg start,
        if_pos (show (3*p+1)/2%2=0 by omega)]
      exact Prod.ext (by simp) (by unfold w;dsimp;omega)
    have a : odds 2 p=1 := by unfold odds;rw [h]
    rw [a,path]
  have le : odds k w≤k := count_le ..
  rcases le.eq_or_lt with all|less
  · have := one_even rise tag all seen
    have bound := compare (h:=1) rise hit (by omega)
    have short : d≤3 := by omega
    interval_cases d <;> norm_num at bound <;> omega
  have bound := compare (h:=2) rise hit (by omega)
  interval_cases d <;> norm_num at bound <;> omega

end CollatzMarks.Side
