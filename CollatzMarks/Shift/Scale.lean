import CollatzMarks.Ternary.Trits

/-!
Keep the original comparison threshold n when the target z changes.
The target may lie in a narrow band around 2^a n. The extra a bits of
scale subtract a halvings from the cheapest direct clock.
-/
namespace CollatzMarks.ShiftPrice
open TernaryPrice Reverse

/-- The incoming path starts below n and lands at z. -/
def Reach (n z R : ℕ) := ∃ x<n, x%3≠0 ∧ ∃ j, (collatzStep^[j]) x=z ∧ oddMoves x j≤R

def First (n z r : ℕ) := Reach n z r ∧ ∀ j<r, ¬Reach n z j

structure Band (n z a : ℕ) : Prop where
  odd : n%2=1
  target : z%2=1
  high : n≤z
  lower : 2^a*(n-1)≤z
  upper : z+1≤2^a*(n+1)

/-- The price check uses the scale and the target alone. -/
def Saves (z a R : ℕ) := ∃ x w, x%3≠0 ∧ History 3 x w z ∧ w.length≤R ∧
    2^(w.sum+a)<3^w.length

theorem cheapest {n z R : ℕ} (h : Reach n z R) : ∃ r≤R, First n z r := by
  classical
  have ex : ∃ r, Reach n z r := ⟨R,h⟩
  exact ⟨Nat.find ex,Nat.find_min' ex h,Nat.find_spec ex,fun _ ↦ Nat.find_min ex⟩

private theorem shifted {p z : ℕ} {w : List ℕ} (h : History 3 p w z) :
    3^w.length*(p+1) ≤ 2^w.sum*(z+1) := by
  induction h with
  | nil => simp
  | @cons x y z k w _ pos e _ ih =>
    have two := Nat.pow_le_pow_right (by decide : 0<2) pos
    have one : 3*(x+1)≤2^k*(y+1) := by rw [Nat.mul_succ (2^k) y];omega
    rw [List.length_cons,List.sum_cons,pow_succ,pow_add]
    calc
      _ = 3^w.length*(3*(x+1)) := by ring
      _ ≤ 3^w.length*(2^k*(y+1)) := Nat.mul_le_mul_left _ one
      _ = 2^k*(3^w.length*(y+1)) := by ring
      _ ≤ _ := by rw [Nat.mul_assoc (2^k)];exact Nat.mul_le_mul_left _ ih

theorem Saves.reach {n z a R : ℕ} (band : Band n z a) (h : Saves z a R) :
    Reach n z R := by
  obtain ⟨x,w,u,h,len,rate⟩ := h
  have less : 3^w.length*(x+1)<3^w.length*(n+1) := calc
    _ ≤ 2^w.sum*(z+1) := shifted h
    _ ≤ 2^w.sum*(2^a*(n+1)) := Nat.mul_le_mul_left _ band.upper
    _ = 2^(w.sum+a)*(n+1) := by rw [pow_add,Nat.mul_assoc]
    _ < _ := Nat.mul_lt_mul_of_pos_right rate (by omega)
  exact ⟨x,Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left less),u,_,
    h.ordinary,(history_cost h).trans_le len⟩

private theorem lower {n z r p : ℕ} {w : List ℕ} (first : First n z r)
    (h : History 3 p w z) (unit : p%3≠0) (cheap : w.length<r) : n≤p := by
  by_contra! small
  exact first.2 _ cheap ⟨p,small,unit,_,h.ordinary,(history_cost h).le⟩

private theorem growth {F n z r p : ℕ} {w : List ℕ}
    (floor : F<n) (first : First n z r) (h : History 3 p w z) (cap : w.length≤r) :
    2^w.sum*F^w.length*z ≤ (3*F+1)^w.length*max (n-1) p := by
  induction h with
  | nil => simp
  | @cons x y z k w hx pos e path ih =>
    rw [List.length_cons] at cap
    have u : y%3≠0 := by
      intro mult
      have := (Nat.dvd_iff_mod_eq_zero.mpr mult).trans (dvd_mul_left y (2^k))
      rw [←e] at this
      omega
    have big := lower first path u (by omega)
    have next := ih first (by omega)
    rw [max_eq_right (show n-1≤y by omega)] at next
    have one : 2^k*F*y≤(3*F+1)*max (n-1) x := by
      calc
        _ = F*(3*x+1) := by rw [e];ring
        _ = 3*F*x+F := by ring
        _ ≤ 3*F*max (n-1) x+max (n-1) x := Nat.add_le_add
          (Nat.mul_le_mul_left _ (le_max_right _ _)) (by omega)
        _ = _ := by ring
    rw [List.sum_cons,List.length_cons]
    calc
      _ = 2^k*F*(2^w.sum*F^w.length*z) := by rw [pow_add,pow_succ];ring
      _ ≤ 2^k*F*((3*F+1)^w.length*y) := Nat.mul_le_mul_left _ next
      _ = (3*F+1)^w.length*(2^k*F*y) := by ring
      _ ≤ (3*F+1)^w.length*((3*F+1)*max (n-1) x) := Nat.mul_le_mul_left _ one
      _ = _ := by rw [pow_succ];ring

theorem First.path {n z a r : ℕ} (band : Band n z a) (first : First n z r) :
    ∃ p<n, p%3≠0 ∧ ∃ w, History 3 p w z ∧ w.length=r := by
  obtain ⟨x,small,unit,j,hit,cap⟩ := first.1
  obtain ⟨b,p,w,e,u,path,cost,_⟩ := normalize band.target unit hit
  have lt := (Nat.le_mul_of_pos_left p (Nat.two_pow_pos b)).trans_lt (e.symm.trans_lt small)
  have high : r≤w.length := le_of_not_gt fun h ↦ lt.not_ge (lower first path u h)
  exact ⟨p,lt,u,w,path,by omega⟩

theorem First.pos {n z a r : ℕ} (band : Band n z a) (first : First n z r) : 0<r := by
  obtain ⟨p,small,_,w,h,len⟩ := first.path band
  have := band.high
  cases w with
  | nil => cases h;omega
  | cons => simp at len;omega

theorem First.rate {F n z a r R p : ℕ} {w : List ℕ}
    (band : Band n z a) (large : 3≤n) (floor : F<n) (gap : Gap F R)
    (first : First n z r) (price : r≤R) (path : History 3 p w z)
    (small : p<n) (len : w.length=r) :
    2^(w.sum+a)<3^r := by
  have high := growth floor first path len.le
  rw [len,max_eq_left (show p≤n-1 by omega)] at high
  apply gap _ _ (first.pos band) price
  apply Nat.le_of_mul_le_mul_right _ (show 0<n-1 by omega)
  calc
    _ = 2^w.sum*F^r*(2^a*(n-1)) := by rw [pow_add];ring
    _ ≤ _ := (Nat.mul_le_mul_left _ band.lower).trans high

theorem exact_iff {n z a F R K : ℕ} (band : Band n z a)
    (large : 3≤n) (floor : F<n) (gap : Gap F R) (cap : K≤R) :
    Reach n z K ↔ Saves z a K := by
  refine ⟨?_,Saves.reach band⟩
  intro h
  obtain ⟨r,price,first⟩ := cheapest h
  obtain ⟨p,lt,u,w,path,len⟩ := first.path band
  refine ⟨p,w,u,path,len.trans_le price,?_⟩
  rw [len]
  exact first.rate band large floor gap (price.trans cap) path lt len

/-- Every visit, whatever its own price, must pay for a suffix of
r-1 odd moves whose source is at least n. -/
theorem First.time_lower {n z a r p : ℕ} {w : List ℕ}
    (band : Band n z a) (large : 3≤n) (first : First n z r) (small : p<n)
    (unit : p%3≠0) (path : History 3 p w z) :
    r≤w.length ∧ halves r≤w.sum+a := by
  have low : r≤w.length := le_of_not_gt fun lt ↦ small.not_ge (lower first path unit lt)
  have pos := first.pos band
  let u := w.take (w.length-(r-1))
  let v := w.drop (w.length-(r-1))
  have front : 0<u.length := by unfold u;rw [List.length_take];omega
  have tail : v.length+1=r := by unfold v;rw [List.length_drop];omega
  have split : u++v=w := List.take_append_drop _ _
  obtain ⟨q,left,right⟩ := history_append_iff.mp
    (show History 3 p (u++v) z from split.symm ▸ path)
  have high := lower first right (unit_end left unit) (by omega)
  have rate : 3^v.length*n ≤ 2^v.sum*z :=
    (Nat.mul_le_mul_left _ high).trans ((Nat.le_add_right _ _).trans_eq right.affine.symm)
  have extra := List.length_le_sum_of_one_le _ left.cuts_positive
  have total := List.sum_append (l₁:=u) (l₂:=v)
  rw [split] at total
  have strict : 3*z < 2^a*(4*n) := by
    calc
      _ < 3*(z+1) := by omega
      _ ≤ 3*(2^a*(n+1)) := Nat.mul_le_mul_left _ band.upper
      _ = 2^a*(3*(n+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have main : 3^r*n < 2^(w.sum+a+1)*n := calc
    _ = 3*(3^v.length*n) := by rw [←tail,pow_succ];ring
    _ ≤ 3*(2^v.sum*z) := Nat.mul_le_mul_left _ rate
    _ = 2^v.sum*(3*z) := by ring
    _ < 2^v.sum*(2^a*(4*n)) := Nat.mul_lt_mul_of_pos_left strict (Nat.two_pow_pos _)
    _ = 2^(v.sum+a+2)*n := by rw [pow_add,pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨low,Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.pow_pos (by decide : 0<3)).ne'
    (Nat.lt_of_mul_lt_mul_right main))⟩

/-- The cheapest path pays exactly a fewer halvings than the direct
formula at the same odd price. Initial halvings can only add time. -/
theorem first_both {F n z a r R : ℕ}
    (band : Band n z a) (large : 3≤n) (floor : F<n) (gap : Gap F R)
    (first : First n z r) (price : r≤R) :
    a≤halves r ∧
    (∃ x<n, x%3≠0 ∧ x%2=1 ∧ (collatzStep^[time r-a]) x=z ∧ oddMoves x (time r-a)=r) ∧
    ∀ x<n, x%3≠0 → ∀ j, (collatzStep^[j]) x=z →
      r≤oddMoves x j ∧ oddMoves x j+halves r≤j+a := by
  obtain ⟨p,lt,u,w,h,len⟩ := first.path band
  have ub : w.sum+a≤halves r :=
    Nat.le_log_of_pow_le (by decide) (first.rate band large floor gap price h lt len).le
  have le := (first.time_lower band large lt u h).2
  have eq : w.length+w.sum=time r-a := by unfold time;omega
  refine ⟨by omega,⟨p,lt,u,h.start_odd,eq ▸ h.ordinary,eq ▸ (history_cost h).trans len⟩,?_⟩
  intro x small unit j visit
  obtain ⟨b,y,v,fac,good,path,cost,clock⟩ := normalize band.target unit visit
  have below := (Nat.le_mul_of_pos_left y (Nat.two_pow_pos b)).trans_lt (fac.symm.trans_lt small)
  have := first.time_lower band large below good path
  omega

end CollatzMarks.ShiftPrice
