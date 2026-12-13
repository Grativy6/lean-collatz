import CollatzMarks.Full158.Direct

/-! A compact certificate at a fixed original tick. The last step
into the shared value is odd, and the preceding visitor path is
lifted using the exact shortcut profile. -/
namespace CollatzMarks.Full158
open Route Reverse Entrance Allowance
variable {r h b s p a q L : ℕ} {target : Line}

def offer (target : Line) (b L r p s : ℕ) :=
  let u := shortcutProfile s p
  decide (p < Side.home r ∧ p%12=5 ∧ 2^s*L < 6530347008 ∧ 12 ∣ 2^s*L ∧
    u.1=b+11 ∧ u.2%2=1 ∧ L%2=0 ∧
    3*u.2+1=target.value r ∧ 3^(b+12)*L=target.stride*729)

theorem accept_offer (valid : offer target b L r p s=true)
    (go : (collatzStep^[h]) (Side.home (729*q+r))=target.value (729*q+r) ∧
      oddMoves (Side.home (729*q+r)) h=b) :
    Side.By (729*q+r) 12 h := by
  rw [offer] at valid
  obtain ⟨small,mark,scale,dv,odds,odd,even,base,line⟩ := of_decide_eq_true valid
  let z := (shortcutProfile s p).2
  have prof : shortcutProfile s p = (b+11,z) := Prod.ext odds rfl
  have step := path prof (L*q)
  let v := 2^s*(L*q)+p
  have cap : v < Side.home (729*q+r) := by
    have room := Nat.mul_le_mul_right q scale.le
    rw [show Side.home (729*q+r) = 6530347008*q+Side.home r by unfold Side.home;ring]
    unfold v; rw [←Nat.mul_assoc];omega
  have rem : v%12=5 := by
    have div := dvd_mul_of_dvd_left dv q
    unfold v; rw [←Nat.mul_assoc];omega
  have parity : (3^(b+11)*(L*q)+z)%2 ≠ 0 := by
    have div : 2 ∣ 3^(b+11)*(L*q) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero even) q) _
    unfold z; omega
  refine ⟨v,cap,rem,h,le_rfl,s+(b+11)+1,?_,?_⟩
  · unfold v
    rw [Function.iterate_succ_apply',step.1,collatzStep,if_neg (by rw [Nat.even_iff]; exact parity),go.1]
    calc
      _ = 3^(b+12)*L*q+(3*z+1) := by rw [show b+12=b+11+1 by omega,pow_succ]; ring
      _ = _ := by unfold z; rw [line,base,Line.value,Line.value]; ring
  unfold v
  rw [oddMoves,step.1,step.2,oddUpdate,if_neg parity,go.2]

def third : Line := ⟨6718464,639742⟩
theorem three (t : ℕ) :
    (collatzStep^[3]) (Side.home t)=third.value t ∧ oddMoves (Side.home t) 3=1 := by
  have h := path (s:=2) (x:=852989) (a:=1) (y:=639742) (by decide +kernel) (2239488*t)
  rw [show 2^2*(2239488*t)+852989=Side.home t by unfold Side.home; ring,
      show 3^1*(2239488*t)+639742=third.value t by unfold third Line.value;dsimp;ring] at h
  exact h

end CollatzMarks.Full158
