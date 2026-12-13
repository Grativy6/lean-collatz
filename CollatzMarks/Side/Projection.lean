import CollatzMarks.Side.Boundary

/-! Every cheap early visitor would project to a checkpoint no
larger than 13,181. The possible projected hits each fail
to supply a smaller visitor. -/
namespace CollatzMarks.Side
open Thin
open private profile_shift profile_end envelope count_le growth from CollatzMarks.Window
variable {x r e b a d p q k v c : ℕ}

theorem projected (bill : 3^odds d a*v=3^e*c*q)
    (cheap : 2^d*v+a<13181+128*q)
    (rem : a%12=5) (hit : NearPower c e ((shortcut^[d]) a)) : a≤13181 := by
  by_contra! large
  have gap : 2^d*v<128*q := by omega
  have h := Nat.mul_lt_mul_of_pos_left gap (by positivity : 0<3^odds d a)
  rw [Nat.mul_left_comm _ (2^d),bill,←Nat.mul_assoc _ _ q,←Nat.mul_assoc _ 128 q] at h
  have strict := Nat.lt_of_mul_lt_mul_right h
  have tiny := Nat.mul_lt_mul_of_pos_right strict (by decide : 0<675807)
  have low : 3^odds d a*(a+1) ≤ 2^d*((shortcut^[d]) a+1) := (envelope _ _).1
  have high := hit.1
  have weak : 3^odds d a*(6561*(a+1))<3^odds d a*(128*675807) := calc
    _ = 6561*(3^odds d a*(a+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ low
    _ = 2^d*(6561*((shortcut^[d]) a+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ high
    _ = 2^d*(3^e*c)*675807 := by ring
    _ < _ := tiny
    _ = _ := by ring
  have := Nat.lt_of_mul_lt_mul_left weak
  omega

theorem no_shadow (mode : c=27 ∨ c=9) (res : q%8=1) (turn : c=9 → 3≤r ∧ q%64=1)
    (cheap : p<13181+128*q) (mark : p%12=5)
    (bal : Level c r q ((shortcut^[d+(r+5)]) p))
    (long : 2≤d) (count : odds (r+5) ((shortcut^[d]) p)+e=r+5)
    (dv : 3^(odds d p+1)∣3^e*c*q) : False := by
  rw [Nat.add_comm d,Function.iterate_add_apply] at bal
  obtain ⟨a,u,path,bill,band⟩ := pull mode bal count
    ((pow_dvd_pow _ (Nat.le_succ _)).trans dv)
  have eq : odds d p=odds d a := by rw [path,odds,profile_shift];rfl
  rw [eq,←bill,pow_succ] at dv
  have h3 := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<3^odds d a) dv
  have h4 := pow_dvd_pow 2 long
  have h12 : 12∣2^d*u := Nat.mul_dvd_mul h4 h3
  rw [path] at cheap mark
  have rem : a%12=5 := by omega
  have small := projected bill cheap rem band
  have line : (shortcut^[d]) p=3^e*c*q+(shortcut^[d]) a := by
    rw [path,←profile_end,profile_shift]
    dsimp only
    rw [profile_end]
    exact congrArg (·+(shortcut^[d]) a) bill
  rcases narrow mode long band (trace small rem d) with ⟨coef,_,rfl,rfl⟩|other
  · rw [show odds 7 13181=5 by decide,coef] at bill
    omega
  apply outside bal count turn res
  rw [line]
  rcases other with ⟨a,b,w⟩|⟨a,b,w⟩|⟨a,b,w⟩
  · exact .inl ⟨a,b,by rw [w]⟩
  · exact .inr (.inl ⟨a,b,by rw [w]⟩)
  exact .inr (.inr ⟨a,b,by rw [w]⟩)

theorem exclude (cheap : p<13181+128*q) (mark : p%12=5)
    (bal : Level c r q ((shortcut^[b]) p)) (long : r+7≤b)
    (res : q%8=1) (turn : c=9 → 3≤r ∧ q%64=1)
    (cap : (c=27 ∧ odds b p≤8+r+k) ∨ (c=9 ∧ odds b p≤7+r+k)) (div : 3^(k+1)∣q) :
    False := by
  obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le' (show r+5≤b by omega)
  subst b
  have low : odds (r+5) ((shortcut^[d]) p) ≤ r+5 := count_le ..
  obtain ⟨e,eq⟩ := Nat.exists_eq_add_of_le low
  rw [LocalFloor.score_add] at cap
  apply no_shadow (by omega) res turn cheap mark bal (by omega) eq.symm
  rcases cap with ⟨rfl,hi⟩|⟨rfl,hi⟩
  · apply (pow_dvd_pow 3 (by omega : odds d p+1 ≤ e+3+(k+1))).trans
    rw [pow_add,pow_add 3 e]
    exact Nat.mul_dvd_mul_left _ div
  apply (pow_dvd_pow 3 (by omega : odds d p+1 ≤ e+2+(k+1))).trans
  rw [pow_add,pow_add 3 e]
  exact Nat.mul_dvd_mul_left _ div

private theorem constraints (param : 32*(x+1)=675807+6561*q)
    (cheap : p<13181+128*q) : x%9=2 ∧ 8*p+64≤5*x ∧ q%8=1 := by
  have dx : 32*(x+1) ≡ 32*3 [MOD 9] := by rw [param];unfold Nat.ModEq;omega
  have m : x+1 ≡ 3 [MOD 9] := dx.cancel_left_of_coprime (by decide)
  have dq : 6561*q ≡ 6561*1 [MOD 8] := by unfold Nat.ModEq;omega
  exact ⟨by unfold Nat.ModEq at m;omega,by omega,dq.cancel_left_of_coprime (by decide)⟩

theorem no_visit (param : 32*(x+1)=675807+6561*q) (rise : 2^r∣x+1)
    (cheap : p<13181+128*q) (mark : p%12=5)
    (hit : (shortcut^[r]) x=(shortcut^[b]) p)
    (cap : odds b p≤8+r+k) (div : 3^(k+1)∣q) : False := by
  obtain ⟨tag,gap,res⟩ := constraints param cheap
  have le := length rise tag (by omega) mark hit
  have bal : Level 27 r q ((shortcut^[b]) p) := by
    unfold Level
    rw [←hit,pow_add,Nat.mul_comm (2^r),Nat.mul_assoc (2^5),growth rise,←param]
    ring
  exact exclude cheap mark bal le res (by omega) (.inl ⟨rfl,cap⟩) div

private theorem phase64 (param : 32*(x+1)=675807+6561*q) (even : 2∣x+1) : q%64=1 := by
  have eq : 6561*q ≡ 6561*1 [MOD 64] := by unfold Nat.ModEq;omega
  exact eq.cancel_left_of_coprime (by decide)

theorem no_entrance {y : ℕ} (param : 32*(x+1)=675807+6561*q)
    (rise : 2^r∣x+1) (long : 3≤r) (scale : 3*(2^r*(y+1))=3^r*(x+1))
    (cheap : p<13181+128*q) (mark : p%12=5)
    (hit : (shortcut^[b]) p=y)
    (cap : odds b p≤7+r+k) (div : 3^(k+1)∣q) : False := by
  obtain ⟨tag,gap,res⟩ := constraints param cheap
  have le := longer long scale tag gap mark hit
  have bal : Level 9 r q ((shortcut^[b]) p) := by
    unfold Level
    rw [hit,pow_add,Nat.mul_comm (2^r),Nat.mul_assoc (2^5),←param]
    rw [show 27*(2^5*(2^r*(y+1)))=9*2^5*(3*(2^r*(y+1))) by ring,scale]
    ring
  have even : 2∣x+1 := (pow_dvd_pow 2 (show 1≤r by omega)).trans rise
  exact exclude cheap mark bal le res (fun _ => ⟨long,phase64 param even⟩) (.inr ⟨rfl,cap⟩) div

end CollatzMarks.Side
