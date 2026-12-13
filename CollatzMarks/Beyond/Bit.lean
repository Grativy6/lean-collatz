import CollatzMarks.Beyond.Label

/-! Each record at width 7k+4 admits both answers. An
additional bit settles the deadline. -/
namespace CollatzMarks.Beyond
open IntervalMap Entrance
variable {n x y t d j m : ℕ}

def Window (n t d : ℕ) := Label t 4 5 n ∧ n%3^d≤1

theorem scales (a : Chain n (pairs t) x) (b : Chain y (pairs t) j) (h : ℕ) :
    n ≡ y [MOD 2^(7*t+h)] ↔ x ≡ j [MOD 2^h] := by
  have cp : Nat.Coprime (2^(7*t+h)) (243^t*115) :=
    (((by decide : Nat.Coprime 2 243).pow_left _).pow_right t).mul_right
      ((by decide : Nat.Coprime 2 115).pow_left _)
  have eq : n ≡ y [MOD 2^(7*t+h)] ↔
      243^t*code n ≡ 243^t*code y [MOD 2^(7*t+h)] := by
    refine ⟨fun l => ((l.mul_left 115).add_right 227).mul_left _,?_⟩
    intro l
    rw [code,code,Nat.mul_add,Nat.mul_add (243^t),←Nat.mul_assoc,←Nat.mul_assoc (243^t) 115 y] at l
    exact (l.add_right_cancel' _).cancel_left_of_coprime cp
  rw [eq,←scale a,←scale b,pow_add]
  refine ⟨fun l => ?_,fun l => (((l.mul_left 115).add_right 227).mul_left' _)⟩
  have same := Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos _).ne' l
  exact (same.add_right_cancel' 227).cancel_left_of_coprime
    ((by decide : Nat.Coprime 2 115).pow_left _)

theorem Window.spec (w : Window n (t+3) d) :
    ∃ x, Chain n (pairs (t+3)) x ∧ x%16=5 ∧
       (¬Clear n d (firstTime (t+3)) ↔ x%32=21) := by
  obtain ⟨x,a,eq⟩ := (label_iff (by decide : 5%2=1) (by decide : 0<4)).mp w.1
  have tag : x%16=5 := eq
  exact ⟨x,a,tag,verdict a w.2 tag⟩

theorem Window.read (a : Window n (t+3) d) (b : Window y (t+3) d)
    (eq : n ≡ y [MOD 2^(7*(t+3)+5)]) :
    ¬Clear n d (firstTime (t+3)) ↔ ¬Clear y d (firstTime (t+3)) := by
  obtain ⟨x,l,_,left⟩ := a.spec
  obtain ⟨j,r,_,right⟩ := b.spec
  have same : x%32=j%32 := (scales l r 5).mp eq
  rw [left,right,same]

theorem Window.flip (a : Window n (t+3) d) (pos : 0<x) (B : ℕ) :
    ∃ y>B, Window y (t+3) d ∧ y ≡ n [MOD 2^(7*(t+3)+4)] ∧
      y%3^d=n%3^d ∧ Meet y x ∧
      (¬Clear y d (firstTime (t+3)) ↔ Clear n d (firstTime (t+3))) := by
  obtain ⟨z,l,tag,left⟩ := a.spec
  let w := if z%32=21 then 5 else 21
  have odd : w%2=1 := by unfold w;split <;> decide
  obtain ⟨y,big,pass,same,join⟩ := prescribe pos (t+3) 5 w d n B
  obtain ⟨j,r,held⟩ := (label_iff odd (by decide : 0<5)).mp pass
  have eq : j%32=w := (show j%32=w%32 from held).trans
    (Nat.mod_eq_of_lt (by unfold w;split <;> decide))
  have rem : j%16=5 := by unfold w at eq;split at eq <;> omega
  have win : Window y (t+3) d :=
    ⟨(label_iff (by decide : 5%2=1) (by decide : 0<4)).mpr ⟨j,r,rem⟩,
      (show y%3^d=n%3^d from same).le.trans a.2⟩
  refine ⟨y,big,win,(scales r l 4).mpr (rem.trans tag.symm),same,join,?_⟩
  rw [verdict r win.2 rem,eq]
  have inv := left.not
  rw [not_not] at inv
  rw [inv]
  unfold w;split <;> omega

theorem residual (t d B : ℕ) :
    CollatzTarget ↔ ∀ n>B, Window n (t+3) d → Clear n d (firstTime (t+3)) →
      ReachesOne n := by
  constructor
  · exact fun all n big _ _ => all n (by omega)
  intro test x pos
  obtain ⟨y,big,pass,same,join⟩ := prescribe pos (t+3) 5 5 d 0 B
  obtain ⟨j,r,held⟩ := (label_iff (by decide : 5%2=1) (by decide : 0<5)).mp pass
  have eq : j%32=5 := held
  have rem : j%16=5 := by omega
  have win : Window y (t+3) d :=
    ⟨(label_iff (by decide : 5%2=1) (by decide : 0<4)).mpr ⟨j,r,rem⟩,
      by rw [show y%3^d=0%3^d from same,Nat.zero_mod];omega⟩
  exact join.reachesOne_iff.mp (test y big win
    (by by_contra no;have := (verdict r win.2 rem).mp no;omega))

end CollatzMarks.Beyond
