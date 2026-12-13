import CollatzMarks.Allowance.Cuts

/-! A visit over budget six must leave at least fifteen odd
updates after removing the 158 mirrored ones. Neither entrance
can sustain that charge. -/
namespace CollatzMarks.Allowance
open Thin ClockGap First158
open private count_le from CollatzMarks.Window
variable {p t d s y m c j : ℕ}

theorem fresh_impossible (side : s=78 ∨ s=80) (cheap : p < 13181+128*Side.input t)
    (mark : p%12=5) (div : 3^(d+1) ∣ Side.input t)
    (hit : (shortcut^[s]) ((shortcut^[m]) p) = y)
    (split : odds s ((shortcut^[m]) p) = j)
    (live : 2 ≤ c) (small : c < 2^s)
    (reach : 3^j*((shortcut^[m]) p+c) = 2^s*y+1)
    (top : 3^159 ∣ 2^s*y+1)
    (bal : 2^158*(2^s*y+1) = 3^158*(Side.turn t+1))
    (many : 172 < odds m p+j) (cap : odds m p+j ≤ 166+d) : False := by
  have bound : j ≤ s := split ▸ (show odds s ((shortcut^[m]) p) ≤ s from count_le ..)
  have hi : j ≤ 158 := by clear * - bound side; omega
  have pos : 0 < 158-j := by clear * - bound side; omega
  have rem : 3^(158-j+1) ∣ (shortcut^[m]) p+c :=
    drop reach top (by clear * - hi; omega)
  have unit : p%3 ≠ 0 := by clear * - mark; omega
  have lo : 158-j ≤ odds m p := by clear * - many; omega
  obtain ⟨a,e,_,_,state,payoff,origin,i,priorCost,_,key⟩ := lift unit live rem lo
  obtain ⟨_,above,odd,free⟩ := origin.resolve_left (fun h => pos.ne' h.1)
  have charge := terminal side (SievePath.prime unit m) hit split top reach
  have amount := bill payoff charge
  rw [Nat.sub_add_cancel hi] at amount
  obtain ⟨length,total⟩ := lower_length above amount
  have route := scale key reach bal length hi
  have cost : 15 ≤ odds i p := by clear * - priorCost many hi; omega
  have maxCost : odds i p ≤ 8+d := by clear * - priorCost cap hi; omega
  have param : 32*(Side.turn t+1) = 675807+6561*Side.input t := by
    unfold Side.turn Side.input; ring
  have stop := short cheap mark div param cost maxCost above total route
  rcases roster side state reach split live small above odd free amount stop with
    ⟨rfl,len⟩|⟨rfl,len⟩
  · rw [len] at route
    apply seven cheap mark div cost maxCost
    rw [route,←param,←Nat.mul_assoc]
    rfl
  rw [len] at route
  apply thirteen cheap mark div cost maxCost
  rw [route,←param,←Nat.mul_assoc]
  rfl

end CollatzMarks.Allowance
