import CollatzMarks.Allowance.Lift

/-! Any admissible hit of either even cut is already affordable
at six. The visitor clock can be arbitrarily long. -/
namespace CollatzMarks.Allowance
open Thin ClockGap First158 Reverse
open private count_le from CollatzMarks.Window
open private choice from CollatzMarks.First158.Back
variable {p t d s y b : ℕ}

theorem shortcut_cap (side : s=78 ∨ s=80) (path : 2^158 ∣ Side.turn t+1)
    (dst : Side.high 158 t = 2^s*y)
    (lt : p < Side.home t) (mark : p%12=5) (div : 3^(d+1) ∣ Side.input t)
    (hit : (shortcut^[b]) p=y) (cap : odds b p ≤ 166+d) : odds b p ≤ 172 := by
  by_contra! many
  have long : s ≤ b := by
    have le : odds b p ≤ b := count_le ..
    clear * - side many le; omega
  obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le' long
  let z := (shortcut^[m]) p
  let j := odds s z
  have go : (shortcut^[s]) z=y := by
    unfold z; rw [←Function.iterate_add_apply,Nat.add_comm,←eq,hit]
  have sum : odds m p+j=odds b p := by
    unfold j z; rw [←LocalFloor.score_add,←eq]
  have low : j ≤ s := count_le ..
  have top := top_div path dst
  have dv : 3^j ∣ 2^s*y+1 := (pow_dvd_pow 3 (by clear * - side low; omega : j≤159)).trans top
  have len : 0 < s := by clear * - side; omega
  obtain ⟨c,pos,small,near⟩ := ClockGap.offset len go (Nat.add_sub_of_le low) dv
  change 3^j*(z+c) = _ at near
  have cheap : p < 13181+128*Side.input t := by
    clear * - lt; unfold Side.home at lt; unfold Side.input; omega
  have bal := Side.height path
  rw [dst] at bal
  by_cases one : c=1
  · subst c
    have last : j ≤ 1 := only_one len go near
    have param : 32*(Side.turn t+1) = 675807+6561*Side.input t := by
      unfold Side.turn Side.input; ring
    rcases choice last sum near with ⟨old,fee⟩|⟨old,fee⟩
    · have high : (shortcut^[158]) (Side.turn t) = (shortcut^[m]) p :=
        (Side.price_point path).1.symm.trans (dst.trans old.symm)
      exact Side.no_visit param path cheap mark high (fee.trans_le cap) div
    have scale : 3*(2^158*(z+1)) = 3^158*(Side.turn t+1) := by
      have both : 3*(z+1)=2^s*y+1 := by rw [←old]; ring
      rw [Nat.mul_left_comm,both,bal]
    exact Side.no_entrance param path (by decide) scale cheap mark (b:=m) rfl
      (by clear * - cap fee; omega) div
  have tight : c < 2^s := small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  exact fresh_impossible side cheap mark div go (rfl : odds s z=j)
    (by clear * - one pos; omega : 2≤c) tight near top bal (by rw [sum]; exact many)
    (by rw [sum]; exact cap)

theorem ordinary_cap (side : s=78 ∨ s=80) (path : 2^158 ∣ Side.turn t+1)
    (dst : Side.high 158 t = 2^s*y)
    (lt : p < Side.home t) (mark : p%12=5) (div : 3^(d+1) ∣ Side.input t)
    (hit : (collatzStep^[b]) p=y) (cap : oddMoves p b ≤ 166+d) : oddMoves p b ≤ 172 := by
  have unit : 2^s ≡ 1 [MOD 3] := by rcases side with rfl|rfl <;> decide +kernel
  have tri : 3 ∣ 2^s*y+1 :=
    (pow_dvd_pow 3 (by decide : 1≤159)).trans (top_div path dst)
  have rem : y%3 ≠ 1 := by
    have same := unit.mul_right y
    rw [one_mul] at same
    clear * - same tri; unfold Nat.ModEq at same; omega
  obtain ⟨j,len,go⟩ := AfterTurn.finish rem hit
  change j+odds j p=b at len
  have bill := (Incoming.profile_bill j p).1
  rw [len] at bill
  exact bill.trans_le (shortcut_cap side path dst lt mark div go (bill.symm.trans_le cap))

end CollatzMarks.Allowance
