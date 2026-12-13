import CollatzMarks.Across.Race

/-! No finite forward parity record separates these three
direct prices. The thirteenth trit separates all three examples
and decides the twelve-odd question on their whole common stem. -/
namespace CollatzMarks.Across
open LocalFloor Route
open private affine from CollatzMarks.Beyond.Label
variable {b n p j h : ℕ}

theorem at_best (ok : Best n h j) (k : ℕ) : Direct n k ↔ h ≤ k := by
  constructor
  · rintro ⟨p,small,mark,i,hit,cost⟩
    exact (ok.2 p small mark i hit).1.trans cost
  intro le
  obtain ⟨p,small,mark,hit,cost⟩ := ok.1
  exact ⟨p,small,mark,j,hit,cost.trans_le le⟩

theorem last_trit (mark : n%12=5) (low : n%531441=61373) :
    Direct n 12 ↔ n%1594323=1124255 := by
  have pos : n%1594323=61373 ∨ n%1594323=592814 ∨ n%1594323=1124255 := by
    rw [show 1594323=531441*3 by decide,Nat.mod_mul,low]
    rcases ((show ∀ y : ℕ, y%3=0 ∨ y%3=1 ∨ y%3=2 by intro y; omega) (n/531441)) with e|e|e <;>
      rw [e] <;> decide
  rcases pos with a|a|a
  · have alt : Best 61373 13 33 := at_thirteen 0
    rw [visible mark (by decide : 61373%12=5) le_rfl a,at_best alt,a]
    decide
  · have alt : Best 2187137 14 35 := at_fourteen 0
    rw [visible mark (by decide : 2187137%12=5) le_rfl a,at_best alt,a]
    decide
  have alt : Best 4312901 12 31 := at_twelve 0
  rw [visible mark (by decide : 4312901%12=5) le_rfl a,at_best alt,a]
  decide

def Asks (n L x h j : ℕ) :=
  Same L n x ∧ x%531441=61373 ∧ Best x h j

theorem align_race (tag : n%2187=137) (mark : n%12=5)
    (start : b%12=5) (stem : b%531441=61373)
    (proof : ∀ q, Best ((track b).value q) h j) (L floor : ℕ) :
    ∃ x > floor, Asks n L x h j := by
  let k := max L 11
  obtain ⟨v,eq⟩ := affine ((by decide : Nat.Coprime 2 14348907).pow_left k)
    (Nat.two_pow_pos _) (by decide) (b/4) (n/4)
  let q := v+2^k*(floor+1)
  have step : q ≡ v [MOD 2^k] := Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)
  have hi : 14348907*q+b/4 ≡ n/4 [MOD 2^k] :=
    ((step.mul_left _).add_right _).trans eq
  have bin := (hi.mul_left 4).add_right 1
  let x := (track b).value q
  have form : x=57395628*q+b := rfl
  rw [show 4*(14348907*q+b/4)+1=x by clear * - form start; omega,
    show 4*(n/4)+1=n by clear * - mark; omega] at bin
  have big : floor < x := by
    have := Nat.le_mul_of_pos_left (floor+1) (Nat.two_pow_pos k)
    clear * - form this; unfold q at form; omega
  have shared : x%531441=61373 := by
    rw [form,show 57395628*q=531441*(108*q) by ring,Nat.mul_add_mod_self_left,stem]
  have row : key n=key x := Prod.ext
    (bin.symm.of_dvd (pow_dvd_pow 2 (show 11 ≤ k from le_max_right ..)))
    (show n%2187=x%2187 by
      rw [tag,←Nat.mod_mod_of_dvd x (by decide : 2187∣531441),shared])
  exact ⟨x,big,⟨row,(Carry.same_iff ..).mpr (bin.symm.of_dvd (pow_dvd_pow 2
    (show L ≤ k from le_max_left ..)))⟩,shared,proof q⟩

theorem triple (tag : n%2187=137) (mark : n%12=5) (L floor : ℕ) :
    (∃ x > floor, Asks n L x 12 31) ∧
    (∃ y > floor, Asks n L y 13 33) ∧
    (∃ z > floor, Asks n L z 14 35) :=
  ⟨align_race tag mark (by decide) (by decide) at_twelve L floor,
   align_race tag mark (by decide) (by decide) at_thirteen L floor,
   align_race tag mark (by decide) (by decide) at_fourteen L floor⟩

end CollatzMarks.Across
