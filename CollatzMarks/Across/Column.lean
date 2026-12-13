import CollatzMarks.Across.Frontier

/-! Read the old t = 706 mod 729 rule on every checkpoint in
the same ternary column. The matching high digits can be chosen
independently of every finite binary window. -/
namespace CollatzMarks.Across
open Reverse Entrance
open private affine from CollatzMarks.Beyond.Label
open private remove_threes from CollatzMarks.Side.Modulus
variable {n t p k j h m : ℕ}

theorem home_direct (t k : ℕ) : Direct (Side.home t) k ↔ Side.By t k 0 := by
  unfold Direct Side.By
  simp only [at_last,Function.iterate_zero_apply,oddMoves,Nat.zero_add]

theorem home_mark (t : ℕ) : Side.home t%12=5 := by unfold Side.home; omega

theorem align (tag : n%2187=59) : ∃ t, n ≡ Side.home t [MOD 3^13] := by
  obtain ⟨t,eq⟩ := affine (by decide : Nat.Coprime 729 4096)
    (by decide) (by decide) 390 (n/2187)
  have left := (eq.mul_left' 2187).add_left 59
  rw [show 59+2187*(4096*t+390)=Side.home t by unfold Side.home; ring,
    show 59+2187*(n/2187)=n by omega] at left
  exact ⟨t,left.symm⟩

theorem column59 (mark : n%12=5) (tag : n%2187=59) (cap : k ≤ 12) :
    Direct n k ↔ k=12 ∧ n%1594323=487760 := by
  obtain ⟨a,eq⟩ := align tag
  rw [visible mark (home_mark a) cap (eq.of_dvd (pow_dvd_pow 3 (Nat.succ_le_succ cap))),
    home_direct,Full158.direct_iff cap]
  have key : a%729=706 ↔ Side.home a%1594323=487760 := (Full158.six_trits a 706).symm
  rw [key,show n%1594323=Side.home a%1594323 from eq]

theorem only_clock (mark : n%12=5) (tag : n%2187=59)
    (cap : h ≤ 12) (visit : Visit n h j) : h=12 ∧ j=31 := by
  obtain ⟨a,eq⟩ := align tag
  obtain ⟨x,lt,rem,hit,paid⟩ := (transport mark (home_mark a) cap
    (eq.of_dvd (pow_dvd_pow 3 (Nat.succ_le_succ cap)))).mp visit
  obtain ⟨time,cost,_⟩ := Full158.direct_only lt rem hit (paid.trans_le cap)
  exact ⟨paid.symm.trans cost,time⟩

theorem line (u : ℕ) :
    let p := 481193+1572864*u
    let n := 487760+1594323*u
    p%12=5 ∧ p<n ∧ (collatzStep^[31]) p=n ∧ oddMoves p 31=12 := by
  have go := path (s:=19) (a:=12) (x:=481193) (y:=487760) (by decide +kernel) (3*u)
  rw [show 2^19*(3*u)+481193=481193+1572864*u by ring,
    show 3^12*(3*u)+487760=487760+1594323*u by ring] at go
  exact ⟨by omega,by omega,go⟩

def Decides (m : ℕ) := ∀ n p, n%12=5 → p%12=5 →
  n ≡ p [MOD m] → (Direct n 12 ↔ Direct p 12)

theorem exact_modulus (m : ℕ) : Decides m ↔ 3^13 ∣ m := by
  constructor
  · intro know
    by_contra miss
    obtain ⟨w,co,dv⟩ := remove_threes (k:=12) miss
    have unit : ¬3 ∣ w := Nat.prime_three.coprime_iff_not_dvd.mp co.symm
    have same : Side.home (706+243*w) ≡ Side.home 706 [MOD m] := by
      rw [show Side.home (706+243*w)=Side.home 706+(3^12*w)*4096 by unfold Side.home; ring]
      exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left dv _)
    have answer := know _ _ (home_mark _) (home_mark _) same
    rw [home_direct,home_direct,Full158.direct_iff le_rfl,Full158.direct_iff le_rfl] at answer
    have := (answer.mpr (by decide)).2
    omega
  intro div _ _ a b eq
  exact visible a b le_rfl (eq.of_dvd div)

end CollatzMarks.Across
