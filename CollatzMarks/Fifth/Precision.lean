import CollatzMarks.Fifth.Exit

/-! How much ordinary remainder information known on the
live grid? Use the same modulus convention as the three-tick proof. -/
namespace CollatzMarks.Fifth
open LocalFloor Across MovingCut
open private remove_twos from CollatzMarks.Allowance.Modulus
open private bridge from CollatzMarks.MovingCut.Modulus
variable {x y i m k t : ℕ}

theorem same_code (a : key x∈live) (b : key y∈live) (eq : x ≡ y [MOD 3^13]) :
    Fifth.code x=Fifth.code y := index_same (marked a) (marked b) eq

theorem same4 (a : key x∈live) (b : key y∈live) (tri : x ≡ y [MOD 3^13])
    (bit : x ≡ y [MOD 8]) : By x 4 ↔ By y 4 := by
  have col : x%2187=y%2187 := tri.of_dvd (by decide)
  have slot : suffix x=suffix y := by
    have e := congrArg (·/729) (same_code a b tri)
    rw [show Fifth.code x/729=suffix x from Nat.mod_mul_right_div_self (x/12) 729 729,
      show Fifth.code y/729=suffix y from Nat.mod_mul_right_div_self (y/12) 729 729] at e
    exact e
  rw [←Fourth.correct a,←Fourth.correct b]
  simp only [Fourth.cell4,cell,useBoth,label,key,Nat.mod_mod_of_dvd _ (by decide : 8∣2048),
    col,slot,show x%8=y%8 from bit]

theorem arm5 (ok : key x∈live) : x%128=125 ↔ x%16=13 := by
  have shape := rows ok
  unfold Shape at shape
  omega

theorem same5 (a : key x∈live) (b : key y∈live) (tri : x ≡ y [MOD 3^13])
    (bit : x ≡ y [MOD 16]) : By x 5 ↔ By y 5 := by
  have four := same4 a b tri (bit.of_dvd (by decide))
  have five := first5 a
  rw [four,arm5 a,show x%16=y%16 from bit,←arm5 b,same_code a b tri,←first5 b] at five
  have prev := monotone (n:=x) (by decide : 4≤5)
  have next := monotone (n:=y) (by decide : 4≤5)
  tauto

theorem same6 (a : key x∈live) (b : key y∈live) (tri : x ≡ y [MOD 3^13])
    (bit : x ≡ y [MOD 16]) : By x 6 ↔ By y 6 := by
  have five := same5 a b tri bit
  have six := first6 a
  rw [five,show x%16=y%16 from bit,same_code a b tri,←first6 b] at six
  have prev := monotone (n:=x) (by decide : 5≤6)
  have next := monotone (n:=y) (by decide : 5≤6)
  tauto

theorem known (step : 4 ≤ i ∧ i≤6) (a : key x∈live) (b : key y∈live)
    (tri : x ≡ y [MOD 3^13]) (bit : x ≡ y [MOD 16]) : By x i ↔ By y i := by
  rcases (show i=4 ∨ i=5 ∨ i=6 by omega) with rfl|rfl|rfl
  · exact same4 a b tri (bit.of_dvd (by decide))
  · exact same5 a b tri bit
  exact same6 a b tri bit

theorem binary (step : 4 ≤ i ∧ i≤6) (know : Determines i m)
    (a : key x∈live) (b : key y∈live)
    (diff : y=x+2^k*3^13*t) (yes : By x i) (no : ¬By y i) : 2^(k+1) ∣ m := by
  by_contra miss
  obtain ⟨v,odd,dv⟩ := remove_twos miss
  have pos : 0<v := by rw [Nat.odd_iff] at odd;omega
  have mul : m ∣ (2^k*3^13*t)*v := by
    rw [show 2^k*3^13*t*v=2^k*v*(3^13*t) by ring]
    exact dvd_mul_of_dvd_left dv _
  obtain ⟨z,eq,same⟩ := bridge mul ((Nat.coprime_two_right.mpr odd).pow_right 11).symm
    pos (by decide) x
  rw [←diff] at same
  have bin : z ≡ y [MOD 2048] := same.of_dvd (dvd_mul_left (2^11) _)
  have tri : z ≡ y [MOD 3^13] := same.of_dvd (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have alive : key z∈live := by
    rw [show key z=key y from Prod.ext bin (tri.of_dvd (by decide))]
    exact b
  exact no ((known step alive b tri (bin.of_dvd (by decide))).mp
    ((know z x alive a eq).mpr yes))

end CollatzMarks.Fifth
