import CollatzMarks.Second.General

/-! Bounded-price misses on both rises occur even with both
lengths prescribed and with the orbit component fixed in advance. -/
namespace CollatzMarks.Second
open IntervalMap PairArrival ExitBudget Entrance Reverse
variable {z x r s d : ℕ}

private theorem initial_bits (r s : ℕ) (_live : 1≤s) :
    ∃ u, u%2=1 ∧ (3^r*u)%2^(s+2)=2^(s+1)-1 := by
  let a := 2^(s+1)-1
  have pos := Nat.two_pow_pos (s+1)
  have le : a<2^(s+2) := lt_of_lt_of_le
    (by unfold a;omega : a<2^(s+1)) (Nat.pow_le_pow_right (by decide) (by omega))
  let b := Nat.chineseRemainder
    (((by decide : Nat.Coprime 2 3).pow_left (s+2)).pow_right r) a 0
  obtain ⟨u,eq⟩ := (Nat.modEq_zero_iff_dvd.mp b.property.2)
  have rem : 3^r*u%2^(s+2)=a := by
    rw [←eq]; exact (show b.val%2^(s+2)=a%2^(s+2) from b.property.1).trans (Nat.mod_eq_of_lt le)
  have odd : (3^r*u)%2=1 := by
    rw [←Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (show s+2≠0 by omega)),rem]
    have := dvd_pow_self 2 (show s+1≠0 by omega)
    unfold a;omega
  rw [Nat.mul_mod, (show 3^r%2=1 from Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)),
    one_mul,Nat.mod_mod] at odd
  exact ⟨u,odd,rem⟩

theorem prescribed (pos : 0<z) (long : 2≤r) (live : 1≤s) (d t B : ℕ) :
    ∃ n>B, Turn n r ∧ n ≡ t [MOD 3^d] ∧ Meet n z ∧
      2^s∣halfway n r+1 ∧ ¬2^(s+1)∣halfway n r+1 := by
  obtain ⟨u,odd,rem⟩ := initial_bits r s live
  have upos : 0<u := by omega
  have nz : 0<2^r*u := by positivity
  let b := Nat.chineseRemainder
    (((by decide : Nat.Coprime 2 3).pow_left (r+(s+2))).pow_right d) (2^r*u-1) t
  obtain ⟨q,big,_,join⟩ := Progression.meets_every_address pos (r+(s+2)) d b.val (B+1)
  let n := b.val+2^(r+(s+2))*3^d*q
  have bound : B<n := by
    have := Nat.le_mul_of_pos_left q (by positivity : 0<2^(r+(s+2))*3^d)
    unfold n;omega
  have tag : n ≡ t [MOD 3^d] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) q)).trans b.property.2
  have phase : n+1 ≡ 2^r*u [MOD 2^(r+(s+2))] := by
    have a : n ≡ 2^r*u-1 [MOD 2^(r+(s+2))] :=
      (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) q)).trans b.property.1
    simpa only [Nat.sub_add_cancel nz] using a.add_right 1
  rw [pow_add 2 r] at phase
  have factor : 2^r∣n+1 :=
    Nat.dvd_of_mod_eq_zero ((show (n+1)%2^r=(2^r*u)%2^r from
      phase.of_dvd (dvd_mul_right ..)).trans (Nat.mod_eq_zero_of_dvd (dvd_mul_right ..)))
  obtain ⟨v,base⟩ := factor
  rw [base] at phase
  have co := Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos r).ne' phase
  have same : v%2=u%2 := co.of_dvd (dvd_pow_self 2 (by omega))
  have reading : 3^r*v%2^(s+2)=2^(s+1)-1 :=
    (show 3^r*v%2^(s+2)=3^r*u%2^(s+2) from co.mul_left _).trans rem
  have step : 3^r*v+1=2^(s+1)*(1+2*(3^r*v/2^(s+2))) := by
    have h := Nat.mod_add_div (3^r*v) (2^(s+2))
    rw [reading] at h
    generalize 3^r*v/2^(s+2)=w at h ⊢
    rw [pow_succ 2 (s+1)] at h
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc]
    have := Nat.two_pow_pos (s+1)
    omega
  have four : 4∣3^r*v+1 := by
    rw [step];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 2≤s+1)) _
  have h := end_eq base
  have turn : Turn n r := ⟨v,base,same.trans odd,by omega⟩
  have left := (sizes turn long).2.2.1
  let y := 1+2*(3^r*v/2^(s+2))
  have eq : halfway n r+1=2^s*y := by
    change 3^r*v+1=2^(s+1)*y at step
    rw [pow_succ',Nat.mul_assoc] at step
    omega
  refine ⟨n,bound,turn,tag,join,⟨_,eq⟩,?_⟩
  rw [eq,pow_succ,Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)]
  unfold y;omega

end CollatzMarks.Second
