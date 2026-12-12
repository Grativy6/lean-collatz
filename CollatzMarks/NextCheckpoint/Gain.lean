import CollatzMarks.NextCheckpoint.Sync

/-! No independent time cutoff on the incoming path. Above an explicit
floor the ratio test is necessary as well as sufficient. -/
namespace CollatzMarks.Incoming
open Thin Reverse IntervalMap
open private count_le profile_end envelope from CollatzMarks.Window

variable {s d h n p : ℕ}

private theorem advantage (odd : n%2=1) (floor : 2^(d+4)*3^d≤n)
    (small : p<n) (hit : (shortcut^[s]) p=shortcut n) (cost : odds s p≤d+1) :
    3*2^s<2*3^(odds s p) := by
  obtain ⟨twice,high,_⟩ := turn odd
  have many : 2≤s := by
    by_contra! few
    interval_cases s
    · rw [Function.iterate_zero_apply] at hit;omega
    rw [Function.iterate_one,shortcut] at hit
    split at hit <;> omega
  let a := odds s p
  let G := 3^a
  let E := 2*2^a
  let y := shortcut n
  have raw : 2^s*(y-E)≤G*p := by
    have visit : (collatzStep^[s+a]) p=y := (profile_bill s p).2.trans hit
    have est := Alternates.bill visit (profile_bill s p).1
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos a)
    rw [←Nat.mul_assoc,←pow_add,Nat.add_comm a s,←Nat.mul_assoc,←mul_pow]
    exact est
  by_contra! lost
  have strict : 2*G+1≤3*2^s := by
    have four : 4∣2^s := pow_dvd_pow 2 many
    have oddG : G%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
    change 2*G≤3*2^s at lost
    omega
  have limit : 4*G*E≤3*n := by
    calc
      _ = 8*3^a*2^a := by unfold G E;ring
      _ ≤ 8*3^(d+1)*2^(d+1) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) cost))
        (Nat.pow_le_pow_right (by decide) cost)
      _ = 3*(2^(d+4)*3^d) := by rw [pow_succ,pow_succ 2,pow_add 2];ring
      _ ≤ _ := Nat.mul_le_mul_left _ floor
  have e : E≤2*G := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have start : 2*y=3*n+1 := twice
  have comp : (2*G+1)*(y-E)≤3*(G*p) :=
    (Nat.mul_le_mul_right _ strict).trans (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ raw)
  have lower : G*(2*y)=G*(3*n+1) := congrArg _ start
  have margin := Nat.mul_le_mul_left G (show p+1≤n from small)
  rw [Nat.mul_sub] at comp
  rw [Nat.mul_add] at margin
  ring_nf at lower limit comp margin
  omega

theorem exact_gain (odd : n%2=1) (floor : 2^(d+4)*3^d≤n) (budget : 3^d<2^h) :
    Contact n d ↔ Wins (shortcut n) (d+1) 3 2 h := by
  rw [compressed odd]
  constructor
  · rintro ⟨p,pos,small,s,hit,cap⟩
    have gain := advantage odd floor small hit cap
    have le : s≤h := by
      by_contra! more
      have lo := Nat.pow_le_pow_right (by decide : 0<2) more
      have hi := Nat.pow_le_pow_right (by decide : 0<3) cap
      rw [pow_succ] at lo hi
      omega
    exact ⟨p,pos,s,le,hit,cap,gain⟩
  rintro ⟨p,pos,s,_,hit,cap,gain⟩
  have paid := (envelope s p).1
  rw [hit] at paid
  change 3^(odds s p)*(p+1)≤_ at paid
  refine ⟨p,pos,?_,s,hit,cap⟩
  have step := (turn odd).1
  have cmp : 2*3^(odds s p)*(p+1)<2*3^(odds s p)*(n+1) := by
    calc
      _ ≤ 2*(2^s*(shortcut n+1)) := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left 2 paid
      _ = 3*2^s*(n+1) := by
        rw [Nat.mul_left_comm, show 2*(shortcut n+1)=3*(n+1) by omega];ring
      _ < _ := Nat.mul_lt_mul_of_pos_right gain (by omega)
  have := lt_of_mul_lt_mul_left' cmp
  omega

end CollatzMarks.Incoming
