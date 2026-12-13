import CollatzMarks.Second.Modulus

/-! A smaller sender reaching L(n+1)+w where 0<w<L has to
beat the slope L. For n at least 6^d that test is exact and can
be read from the final d trits alone. -/
namespace CollatzMarks.Second
open Reverse Thin Entrance Incoming IntervalMap
open private digits from CollatzMarks.Mixed.Slope
open private envelope count_le from CollatzMarks.Window
variable {n p w x y d L t r s b c : ℕ}

private theorem cheap (size : 6^d≤n) (small : p<n) (pos : 0<L)
    (low : L*(n+1)≤y) (hit : (shortcut^[t]) p=y)
    (fee : odds t p≤d) : L*2^t<3^(odds t p) := by
  let a := odds t p
  have le : a≤t := count_le ..
  have split : 2^t=2^a*2^(t-a) := by rw [←pow_add,Nat.add_sub_of_le le]
  have growth := rearrange t p
  rw [hit] at growth
  have cost : L*2^a*2^(t-a)*(n+1)≤3^a*(p+2^(t-a)) := by
    rw [Nat.mul_assoc L,←split,Nat.mul_comm L,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (low.trans (Nat.le_succ y))).trans growth
  have paid : 0<a := by
    by_contra! no
    rw [show a=0 by omega,pow_zero,pow_zero,Nat.sub_zero,Nat.mul_one,Nat.one_mul] at cost
    have large : 2^t*(n+1)≤p+2^t :=
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ pos)).trans cost
    rw [Nat.mul_succ] at large
    have := Nat.le_mul_of_pos_left n (Nat.two_pow_pos t)
    omega
  rw [split,←Nat.mul_assoc]
  exact digits paid rfl rfl pos ((Nat.pow_le_pow_right (by decide : 0<6) fee).trans size) small cost

theorem exact_bill (size : 6^d≤n) (odd : y%2=1) (pos : 0<L)
    (low : L*(n+1)≤y) (high : y+1≤L*(n+2)) :
    Sender n y d ↔ Wins y d L 1 (2*d) := by
  constructor
  · rintro ⟨p,hp,lt,j,go,price⟩
    obtain ⟨t,hit,clock⟩ := Cycle.ordinary_to_short odd go
    have eq := (profile_bill t p).1
    rw [clock] at eq
    have fee := eq.ge.trans price
    have win := cheap size lt pos low hit fee
    have hi : 2^t<2^(2*d) := by
      rw [pow_mul]
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ pos)
        (win.trans_le ((Nat.pow_le_pow_right (by decide : 0<3) fee).trans
          (Nat.pow_le_pow_left (by decide) _)))
    have le : t≤2*d := le_of_not_gt fun h => hi.not_ge (Nat.pow_le_pow_right (by decide) h.le)
    exact ⟨p,hp,t,le,hit,fee,by simpa using win⟩
  rintro ⟨p,hp,t,_,hit,fee,win⟩
  rw [one_mul] at win
  have step := (envelope t p).1
  rw [hit] at step
  change 3^(odds t p)*(p+1)≤_ at step
  have limit : 3^(odds t p)≤n :=
    (Nat.pow_le_pow_right (by decide : 0<3) fee).trans
      ((Nat.pow_le_pow_left (by decide : 3≤6) _).trans size)
  have price : 3^(odds t p)*(p+1)<3^(odds t p)*(n+1) := by
    apply lt_of_le_of_lt (step.trans (Nat.mul_le_mul_left _ high))
    rw [←Nat.mul_assoc,Nat.mul_comm (2^t)]
    have above := Nat.mul_le_mul_right (n+2) (show L*2^t+1≤3^(odds t p) from win)
    rw [Nat.add_mul,one_mul,Nat.mul_add (3^(odds t p))] at above
    rw [Nat.mul_succ (3^(odds t p)) n]
    omega
  have := Nat.lt_of_mul_lt_mul_left price
  obtain ⟨bill,reach⟩ := profile_bill t p
  exact ⟨p,hp,by omega,_,reach.trans hit,bill.le.trans fee⟩

def trits (n d b c w : ℕ) :=
  Pruned.search (target n b c w%3^d) d (2^(b+c+1)) 1 (2*d)

theorem sender_test {a B : ℕ} (ok : Shape r s b c a B w) (size : 6^d≤n) :
    Sender n (target n b c w) d ↔ trits n d b c w=true := by
  have base : 2∣2^(b+c+1)*(n+1) := dvd_mul_of_dvd_left
    (dvd_pow_self 2 (Nat.succ_ne_zero _)) _
  have odd : target n b c w%2=1 := by
    have := ok.2.2.2.2.1
    unfold target;omega
  have high : target n b c w+1≤2^(b+c+1)*(n+2) := by
    unfold target
    rw [show n+2=n+1+1 by omega,Nat.mul_add _ (n+1),Nat.mul_one]
    have := ok.below
    omega
  rw [exact_bill size odd (Nat.two_pow_pos _) (Nat.le_add_right ..) high,
    trits,Pruned.agree]
  exact (semantics (by omega : 0<target n b c w) (Nat.mod_add_div _ (3^d)).symm).symm

end CollatzMarks.Second
