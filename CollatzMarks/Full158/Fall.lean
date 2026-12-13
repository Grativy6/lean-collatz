import CollatzMarks.Full158.Narrow

/-! Push a meeting on the falling side back through the cut,
then return along the climb. Keep the same visitor. -/
namespace CollatzMarks.Full158
open Thin ClockGap Reverse Entrance
open private count_le from CollatzMarks.Window
variable {p t r s v i d : ℕ}

def Inherited (p : ℕ) (r t : ℕ) (i : ℕ) :=
  ∃ m, ((shortcut^[m]) p=Side.high r t ∧ odds m p=odds i p) ∨
    (3*((shortcut^[m]) p)+2=Side.high r t ∧ odds m p+1=odds i p)

theorem back (rise : 2^r ∣ Side.turn t+1) (long : 3 ≤ r) (dl : d ≤ 12)
    (lt : p < Side.home t) (mark : p%12=5)
    (cap : odds i p ≤ 8+r+d) (old : Inherited p r t i) :
    Seen p (Side.home t) d 20 := by
  obtain ⟨m,alt⟩ := old
  obtain ⟨bill,go⟩ := Incoming.profile_bill m p
  rcases alt with ⟨hit,cost⟩|⟨hit,cost⟩
  · exact top rise lt mark dl ⟨_,go.trans hit,by omega⟩
  exact False.elim (side rise long lt mark dl hit ⟨_,go,by omega⟩)

theorem height_bound (path : 2^r ∣ Side.turn t+1)
    (dst : Side.high r t = 2^s*v) :
    3^r*(Side.turn t+1) ≤ 2^(r+s)*(v+1) := by
  rw [←Side.height path,dst,pow_add,Nat.mul_assoc,Nat.mul_succ (2^s)]
  exact Nat.mul_le_mul_left _ (by have := Nat.two_pow_pos s; omega)

theorem pull (path : 2^r ∣ Side.turn t+1) (long : 156 ≤ r)
    (dst : Side.high r t = 2^78*v)
    (lt : p < Side.home t) (mark : p%12=5)
    (hit : (shortcut^[i]) p=v) (cost : odds i p ≤ r+20) : Inherited p r t i := by
  have e := Nat.add_sub_of_le (show odds i p ≤ i from count_le ..)
  have norm := (Side.scaled e).2
  rw [hit] at norm
  have rise : 2^r ≤ Side.turn t+1 := Nat.le_of_dvd (Nat.succ_pos _) path
  have gap : 8*p < 5*(Side.turn t+1) := by
    clear * - lt; unfold Side.home at lt; unfold Side.turn; omega
  have cheap := expensive (k:=6) cost (by omega : 78+6+11 ≤ r) rise gap (height_bound path dst)
    (by rw [e]; exact norm :
      2^(odds i p+(i-odds i p))*(v+1) ≤ 3^odds i p*(p+2^(i-odds i p)))
  unfold Inherited
  rw [dst]
  exact reduce long (by omega) hit (First158.top_div path dst) e (eleven cost cheap) cheap

theorem transfer (seg : segmentAt r s t) (long : 3 ≤ r) (even : Even s)
    (keep : ∀ b, (shortcut^[b]) p=(collatzStep^[whenAt r s]) (Side.home t) →
        odds b p ≤ 8+r+d → Inherited p r t b)
    (dl : d ≤ 12) (lt : p < Side.home t) (mark : p%12=5) :
    Seen p (Side.home t) d (whenAt r s) ↔ Seen p (Side.home t) d 20 := by
  refine ⟨?_, fun yes => yes.extend (by unfold whenAt; omega)⟩
  obtain ⟨dst,cost⟩ := fall_at seg
  have y := First158.top_div seg.1 dst
  have rem : (collatzStep^[whenAt r s]) (Side.home t)%3 ≠ 1 := by
    have div := (pow_dvd_pow 3 (by omega : 1 ≤ r+1)).trans y
    have unit : 2^s ≡ 1 [MOD 3] := by
      obtain ⟨m,hm⟩ := even
      rw [hm,←Nat.two_mul,pow_mul]
      simpa only [one_pow] using (by decide : (2:ℕ)^2 ≡ 1 [MOD 3]).pow m
    have same := unit.mul_right ((collatzStep^[whenAt r s]) (Side.home t))
    rw [one_mul] at same
    clear * - same div; unfold Nat.ModEq at same; omega
  rw [at_last,cost]
  rintro ⟨j,go,le⟩
  obtain ⟨b,price,hit⟩ := AfterTurn.finish rem go
  change b+odds b p=j at price
  rw [←price,(Incoming.profile_bill ..).1] at le
  exact back seg.1 long dl lt mark le (keep b hit (by omega))

theorem through_78 (seg : segmentAt r 78 t) (long : 156 ≤ r)
    (dl : d ≤ 12) (lt : p < Side.home t) (mark : p%12=5) :
    Seen p (Side.home t) d (whenAt r 78) ↔ Seen p (Side.home t) d 20 :=
  transfer seg (by omega) (by decide) (fun _ hit cap => pull seg.1 long (fall_at seg).1 lt mark hit (by omega)) dl lt mark

end CollatzMarks.Full158
