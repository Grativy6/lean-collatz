import CollatzMarks.Second.Limit

/-! The finite seed test is necessary and sufficient when the
path to the lifted seed is checked too. A small seed alone is
only a candidate, because it omits the input prefix. -/
namespace CollatzMarks.Second.Line
open Entrance Reverse Thin
open private profile_end from CollatzMarks.Window
variable {d q C w t p : ℕ}

def Admits (d C w t : ℕ) :=
  w%2=1 ∧ (shortcut^[t]) w=92 ∧ odds t w=d+37 ∧ 2^C*(w+1)<30*3^C

def raised (t q w : ℕ) := 2^t*(4*q)+w

theorem return_path (hit : (shortcut^[t]) w=92) (bill : odds t w=d+37) (q : ℕ) :
    (collatzStep^[t+(d+37)]) (raised t q w)=height d q ∧
    oddMoves (raised t q w) (t+(d+37))=d+37 := by
  have prof : shortcutProfile t w=(d+37,92) := Prod.ext bill ((profile_end ..).trans hit)
  exact path prof (4*q)

theorem restore (hit : (shortcut^[t]) w=92) (bill : odds t w=d+37)
    (prefixHit : AtCost p (raised t q w) C) :
    Seen p (start d q) (d+C) 94 := by
  rw [at_last,(at_94 ..).1,(at_94 ..).2,show 37+(d+C)=C+(d+37) by omega]
  have step := return_path hit bill q
  exact Second.append prefixHit ⟨_,step.1,step.2.le⟩

theorem test_iff :
    Visit (start d q) (d+C) 94 ↔
      ∃ w t, Admits d C w t ∧ Sender (start d q) (raised t q w) C := by
  constructor
  · rintro ⟨p,hp,lt,seen⟩
    obtain ⟨x,i,odd,hit,bill,size,pref⟩ := through lt seen
    exact ⟨x,i,⟨odd,hit,bill,size⟩,p,hp,lt,pref⟩
  rintro ⟨w,t,⟨_,hit,bill,_⟩,p,hp,lt,pref⟩
  exact ⟨p,hp,lt,restore hit bill pref⟩

theorem price_limit (yes : Admits d C w t)
    (ok : Sender (start d q) (raised t q w) C) :
    2^C*(2^t*(4*q)+w+1)≤3^C*(2^59*(3^d*q)+27) := by
  obtain ⟨p,_,small,j,hit,bill⟩ := ok
  have odd : raised t q w%2=1 := by
    have hw := yes.1
    have even : 2∣2^t*(4*q) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 2∣4) _) _
    unfold raised;omega
  exact paid small hit odd bill

theorem delayed_with_drop (C : ℕ) :
    ∃ D, ∀ d≥D, ∀ q, (∀ H, Visit (start d q) (d+C) H ↔ 95≤H) ∧
      (∀ i ≤ 95, start d q≤(collatzStep^[i]) (start d q)) ∧
      (collatzStep^[96]) (start d q)<start d q := by
  obtain ⟨D,h⟩ := eventual C
  exact ⟨D,fun d le q => ⟨h d le q,(exact_drop d q).1,(exact_drop d q).2.2⟩⟩

theorem every_component {z : ℕ} (pos : 0<z) (C B : ℕ) :
    ∃ D, ∀ d≥D, ∃ q>B, Meet (start d q) z ∧
      ∀ H, Visit (start d q) (d+C) H ↔ 95≤H := by
  obtain ⟨D,h⟩ := eventual C
  refine ⟨D,?_⟩
  intro d le
  obtain ⟨q,lo,_,hit⟩ := Progression.meets_every_address pos 59 d 27 (B+1)
  rw [Nat.add_comm 27,Nat.mul_assoc] at hit
  exact ⟨q,lo,hit,h d le q⟩

end CollatzMarks.Second.Line
