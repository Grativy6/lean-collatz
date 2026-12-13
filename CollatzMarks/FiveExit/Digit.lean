import CollatzMarks.FiveExit.Flip

/-! Only the last bit of the record varies. At nine blocks the
first question to separate the two answers occurs one tick sooner
and the direction is reversed. -/
namespace CollatzMarks.FiveExit
open Beyond Entrance Reverse IntervalMap
variable {n y k x z d : ℕ}

def cut (k : ℕ) := if k=9 then 120 else deadline k

def Card (k d n : ℕ) := Label k 10 453 n ∧ n%3^d≤1

theorem Card.spec (a : Card k d n) :
    ∃ x, Chain n (pairs k) x ∧ x%1024=453 ∧ Band n n d 8 8 := by
  obtain ⟨v,chain,tag⟩ := (label_iff (by decide : 453%2=1) (by decide : 0<10)).mp a.1
  exact ⟨v,chain,tag,initial chain.head a.2 (by decide)⟩

theorem Card.decide_at (a : Card k d n) (high : 9≤k) :
    ∃ x, Chain n (pairs k) x ∧ x%1024=453 ∧
      (¬Clear n d (cut k) ↔ if k=9 then x%2048=453 else x%2048=1477) := by
  obtain ⟨v,chain,tag,band⟩ := a.spec
  exact ⟨v,chain,tag,reverse chain high tag band⟩

theorem Card.read (a : Card k d n) (b : Card k d y) (high : 9≤k)
    (same : n ≡ y [MOD 2^(7*k+11)]) :
    ¬Clear n d (cut k) ↔ ¬Clear y d (cut k) := by
  obtain ⟨v,l,_,left⟩ := a.decide_at high
  obtain ⟨w,r,_,right⟩ := b.decide_at high
  rw [left,right,show v%2048=w%2048 from (scales l r 11).mp same]

theorem Card.opposite (a : Card k d n) (high : 9≤k) (pos : 0<z) (B : ℕ) :
    ∃ y>B, Card k d y ∧ y ≡ n [MOD 2^(7*k+10)] ∧ y%3^d=n%3^d ∧ Meet y z ∧
       (¬Clear y d (cut k) ↔ Clear n d (cut k)) := by
  obtain ⟨v,l,rem,left⟩ := a.decide_at high
  let u := if v%2048=453 then 1477 else 453
  have odd : u%2=1 := by unfold u;split <;> decide
  obtain ⟨y,big,pass,same,join⟩ := prescribe pos k 11 u d n B
  obtain ⟨w,r,tag⟩ := (label_iff odd (by decide : 0<11)).mp pass
  have eq : w%2048=u := (show w%2048=u%2048 from tag).trans
    (Nat.mod_eq_of_lt (by unfold u;split <;> decide))
  have low : w%1024=453 := by unfold u at eq;split at eq <;> omega
  have mark : Card k d y :=
    ⟨(label_iff (by decide : 453%2=1) (by decide : 0<10)).mpr ⟨w,r,low⟩,
      (show y%3^d=n%3^d from same).le.trans a.2⟩
  refine ⟨y,big,mark,(scales r l 10).mpr (low.trans rem.symm),same,join,?_⟩
  have other := reverse r high low (initial r.head mark.2 (by decide))
  have opposite := left.not
  rw [not_not] at opposite
  rw [opposite,cut,other,eq]
  unfold u;split_ifs <;> omega

theorem Card.short (a : Card k d n) (high : 3≤k) (low : k<9) (j : ℕ) :
    Clear n d j ↔ j<deadline k := by
  obtain ⟨v,c,tag,band⟩ := a.spec
  unfold deadline
  split
  · exact before_five c high (by omega) tag band j
  rw [if_pos (by omega : k≤8)]
  exact before_nine c (by omega) (by omega) tag band j

theorem survivor (k d B : ℕ) (high : 9≤k) :
    CollatzTarget ↔ ∀ n>B, Card k d n → Clear n d (cut k) → ReachesOne n := by
  constructor
  · exact fun all n big _ _ => all n (by omega)
  intro test z pos
  let u := if k=9 then 1477 else 453
  have odd : u%2=1 := by unfold u;split <;> decide
  obtain ⟨y,big,pass,same,join⟩ := prescribe pos k 11 u d 0 B
  obtain ⟨w,r,tag⟩ := (label_iff odd (by decide : 0<11)).mp pass
  have eq : w%2048=u := (show w%2048=u%2048 from tag).trans
    (Nat.mod_eq_of_lt (by unfold u;split <;> decide))
  have low : w%1024=453 := by unfold u at eq;split at eq <;> omega
  have mark : Card k d y :=
    ⟨(label_iff (by decide : 453%2=1) (by decide : 0<10)).mpr ⟨w,r,low⟩,
      by rw [show y%3^d=0%3^d from same,Nat.zero_mod];omega⟩
  apply join.reachesOne_iff.mp (test y big mark _)
  by_contra no
  have step := (reverse r high low (initial r.head mark.2 (by decide))).mp no
  rw [eq] at step
  unfold u at step;split at step <;> simp_all

end CollatzMarks.FiveExit
