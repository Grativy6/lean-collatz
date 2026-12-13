import CollatzMarks.Mixed.Modulus

/-! Five classes excluded by the third original step. Each
admits a smaller partner. On sufficiently large single-even
turns, eleven extra odd moves are both necessary and sufficient. -/
namespace CollatzMarks.Entrance
open Reverse ExitBudget IntervalMap
open private window_top from CollatzMarks.Mixed.Reading
variable {d r k a b : ℕ}

theorem short_iff (side : k%4=3) (size : 6^d≤k) : Quick k d ↔ readAt 1 d k=true := by
  have run : 2^1∣k+1 := by norm_num;omega
  have aux : 2^1∣2*k+1+1 := by norm_num
  rw [readAt,Bool.or_eq_true,←arrive (by decide : 0<1) size (by decide : 0<1) (by omega) run,
    ←arrive (by decide : 0<2) size (by decide : 0<1) (by omega) aux,←window_top (by decide : 0<1) run (le_refl k),
    ←window_top (by decide : 0<1) aux (by omega : k≤2*k+1)]
  constructor
  · rintro ⟨p,pos,lt,h|h⟩
    · exact .inl ⟨p,pos,lt,h⟩
    exact .inr ⟨p,pos,lt,h⟩
  rintro (⟨p,pos,lt,h⟩|⟨p,pos,lt,h⟩)
  · exact ⟨p,pos,lt,.inl h⟩
  exact ⟨p,pos,lt,.inr h⟩

def samples : List (ℕ × ℕ) :=
  [(1989,1471),(160020,118399),(88227,65279),(158463,117247),(157771,116735)]

def base (a : ℕ) := a+177147*((a+1)%4)
def validate (w : ℕ × ℕ) :=
  decide (0<w.2 ∧ w.2<w.1 ∧ w.1<177147 ∧ base w.1%4=3 ∧
    shortcutProfile 17 w.2=(13,9*w.1+5)) && !readAt 1 11 (base w.1)

set_option maxRecDepth 8000 in
private theorem valid : samples.all validate=true := by decide +kernel

theorem compare (tag : k%177147=a) (side : k%4=3) (mem : (a,b)∈samples) :
    let p := 131072*(k/177147)+b
    0<p ∧ p<k ∧ (collatzStep^[31]) p=(collatzStep^[3]) k ∧
    oddMoves p 31=13 ∧ oddMoves k 3=2 ∧ (6^11≤k → ¬Quick k 11) := by
  have validRow := List.all_eq_true.mp valid (a,b) mem
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at validRow
  obtain ⟨⟨lo,lt,hi,par,profile⟩,miss⟩ := validRow
  have h := path profile (k/177147)
  intro p
  change (collatzStep^[30]) p=1594323*(k/177147)+(9*a+5) ∧ oddMoves p 30=13 at h
  obtain ⟨eq,cost⟩ := third_step side
  have val : 1594323*(k/177147)+(9*a+5)=2*(collatzStep^[3]) k := by
    rw [eq];omega
  refine ⟨by unfold p;omega,by unfold p;omega,?_,?_,cost,?_⟩
  · rw [show 31=30+1 by rfl,Function.iterate_succ_apply',h.1,val]
    exact (show ∀ x, collatzStep (2*x)=x by intro x;simp [collatzStep]) _
  · rw [show 31=30+1 by rfl,oddMoves,h.1,h.2,val]
    exact congrArg (13+·) ((show ∀ x, oddUpdate (2*x)=0 by intro x;simp [oddUpdate]) _)
  intro big
  have same : k ≡ base a [MOD 177147] := by
    unfold base
    exact (show k ≡ a [MOD 177147] from tag.trans (Nat.mod_eq_of_lt hi).symm).trans
      (Nat.left_modEq_add_iff.mpr (dvd_mul_right ..))
  have low : 2^1∣k+1 := by norm_num;omega
  have next : 2^1∣base a+1 := by norm_num;omega
  rw [short_iff side big,same_column (d:=11) same low next,miss]
  decide

theorem exact_price (tag : k%177147=a) (mem : (a,b)∈samples) (turn : Turn k r)
    (long : 2≤r) (size : 6^11≤k) : Has k r d ↔ 11≤d := by
  obtain ⟨pos,small,hit,paid,cost,no⟩ := compare tag (phase turn long) mem
  constructor
  · intro yes
    by_contra! early
    obtain ⟨p,hp,lt,h⟩ := (substitute turn long (by norm_num at size;omega)
      (by omega : d≤10)).mp yes
    have more {n : ℕ} (a : Seen p n d 1) : Seen p n 11 1 := by
      obtain ⟨i,lo,j,go,bill⟩ := a
      exact ⟨i,lo,j,go,by omega⟩
    exact no size ⟨p,hp,lt,h.imp more more⟩
  intro le
  exact ⟨_,pos,small,3,by omega,31,hit,by omega⟩

theorem necessary (bad : Minimum k) (mem : (a,b)∈samples) : k%177147≠a := by
  intro tag
  obtain ⟨pos,small,hit,_⟩ := compare tag bad.mod_four mem
  exact small.not_ge (bad.floor pos ⟨3,31,hit.symm⟩)

/-- Every positive component and every exact initial rise at least
two contains arbitrarily large examples with this new minimum. -/
theorem every_rise {z : ℕ} (pos : 0<z) (long : 2≤r) (B : ℕ) (mem : (a,b)∈samples) :
    ∃ k>B, Turn k r ∧ Meet k z ∧ k%177147=a ∧
      (∀ d, Has k r d ↔ 11≤d) ∧ ¬Quick k 11 ∧
        ∀ p, 0<p → p<k → ¬Seen p k 11 2 := by
  have validRow := List.all_eq_true.mp valid (a,b) mem
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at validRow
  have bound := validRow.1.2.2.1
  obtain ⟨k,large,same,t,visit⟩ := every_component pos r 11 a (max B (6^11))
  have high : 6^11≤k := by omega
  have label : k%177147=a :=
    (show k%177147=a%177147 from same).trans (Nat.mod_eq_of_lt bound)
  have side := phase t long
  have no := (compare label side mem).2.2.2.2.2 high
  exact ⟨k,by omega,t,visit,label,fun _ => exact_price label mem t long high,
    no,fun _ h le => second_elim h le side no⟩

end CollatzMarks.Entrance
