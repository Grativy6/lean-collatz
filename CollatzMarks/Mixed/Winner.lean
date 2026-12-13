import CollatzMarks.Mixed.Unique
import CollatzMarks.Mixed.Peak

/-! Once direct erasure fails at the combined clocks, the peak
selection gives the only index whose two supplied sub-schedules
work. The claim is about indices, even if a value occurs twice. -/
namespace CollatzMarks.Phase
open Stitch

variable {x z k p q i j : ℕ} {w : List Clocks} {l : List ℕ}

def Retains (x z : ℕ) (w : List Clocks) (l : List ℕ) (i : ℕ) :=
  ∃ v, l[i]?=some v ∧ Shows shortcut x v (schedule (w.take i)) ∧
    Shows shortcut (3*v+2) (3*z+2) (schedule (w.drop i))

private theorem before (path : Route k x z w l) (entry : l[i]?=some p) :
    InBand k p ∧ Chain (InBand k) x p (schedule (w.take i)) := by
  induction path generalizing i with
  | one live =>
    cases i with
    | zero => cases Option.some.inj entry;exact ⟨live,.move rfl⟩
    | succ => simp at entry
  | link live edge _ ih =>
    cases i with
    | zero => cases Option.some.inj entry;exact ⟨live,.move rfl⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at entry
      obtain ⟨last,h⟩ := ih entry
      have joined := (Chain.turn live live.2.2).connect ((Chain.move edge).connect h)
      rw [show ∀ a, join (0,0) a=a from fun a => by simp [join]] at joined
      exact ⟨last,joined⟩

private theorem inside (path : Route k x z w l) (lt : i<j) (first : l[i]?=some p)
    (second : l[j]?=some q) :
    Chain (InBand k) (3*p+2) q (schedule ((w.drop i).take (j-i))) := by
  induction path generalizing i j with
  | one =>
    cases j with
    | zero => omega
    | succ => simp at second
  | link _ edge tail ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [List.getElem?_cons_succ] at second
      cases i with
      | zero =>
        cases Option.some.inj first
        exact (Chain.move edge).connect (before tail second).2
      | succ i =>
        rw [List.getElem?_cons_succ] at first
        rw [List.drop_succ_cons,Nat.succ_sub_succ]
        exact ih (by omega) first second

private theorem splice (u v : List Clocks) :
    schedule (u++v)=join (schedule u) (schedule v) := by
  induction u with
  | nil => simp [schedule,join]
  | cons c w ih => simp only [List.cons_append,schedule,ih,assoc]

private theorem divide (u : List Clocks) (n : ℕ) :
    join (schedule (u.take n)) (schedule (u.drop n))=schedule u := by
  rw [←splice,List.take_append_drop]

theorem Route.two (path : Route k x z w l) (lt : i<j)
    (a : Retains x z w l i) (b : Retains x z w l j) :
    Shows shortcut x (3*z+2) (schedule w) := by
  obtain ⟨p,f,u,v⟩ := a
  obtain ⟨q,g,u',_⟩ := b
  have sum : i+(j-i)=j := by omega
  have sub := divide (w.drop i) (j-i)
  rw [List.drop_drop,sum] at sub
  rw [←sub] at v
  have first := divide (w.take j) i
  rw [List.take_take,min_eq_left lt.le] at first
  rw [←first] at u'
  have part : (w.take j).drop i=(w.drop i).take (j-i) := by rw [List.take_drop,sum]
  rw [part] at u'
  have answer := two_imply_none (before path f).1.2.2 (inside path lt f g) u v u'
  rw [sub,divide] at answer
  exact answer

theorem Route.winner (path : Route k x z w l)
    (need : ¬Shows shortcut x (3*z+2) (schedule w)) (i : ℕ) :
    Retains x z w l i ↔ i=(pick w).index := by
  have works : Retains x z w l (pick w).index := by
    obtain ⟨v,entry,_,a,b⟩ := path.selected
    exact ⟨v,entry,by rw [(cut w).2.1];exact a,by rw [(cut w).2.2];exact b⟩
  refine ⟨fun h => ?_,fun eq => eq.symm ▸ works⟩
  rcases lt_trichotomy i (pick w).index with lt|eq|gt
  · exact (need (path.two lt h works)).elim
  · exact eq
  · exact (need (path.two gt works h)).elim

end CollatzMarks.Phase
