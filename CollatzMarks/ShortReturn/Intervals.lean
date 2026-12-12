/- Finite rectangle argument from Room B, guarded/gaps/Intervals.lean. -/
import CollatzMarks.Returns.ClockCheck
import CollatzMarks.Cluster.Inverse

/-! Two clock readings may cost different numbers of ordinary steps.
The proofs concern exact finite rectangles, including their boundary. -/
namespace CollatzMarks.ClockGap

open ClockCheck Cluster

def Corner (f : ℕ → ℕ) (x y i j : ℕ) :=
  ∀ a ≤ i, ∀ b ≤ j, (f^[a]) x=(f^[b]) y ↔ a=i ∧ b=j

theorem advance {f : ℕ → ℕ} {x y i j : ℕ} (d : ℕ) (e : (f^[i]) x=(f^[j]) y) :
    (f^[d+i]) x=(f^[d+j]) y := by rw [Function.iterate_add_apply,Function.iterate_add_apply,e]

theorem aligned {f : ℕ → ℕ} {x y i j a b w : ℕ}
    (p : (f^[i]) x=w) (q : (f^[j]) y=w)
    (ax : ∀ r < i, (f^[r]) x≠w) (ay : ∀ s<j, (f^[s]) y≠w)
    (ha : a ≤ i) (hb : b≤j) (hit : (f^[a]) x=(f^[b]) y) : i-a=j-b := by
  rcases lt_trichotomy (i-a) (j-b) with lt|eq|gt
  · have e := advance (i-a) hit
    rw [Nat.sub_add_cancel ha,p] at e
    exact False.elim (ay _ (by omega) e.symm)
  · exact eq
  · have e := advance (j-b) hit
    rw [Nat.sub_add_cancel hb,q] at e
    exact False.elim (ax _ (by omega) e)

theorem corner {f : ℕ → ℕ} {x y i j w : ℕ}
    (p : (f^[i+1]) x=w) (q : (f^[j+1]) y=w)
    (ax : ∀ r ≤ i, (f^[r]) x≠w) (ay : ∀ s≤j, (f^[s]) y≠w)
    (last : (f^[i]) x≠(f^[j]) y) : Corner f x y (i+1) (j+1) := by
  intro a ha b hb
  constructor
  · intro hit
    have eq := aligned p q (fun _ h => ax _ (by omega)) (fun _ h => ay _ (by omega)) ha hb hit
    by_cases stop : a=i+1
    · exact ⟨stop,by omega⟩
    have e := advance (i-a) hit
    rw [show i-a+a=i by omega,show i-a+b=j by omega] at e
    exact False.elim (last e)
  · rintro ⟨rfl,rfl⟩
    exact p.trans q.symm

structure Reading (g : Bool) (x y i j a b w : ℕ) : Prop where
  pointX : ((move g)^[i]) x=w
  pointY : ((move g)^[j]) y=w
  stepsX : elapsed g i x=a
  stepsY : elapsed g j y=b
  unique : Corner (move g) x y i j

theorem certify {g : Bool} {x y p q w : Line} {i j a b : ℕ}
    (left : check g p w i a x = true) (right : check g q w j b y = true)
    (sep : p.apart q) (z : ℕ) :
    Reading g (x.eval z) (y.eval z) (i+1) (j+1) a b (w.eval z) := by
  obtain ⟨l,lx,t,u⟩ := sound left z
  obtain ⟨r,rx,s,v⟩ := sound right z
  exact ⟨lx,rx,t,s,corner lx rx u v (by rw [l,r];exact Line.ne sep z)⟩

end CollatzMarks.ClockGap
