import CollatzMarks.Mixed.Chain
import CollatzMarks.Mixed.Peak

/-! Connect the executable progression checker to the one-switch
bound. Stop at a smaller positive value or at a site whose half works.
The prefix and retained site can depend on the lift q. -/
namespace CollatzMarks.Phase
open Stitch Mixed

def Finish (k x : ℕ) :=
  (0<x ∧ x<k) ∨ (2≤x ∧ x<2*k ∧ ¬Live x)

def ticks (c : Char) : Clocks :=
  if c='U' then (1,0) else if c='T' then (0,0) else (0,1)

def tally (w : List Char) := schedule (w.map ticks)

private theorem step {k x y : Ray} {c : Char} (ok : move k x c=some y) (q : ℕ) :
    Finish (k.atQ q) (x.atQ q) ∨
    Chain (InBand (k.atQ q)) (x.atQ q) (y.atQ q) (ticks c) := by
  unfold move at ok
  split_ifs at ok <;> try contradiction
  · rename_i h even
    obtain rfl := Option.some.inj ok
    subst c
    right
    apply Chain.move
    change shortcut (x.a*q+x.b)=shortcutGain x.b*(x.a/2)*q+shortcut x.b
    exact (congrArg (fun a => shortcut (a*q+x.b))
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even)).symm).trans (shortcut_affine _ _ _)
  · rename_i _ h
    obtain rfl := Option.some.inj ok
    subst c
    right
    apply Chain.move
    change x.atQ q=shortcut (2*x.a*q+2*x.b)
    rw [Nat.mul_assoc,shortcut,if_pos (by omega)]
    unfold Ray.atQ;omega
  · rename_i _ _ h digit
    obtain rfl := Option.some.inj ok
    subst c
    right
    apply Chain.move
    have stride : x.a*q=3*((x.a/3)*q) := by
      rw [←Nat.mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero digit.1)]
    change x.a*q+x.b=shortcut (2*(x.a/3)*q+(2*x.b-1)/3)
    rw [shortcut,Nat.mul_assoc];split <;> omega
  · rename_i _ _ _ h near
    obtain rfl := Option.some.inj ok
    subst c
    have slope := Nat.mul_le_mul_right q near.2.2
    rw [Nat.mul_assoc] at slope
    have size : 2≤x.atQ q ∧ x.atQ q<2*k.atQ q := by unfold Ray.atQ;omega
    by_cases early : x.atQ q<k.atQ q
    · exact .inl (.inl ⟨by omega,early⟩)
    by_cases live : Live (x.atQ q)
    · right
      change Chain _ _ (3*x.a*q+(3*x.b+2)) (0,0)
      rw [show 3*x.a*q+(3*x.b+2)=3*x.atQ q+2 by unfold Ray.atQ;ring]
      exact .turn ⟨by omega,size.2,live⟩ live
    exact .inl (.inr ⟨size.1,size.2,live⟩)

theorem compressed {k x : Ray} {w : List Char} (yes : follows k x w=true) (q : ℕ) :
    ∃ v, v <+: w ∧ ∃ y, Finish (k.atQ q) y ∧
      Reduced (InBand (k.atQ q)) (x.atQ q) y (tally v) := by
  induction w generalizing x with
  | nil =>
    rw [follows,decide_eq_true_eq] at yes
    exact ⟨[],List.prefix_refl _,x.atQ q,.inl ⟨by unfold Ray.atQ;omega,
      Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ yes.2.2) yes.2.1⟩,.inl rfl⟩
  | cons c w ih =>
    rw [follows] at yes
    split at yes
    · contradiction
    rename_i y go
    rcases step go q with easy | path
    · exact ⟨[],List.nil_prefix,x.atQ q,easy,.inl rfl⟩
    obtain ⟨v,h,z,last,tail⟩ := ih yes
    exact ⟨c::v,by obtain ⟨t,rfl⟩ := h;exact ⟨t,rfl⟩,z,last,(normal.mp path).compose tail⟩

private theorem ordinary {x y : ℕ} {a : Clocks} (h : Shows shortcut x y a) : Meet x y := by
  have go (i v : ℕ) : Meet v ((shortcut^[i]) v) := by
    induction i generalizing v with
    | zero => exact ⟨0,0,rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply]
      exact Meet.trans ⟨_,0,ordinary_shortcut v⟩ (ih _)
  have hit := go a.1 x
  unfold Shows at h
  rw [h] at hit
  exact hit.trans (go a.2 y).symm

theorem Reduced.meet {sites : ℕ → Prop} {x y : ℕ} {a : Clocks}
    (ok : Reduced sites x y a) : Meet x y := by
  rcases ok with direct | ⟨p,b,c,_,live,first,last,_⟩
  · exact ordinary direct
  obtain ⟨r,_,_,_,_,done⟩ := split_time live
  have middle : Shows shortcut p (3*p+2) (r+2,r+2) := done _ le_rfl
  exact ordinary ((first.joined middle).joined last)

theorem Finish.lower {x k : ℕ} (endpt : Finish k x) (hit : Meet k x) : Lower k := by
  rcases endpt with h | ⟨lo,hi,cold⟩
  · exact ⟨x,h.1,h.2,hit⟩
  exact Phase.lower hit lo hi cold

theorem checked {k : Ray} {w : List Char} (yes : follows k k w=true) (q : ℕ) :
    Lower (k.atQ q) := by
  obtain ⟨_,_,_,finish,path⟩ := compressed yes q
  exact finish.lower path.meet

end CollatzMarks.Phase
