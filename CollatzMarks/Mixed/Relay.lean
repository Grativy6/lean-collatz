import CollatzMarks.Mixed.Lift

/-! An executable language for chains of ordinary meetings and switches.
At each step either we have already found a smaller partner, or we
continue in the component of the current value. -/
namespace CollatzMarks.Mixed

def Lower (n : ℕ) := ∃ p>0, p<n ∧ Meet n p

/-- The line contains all high parts q at the same address. -/
structure Ray where
  a : ℕ
  b : ℕ
deriving Repr, DecidableEq

def Ray.atQ (x : Ray) (q : ℕ) := x.a*q+x.b

/-- U takes a shortcut, E and O undo one even or odd shortcut, and
T uses the fork, continuing at 3x+2 if the half did not finish. -/
def move (k x : Ray) (c : Char) : Option Ray :=
  if c='U' then
    if x.a%2=0 then some ⟨shortcutGain x.b*(x.a/2),shortcut x.b⟩ else none
  else if c='E' then some ⟨2*x.a,2*x.b⟩
  else if c='O' then
    if x.a%3=0 ∧ x.b%3=2 then some ⟨2*(x.a/3),(2*x.b-1)/3⟩ else none
  else if c='T' then
    if 2≤x.b ∧ x.b<2*k.b ∧ x.a≤2*k.a then some ⟨3*x.a,3*x.b+2⟩ else none
  else none

variable {k x y : Ray} {c : Char} {w : List Char}

theorem move_sound (ok : move k x c=some y) (q : ℕ) (link : Meet (k.atQ q) (x.atQ q)) :
    Lower (k.atQ q) ∨ Meet (k.atQ q) (y.atQ q) := by
  unfold move at ok
  split_ifs at ok <;> try contradiction
  · rename_i even
    obtain rfl := Option.some.inj ok
    right
    apply link.trans
    refine ⟨_,0,(ordinary_shortcut _).trans ?_⟩
    simp only [Ray.atQ,Function.iterate_zero_apply]
    exact (congrArg (fun a => shortcut (a*q+x.b))
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even)).symm).trans (shortcut_affine _ _ _)
  · obtain rfl := Option.some.inj ok
    right
    apply link.trans
    have eq : 2*x.a*q+2*x.b=2*x.atQ q := by unfold Ray.atQ;ring
    refine ⟨0,1,?_⟩
    change x.atQ q=collatzStep (2*x.a*q+2*x.b)
    rw [eq]
    simp [collatzStep]
  · rename_i digit
    obtain rfl := Option.some.inj ok
    let z := 2*(x.a/3)*q+(2*x.b-1)/3
    have stride : x.a*q=3*((x.a/3)*q) := by
      rw [←Nat.mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero digit.1)]
    have eq : shortcut z=x.atQ q := by
      unfold z Ray.atQ
      rw [shortcut,Nat.mul_assoc]
      split <;> omega
    exact .inr (link.trans ⟨0,_,((ordinary_shortcut z).trans eq).symm⟩)
  · rename_i near
    obtain rfl := Option.some.inj ok
    rcases fork (x.atQ q) with done|step
    · have h := Nat.mul_le_mul_right q near.2.2
      rw [Nat.mul_assoc] at h
      left
      refine ⟨x.atQ q/2,?_,?_,link.trans done⟩ <;> unfold Ray.atQ <;> omega
    have eq : 3*x.atQ q+2=3*x.a*q+(3*x.b+2) := by unfold Ray.atQ;ring
    rw [eq] at step
    exact .inr (link.trans step)

def follows (k : Ray) : Ray → List Char → Bool
  | x, [] => decide (0<x.b ∧ x.b<k.b ∧ x.a≤k.a)
  | x, c::cs => match move k x c with
    | none => false
    | some y => follows k y cs

theorem follows_sound (yes : follows k x w=true) (q : ℕ) (link : Meet (k.atQ q) (x.atQ q)) :
    Lower (k.atQ q) := by
  induction w generalizing x with
  | nil =>
    rw [follows,decide_eq_true_eq] at yes
    exact ⟨x.atQ q,by unfold Ray.atQ;omega,
      Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ yes.2.2) yes.2.1,link⟩
  | cons c cs ih =>
    rw [follows] at yes
    split at yes
    · contradiction
    rename_i y go
    exact (move_sound go q link).elim id (ih yes)

structure Relay where
  e : ℕ
  t : ℕ
  word : List Char

def Relay.accepts (l : Relay) (v : ℕ) := v%3^l.e == l.t

def Relay.valid (b d inv r : ℕ) (l : Relay) : Bool :=
  let n := root l.e l.t b inv r
  let seed : Ray := ⟨2^b*3^l.e,n⟩
  decide (l.e≤d ∧ n<seed.a ∧ n%3^l.e=l.t) && follows seed seed l.word

theorem Relay.visit {b d inv k : ℕ} {l : Relay}
    (ok : l.valid b d inv (k%2^b)=true) (tag : l.accepts (k%3^d)=true) : Lower k := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨depth,low,trit⟩,yes⟩ := ok
  obtain ⟨q,same⟩ := address (k:=k) (e:=l.e) (t:=l.t) (b:=b) (inv:=inv) depth low trit tag
  have reached := follows_sound yes q ⟨0,0,rfl⟩
  change Lower (2^b*3^l.e*q+root l.e l.t b inv (k%2^b)) at reached
  rwa [same] at reached

inductive Hint where
  | affine (proposal : Rule)
  | path (proposal : Relay)

def Hint.accepts (a : Hint) (v : ℕ) := match a with
  | .affine r => r.accepts v
  | .path l => l.accepts v

def Hint.valid (b d inv r : ℕ) (a : Hint) := match a with
  | .affine x => x.valid b d inv r
  | .path x => x.valid b d inv r

theorem Hint.misses {b d inv k : ℕ} {a : Hint} (bad : IntervalMap.Minimum k)
    (ok : a.valid b d inv (k%2^b)=true) : a.accepts (k%3^d)=false := by
  cases a with
  | affine r => exact Rule.misses bad (w:=r) (b:=b) (inv:=inv) ok
  | path l =>
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨p,pos,small,hit⟩ :=
      Relay.visit (b:=b) (d:=d) (inv:=inv) (l:=l) (k:=k) ok yes
    exact small.not_ge (bad.floor pos hit)

end CollatzMarks.Mixed
