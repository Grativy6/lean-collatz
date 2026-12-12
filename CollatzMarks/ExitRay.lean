import CollatzMarks.Uniform

/-! Honest finite survivors in exit coordinates. The whole construction
is inside one fixed q class modulo 1296. -/
namespace CollatzMarks.Exit
open Origin
open private reachable from CollatzMarks.Thin
open private all_odd from CollatzMarks.Guards.Mass

private theorem phase_two (t : ℕ) : 2^(144*t+1+2)%27=8 := by
  have eq := (show 2^144 ≡ 1 [MOD 27] by decide +kernel).pow t
  simp only [←pow_mul,one_pow] at eq
  have h := eq.mul_right (2^3)
  rw [show 144*t+1+2=144*t+3 by omega,pow_add]
  exact h

private theorem phase_three (t : ℕ) : 3^(144*t+1)%64=3 := by
  have eq := (show 3^144 ≡ 1 [MOD 64] by decide +kernel).pow t
  simp only [←pow_mul,one_pow] at eq
  have h := eq.mul_right 3
  rw [pow_succ]
  exact h

def run (d : ℕ) := 144*(d/144+1)+1

def ray (d k : ℕ) := (3^(run d)*(385+1728*k))/4

theorem linear (d k : ℕ) : ray d k=ray d 0+2^4*3^(run d+3)*k := by
  unfold ray
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_zero, Nat.add_zero,pow_add 3]
  rw [show 3^(run d)*(1728*k)=4*(2^4*(3^(run d)*3^3)*k) by ring]
  omega

/-- A full progression passes every observation through the chosen depth. -/
theorem retained (d k : ℕ) :
    ray d k%1296=384 ∧ (∀ i≤d, Pass i (ray d k)) := by
  let r := run d
  let b := 2^(r+2)*385-1
  let n := b+2^(r+8)*3^3*k
  let u := 385+1728*k
  let q := (3^r*u)/4
  have un : u%64=1 ∧ u%27=7 := by unfold u;omega
  have ne : n+1=2^(r+2)*u := by
    have z : b+1=2^(r+2)*385 := Nat.sub_add_cancel (by have := Nat.two_pow_pos (r+2);omega)
    unfold n u
    rw [Nat.add_right_comm,z,show r+8=r+2+6 by omega,pow_add 2 (r+2) 6]
    ring
  have ph : n%27=1 := by
    have m : 2^(r+2)*u ≡ 8*7 [MOD 27] :=
      Nat.ModEq.mul (show 2^(r+2) ≡ 8 [MOD 27] from phase_two (d/144+1)) un.2
    rw [←ne] at m
    change (n+1)%27=2 at m
    omega
  have n4 : n%4=3 := by
    rw [pow_add 2 r, Nat.mul_comm (2^r), Nat.mul_assoc] at ne
    omega
  have pos : 4478976<n := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 14≤r+2 by unfold r run;omega)
    norm_num at h
    unfold n b
    omega
  have mq : (3^r*u)%64=3 := by
    have mm : 3^r ≡ 3 [MOD 64] := phase_three (d/144+1)
    exact Nat.ModEq.mul mm (show u ≡ 1 [MOD 64] from un.1)
  have e : 4*q+3=3^r*u := by unfold q;omega
  have q16 : q%16=0 := by omega
  have q81 : q%81=60 := by
    obtain ⟨j,eq⟩ : ∃ j, r=j+4 := ⟨r-4,by unfold r run;omega⟩
    rw [eq,pow_add,Nat.mul_comm (3^j),Nat.mul_assoc] at e
    omega
  have src : Source q n r := ⟨by unfold phase;omega,u,e,ne⟩
  have dec := unique src
  obtain ⟨_,rise,_,_,_⟩ := Origin.replay dec
  have q9 : q%9=6 := by omega
  have residue : q%1296=384 := by omega
  refine ⟨residue,?_⟩
  change ∀ i≤d, Pass i q
  intro i small
  have read := all_odd (show RunPair.Rising n i from
    fun j hj => rise j (by unfold r run;omega))
  unfold Pass
  rw [show start q=n by simp [start,dec],show excess q=r by simp [excess,dec]]
  refine ⟨?_,pos,?_,by rw [ph];exact (by decide : 1 ∈ Guards.ternary),read⟩
  · unfold PairGate.active PairGate.keep
    split <;> omega
  · unfold Trade.hold
    exact ⟨fun h => False.elim (by omega),fun h => False.elim (by omega)⟩


inductive Side where
  | left | right
deriving DecidableEq

def value : Side → ℕ → ℕ
  | .left, q => 18*q+13
  | .right, q => 3*q+2

def Matches (d a b q : ℕ) :=
  q%1296=384 ∧ q ≡ ray d 0 [MOD 2^a*3^b] ∧ ∀ i≤d, Pass i q

/-- A chosen side can share a tail with any positive start. The
construction picks q after the side and target have been specified. -/
theorem attach (d a b B : ℕ) (s : Side) {x : ℕ} (pos : 0<x) :
    ∃ q≥B, Matches d a b q ∧ Meet (value s q) x := by
  let u := match s with | .left => 5 | .right => 4
  let scale := 2^a * 3^b
  obtain ⟨k,hk,_,meet⟩ := Progression.meets_every_address pos (u+a) (run d+u+b)
    (value s (ray d 0)) B
  have eq : value s (ray d (scale*k)) =
      value s (ray d 0)+2^(u+a)*3^(run d+u+b)*k := by
    rw [linear]
    cases s <;> simp only [value,u,scale,pow_add] <;> ring
  rw [←eq] at meet
  obtain ⟨rem,live⟩ := retained d (scale*k)
  refine ⟨_,?_,⟨rem,?_,live⟩,meet⟩
  · have hk' := Nat.le_mul_of_pos_left k (show 0<scale by unfold scale;positivity)
    have h := Nat.le_mul_of_pos_left (scale*k) (show 0<2^4*3^(run d+3) by positivity)
    rw [linear]
    omega
  · rw [linear,Nat.mul_left_comm (2^4*3^(run d+3))]
    exact Nat.add_mul_mod_self_left _ _ _

theorem unbounded (d B : ℕ) :
    ∃ q≥B, q%1296=384 ∧ ReachesOne (18*q+13) ∧ (∀ i≤d, Pass i q) ∧
      (∃ D, ∀ j≥D, ¬Pass j q) := by
  obtain ⟨q,big,⟨rem,_,pass⟩,meet⟩ := attach d 0 0 B .left (show 0<1 by decide)
  have good : ReachesOne (18*q+13) := meet.reachesOne_iff.mpr ⟨0,rfl⟩
  exact ⟨q,big,rem,good,pass,leaves good⟩

/-- Two identical finite readings could give opposite convergence
answers exactly if the unrestricted conjecture fails. -/
theorem collision (d a b B : ℕ) (s : Side) : ¬CollatzTarget ↔
    ∃ p≥B, ∃ q≥B, Matches d a b p ∧ Matches d a b q ∧
      ReachesOne (value s p) ∧ ¬ReachesOne (value s q) := by
  constructor
  · intro bad
    obtain ⟨x,miss⟩ : ∃ x, LeastUnitFailure x := by
      by_contra! all
      exact bad (LeastUnitFailure.iff_none.mpr all)
    obtain ⟨p,bp,sp,mp⟩ := attach d a b B s (show 0<1 by decide)
    obtain ⟨q,bq,sq,mq⟩ := attach d a b B s miss.positive
    exact ⟨p,bp,q,bq,sp,sq,mp.reachesOne_iff.mpr ⟨0,rfl⟩,fun good =>
      miss.bad (mq.reachesOne_iff.mp good)⟩
  · rintro ⟨_,_,q,_,_,_,_,miss⟩ all
    exact miss (all _ (by cases s <;> simp [value]))

/-- The receiver may use only the low digits and the fact of passing
the tests through d. The existence of an exact answer function on
this domain is already equivalent to Collatz. -/
theorem decoder (d a b B : ℕ) (s : Side) : CollatzTarget ↔
    ∃ f : ℕ → Prop, ∀ q≥B, (∀ i≤d, Pass i q) →
      (f (q%(2^a*3^b)) ↔ ReachesOne (value s q)) := by
  constructor
  · intro all
    exact ⟨fun _ => True,fun q _ _ => iff_of_true trivial (all _ (by cases s <;> simp [value]))⟩
  · rintro ⟨f,correct⟩
    by_contra bad
    obtain ⟨p,bp,q,bq,⟨_,ep,ap⟩,⟨_,eq,aq⟩,yes,no⟩ := (collision d a b B s).mp bad
    have same : p%(2^a*3^b)=q%(2^a*3^b) := ep.trans eq.symm
    have prior := (correct _ bp ap).mpr yes
    rw [same] at prior
    exact no ((correct _ bq aq).mp prior)

end CollatzMarks.Exit
