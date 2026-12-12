import CollatzMarks.Mirror.Connect

/-! An unmarked prefix requires a multiple of a power of three.
For a checkpoint the quotient also has a prescribed residue modulo nine. -/
namespace CollatzMarks.Mirror

/-- 5 is the inverse of 2 modulo 9. -/
def phaseCode (b : Bool) (c : ℕ) : ℕ := if b then 5^(c+1)%9 else 0

/-- Compare the supplied quotient to a single candidate mirror seed. -/
def Aligns (b : Bool) (s h u a : ℕ) : Prop :=
  let c := s-b.toNat
  2^(h+2)*u+1 ≡ a+3^c*phaseCode b c [MOD 3^(s+b.toNat)]

def Matches (b : Bool) (r d s h u : ℕ) : Prop :=
  ∃ a, Seed (r+d) h a ∧ Aligns b s h u a

variable {b : Bool} {r d s h u a x v p : ℕ}

private theorem inverse (c : ℕ) :
    2^c*phaseCode true c ≡ 5 [MOD 9] := by
  have rem : phaseCode true c ≡ 5^(c+1) [MOD 9] := Nat.mod_mod _ _
  have step := (show 2*5 ≡ 1 [MOD 9] by decide).pow c
  refine (rem.mul_left _).trans ?_
  rw [pow_succ,←Nat.mul_assoc,←mul_pow]
  simpa using step.mul_right 5

private theorem digits (b : Bool) (hs : 0<s) :
    3^(s+b.toNat)=3^(s-b.toNat)*(if b then 9 else 1) := by
  cases b
  · simp
  change 3^(s+1)=3^(s-1)*9
  exact (congrArg ((3:ℕ)^·) (by omega : s+1=s-1+2)).trans (pow_add 3 _ _)

private theorem Origin.phase (origin : Origin b s v p) :
    v ≡ phaseCode b (s-b.toNat) [MOD (if b then 9 else 1)] := by
  cases b with
  | false => simp [Nat.ModEq,Nat.mod_one]
  | true =>
    change p%12=5 ∧ 3*p+5=4*2^(s-1)*v at origin
    rw [Nat.mul_assoc] at origin
    have eq : 2^(s-1)*v ≡ 5 [MOD 9] := by change 2^(s-1)*v%9=5%9;omega
    exact (eq.trans (inverse _).symm).cancel_left_of_coprime
      ((by decide : Nat.Coprime 9 2).pow_right _).gcd_eq_one

theorem Origin.aligns (orig : Origin b s v p) (hs : 0<s) (balance : x+a=2^h*(4*u))
    (term : x+1=3^(s-b.toNat)*v) : Aligns b s h u a := by
  have eq : 2^(h+2)*u+1=a+3^(s-b.toNat)*v := by
    rw [←term,show 2^(h+2)*u=2^h*(4*u) by rw [pow_add];ring,←balance]
    omega
  unfold Aligns
  dsimp only
  rw [eq,digits b hs]
  exact (orig.phase.mul_left' _).add_left _

theorem Passage.matches (pass : Passage b r d s h u p) (hs : 0<s) :
    Matches b r d s h u := by
  obtain ⟨a,x,v,root,balance,term,orig⟩ := pass
  exact ⟨a,root,orig.aligns hs balance term⟩

private theorem to_origin (hs : 0<s) (term : x+1=3^(s-b.toNat)*v)
    (phase : v ≡ phaseCode b (s-b.toNat) [MOD (if b then 9 else 1)]) :
    ∃ p, Origin b s v p := by
  cases b with
  | false =>
    change x+1=3^s*v at term
    have pos : 0<v := by by_contra! no;rw [show v=0 by omega,mul_zero] at term;omega
    exact ⟨2^s*v-1,Nat.sub_add_cancel (show 0<2^s*v by positivity)⟩
  | true =>
    obtain _|k := s
    · omega
    change x+1=3^k*v at term
    change v ≡ phaseCode true k [MOD 9] at phase
    have code : (2^k*v)%9=5 := (phase.mul_left _).trans (inverse k)
    obtain ⟨p,mark,_,_,_,eq⟩ := LongReturn.attach term code
    refine ⟨p,mark,?_⟩
    change 3*p+5=4*2^k*v
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^k)
    rw [eq,term];ring

theorem Price.matches_iff (P : Price b r d s h) (pos : 0<u) :
    Matches b r d s h u ↔ ∃ p, Passage b r d s h u p := by
  refine ⟨?_,fun ⟨_,pass⟩ => pass.matches P.paid⟩
  rintro ⟨a,root,align⟩
  let D := 2^h*4
  have le : a≤D*u := by
    have large := (Nat.le_mul_of_pos_left a (by positivity : 0<2^r*3^d)).trans (P.small root)
    exact large.trans (Nat.le_mul_of_pos_right _ pos)
  obtain ⟨x,add⟩ := Nat.exists_eq_add_of_le le
  have balance : x+a=2^h*(4*u) := by rw [←Nat.mul_assoc,Nat.add_comm];exact add.symm
  have eq : 2^(h+2)*u+1=a+(x+1) := by
    rw [show 2^(h+2)*u=D*u by unfold D;rw [pow_add];ring,add,Nat.add_assoc]
  unfold Aligns at align
  dsimp only at align
  rw [eq,digits b P.paid] at align
  have congr := Nat.ModEq.add_left_cancel' a align
  let c := s-b.toNat
  have factor : 3^c ∣ x+1 := by
    have low : x+1 ≡ 3^c*phaseCode b c [MOD 3^c] := congr.of_dvd (dvd_mul_right ..)
    exact Nat.modEq_zero_iff_dvd.mp (low.trans (dvd_mul_right ..).modEq_zero_nat)
  obtain ⟨v,term⟩ := factor
  rw [term] at congr
  obtain ⟨p,orig⟩ := to_origin (b:=b) P.paid term
    (Nat.ModEq.mul_left_cancel' (by positivity : 3^c≠0) congr)
  exact ⟨p,a,x,v,root,balance,term,orig⟩

theorem Price.lookup (P : Price b r d s h) {w : ℕ} (start : w+1=2^r*3^d*u)
    (clear : Clear b r d s h u) :
    AtMost b r w (r+d+s) ↔ Matches b r d s h u := by
  have pos : 0<u := by by_contra! zero;rw [show u=0 by omega,mul_zero] at start;omega
  rw [P.atMost_iff start clear,P.matches_iff pos]

end CollatzMarks.Mirror
