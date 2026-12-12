import CollatzMarks.Returns.Incoming
import CollatzMarks.WideGuard

/-! The coordinator's additional entry guard changes the domain.
It excludes the exhibited family. More generally it supplies a known
residue for *every* nonempty guarded path, saving twelve binary places
in the direct reconstruction from the two totals. -/
namespace CollatzMarks.SixReturns

theorem guard_rejects {q z : ℕ} (path : Wide.Path q 6 50 21 (target z)) :
    ¬Wide.guard q := by
  intro yes
  obtain ⟨lo,hi,_⟩ := input_bits z
  have at35 : q%128=35 := by
    rcases (exact_two _ _).mp path with rfl|rfl <;> omega
  have entered : Wide.entered q := by unfold Wide.entered;omega
  have dig := yes.2 entered
  rcases (exact_two _ _).mp path with rfl|rfl
  · norm_num [first] at dig
    omega
  · norm_num [second] at dig
    omega

theorem residue {q k b h w : ℕ} (yes : Wide.guard q) (path : Wide.Path q (k+1) b h w) :
    q%6561=4920 := by
  cases path with
  | step e _ =>
    obtain ⟨i,a,_,eq,_⟩ := e
    exact yes.2 ((Wide.families q).mpr ⟨i,a,eq.symm⟩)

private theorem coprime (b : ℕ) : Nat.Coprime (2^(b-12)) 6561 :=
  (by decide : Nat.Coprime 2 6561).pow_left _

def readGuarded (w b h low : ℕ) : ℕ :=
  let high := 2^b*(w/3^h)
  let trits := (4920+6561-high%6561)%6561
  (Nat.chineseRemainder (coprime b) low trits).val + high

/-- The high quotient comes from the destination. The guard supplies
a second modulus for the unknown low block. This is an upper bound. -/
theorem twelve {q k b h w : ℕ} (yes : Wide.guard q) (path : Wide.Path q (k+1) b h w) :
    readGuarded w b h (q%2^(b-12))=q := by
  let high := 2^b*(w/3^h)
  let trits := (4920+6561-high%6561)%6561
  have sum : q%2^b + high = q := by
    unfold high
    rw [←((digits _ _ _ _ _).mp path).1]
    exact Nat.mod_add_div _ _
  have low : q%2^b ≡ q%2^(b-12) [MOD 2^(b-12)] := by
    rw [Nat.ModEq,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.sub_le b 12)),Nat.mod_mod]
  have mod : q%2^b ≡ trits [MOD 6561] := by
    have tern := residue yes path
    unfold trits Nat.ModEq
    omega
  have bound : 2^b ≤ 2^(b-12)*6561 := calc
    _ ≤ 2^((b-12)+12) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^(b-12)*4096 := by rw [pow_add,show (2:ℕ)^12=4096 by decide]
    _ ≤ _ := Nat.mul_le_mul_left _ (by decide)
  let found := Nat.chineseRemainder (coprime b) (q%2^(b-12)) trits
  have eq : found.val ≡ q%2^b [MOD 2^(b-12)*6561] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (coprime b)).mp
      ⟨found.property.1.trans low.symm,found.property.2.trans mod.symm⟩
  have got : found.val = q%2^b := eq.eq_of_lt_of_lt
    (Nat.chineseRemainder_lt_mul _ _ _ (Nat.two_pow_pos _).ne' (by decide))
    ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le bound)
  change found.val + high = q
  rwa [got]

theorem same_guarded {q p k j b h w : ℕ}
    (x : Wide.guard q) (y : Wide.guard p)
    (f : Wide.Path q (k+1) b h w) (s : Wide.Path p (j+1) b h w)
    (lo : q%2^(b-12)=p%2^(b-12)) : q=p := by
  have eq := twelve x f
  rw [lo,twelve y s] at eq
  exact eq.symm

private theorem kept {q : ℕ} (r : q%128=35) (yes : Wide.guard q)
    (x : Exit.Pass 26 q) (y : TernaryPrice.extra (Exit.start q)=false) :
    Wide.retained 26 q := by
  refine ⟨⟨⟨x,y⟩,?_,?_,?_⟩,yes⟩
  · unfold Rewind.unresolved
    omega
  · exact ⟨fun h => False.elim (by omega),fun h => False.elim (by omega)⟩
  · rintro ⟨k,u,_,eq⟩
    have even : 2 ∣ 55*q+36 := eq.symm ▸
      (show 2 ∣ 2^(6*k+5)*u from dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    omega

/-- Two positive controls. These share the shape, not the destination.
Their distinct counter pairs exercise zero and one supplied binary places. -/
theorem tests :
    Wide.retained 26 7635363 ∧ ¬Exit.Pass 27 7635363 ∧
    Wide.Path 7635363 1 10 5 1811907 ∧ readGuarded 1811907 10 5 0=7635363 ∧
    Wide.retained 26 12674211 ∧ ¬Exit.Pass 27 12674211 ∧
    Wide.Path 12674211 1 13 8 10150818 ∧ readGuarded 10150818 13 8 1=12674211 := by
  have p : Wide.Path 7635363 1 10 5 1811907 :=
    .step (Wide.edge (i:=4) (a:=59651) (s:=1) (w:=1811907)
      (by unfold Wide.Shape.Lands;decide +kernel)) (.stop _)
  have q : Wide.Path 12674211 1 13 8 10150818 :=
    .step (Wide.edge (i:=4) (a:=99017) (s:=4) (w:=10150818)
      (by unfold Wide.Shape.Lands;decide +kernel)) (.stop _)
  have f : Wide.retained 26 7635363 := kept (by decide) (by decide) (by decide +kernel)
    (by decide +kernel)
  have g : Wide.retained 26 12674211 := kept (by decide) (by decide) (by decide +kernel)
    (by decide +kernel)
  exact ⟨f,by decide +kernel,p,twelve f.2 p,g,by decide +kernel,q,twelve g.2 q⟩


end CollatzMarks.SixReturns
