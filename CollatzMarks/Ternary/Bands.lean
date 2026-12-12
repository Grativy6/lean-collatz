import CollatzMarks.Ternary.Parents

/-! Seven disjoint families. The count is a lower bound on real
deletions in the earlier joint test, not a density estimate. -/
namespace CollatzMarks.TernaryPrice.Count
open Finset

inductive Band where
  | first | second | third | lowA | lowB | highA | highB
deriving DecidableEq
open Band

def bands : Finset Band := {first,second,third,lowA,lowB,highA,highB}

def depth : Band → ℕ
  | first => 62
  | second => 61
  | _ => 59

def modulus : Band → ℕ
  | first | second | third => 81
  | lowA | lowB => 243
  | highA | highB => 729

def residue : Band → ℕ
  | first | second | third | lowA => 10
  | lowB => 91
  | highA => 433
  | highB => 604

private abbrev D := (2:ℕ)^59

def base : Band → ℕ
  | second => V+648*D
  | third => V+972*D
  | lowA | lowB => V+1053*D
  | _ => V

def InBand (b : Band) (x : ℕ) :=
  base b<x ∧ x≤base b+2^(depth b)*modulus b ∧ x%modulus b=residue b

/-- The first three rows use separate intervals. In the last two pairs,
the distinct residue classes separate the rows. -/
private def classify (n : ℕ) : Band :=
  if n%729=433 then highA
  else if n%729=604 then highB
  else if n≤V+648*D then first
  else if n≤V+972*D then second
  else if n≤V+1053*D then third
  else if n%243=10 then lowA else lowB

theorem region {b : Band} {x : ℕ} (h : InBand b x) :
    V<x ∧ x≤CollatzMarks.Cycle.sweep ∧ x%9=1 ∧ cleared x ∧ classify x=b := by
  have support : V<x ∧ x≤CollatzMarks.Cycle.sweep ∧ x%9=1 ∧ tag x := by
    cases b <;> norm_num [InBand,modulus,residue,base,depth,D,V,tag,CollatzMarks.Cycle.sweep] at h ⊢ <;>
      omega
  refine ⟨support.1,support.2.1,support.2.2.1,.inl support.2.2.2,?_⟩
  clear support
  cases b <;> norm_num [InBand,modulus,residue,base,depth,D,V,classify] at h ⊢ <;>
    split_ifs <;> first | rfl | omega

private theorem align {m : ℕ} (pos : 0<m) (L z : ℕ) :
    L+(z+(m*L-L)) ≡ z [MOD m] := by
  rw [Nat.add_left_comm,Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ pos)]
  exact Nat.add_mul_mod_self_left _ _ _

/-- A binary address and one position in the selected odd column
determine exactly one member of a half-open interval. -/
theorem place {b : Band} {a : ℕ} (h : a ∈ usable (depth b)) :
    ∃ n, InBand b n ∧ n%2^(depth b)=a := by
  let L := base b+1
  let M := modulus b
  let N := 2^(depth b)
  let z := residue b
  have hm : 0<M := by cases b <;> decide
  have hn : 0<N := Nat.two_pow_pos _
  have co : Nat.Coprime N M := by cases b <;> decide
  have small : z<M := by cases b <;> decide
  have code : a<N := mem_range.mp (mem_filter.mp (mem_filter.mp h).1).1
  let x := a+(N*L-L)
  let y := z+(M*L-L)
  let seed := Nat.chineseRemainder co x y
  have lower : base b < L+seed.val := by unfold L;omega
  have height := Nat.chineseRemainder_lt_mul co x y hn.ne' hm.ne'
  have upper : L+seed.val ≤ base b+N*M := by
    change seed.val<N*M at height
    unfold L
    omega
  have ra : L+seed.val ≡ a [MOD N] :=
    (seed.property.1.add_left L).trans (align hn L a)
  have rz : L+seed.val ≡ z [MOD M] :=
    (seed.property.2.add_left L).trans (align hm L z)
  exact ⟨_,⟨lower,upper,(show (L+seed.val)%M=z%M from rz).trans (Nat.mod_eq_of_lt small)⟩,
    (show (L+seed.val)%N=a%N from ra).trans (Nat.mod_eq_of_lt code)⟩

def codes := bands.sigma fun b ↦ usable (depth b)

theorem code_count : codes.card=2024787800822832 := by
  have cost (b : Band) : (usable (depth b)).card =
      if b=first then 1342320811509719 else if b=second then 455787272551043 else 45335943352414 := by
    cases b <;> simp only [depth,count62,count61,count59] <;> decide
  rw [codes,card_sigma]
  simp only [cost]
  unfold bands
  decide +kernel

/-- Projecting an exhibited integer back to its band and low bits is
a left inverse, so all these deletions are distinct. -/
theorem actual : 2024787800822832 ≤ (old.filter cleared).card := by
  classical
  have source (p : Σ _ : Band, ℕ) (hp : p ∈ codes) :
      ∃ n, n ∈ old.filter cleared ∧ classify n=p.1 ∧ n%2^(depth p.1)=p.2 := by
    have ok := (mem_sigma.mp hp).2
    obtain ⟨n,inside,bin⟩ := place (b:=p.1) ok
    obtain ⟨lo,hi,col,drop,tag⟩ := region inside
    have dep (i : Band) : 18≤depth i ∧ depth i≤66 := by cases i <;> decide
    have prior := admitted ok (dep p.1).1 (dep p.1).2 bin lo hi col
    exact ⟨n,mem_filter.mpr ⟨prior,drop⟩,tag,bin⟩
  let f (p : Σ _ : Band, ℕ) := if h : p ∈ codes then (source p h).choose else 0
  have properties {p : Σ _ : Band, ℕ} (hp : p ∈ codes) :
      f p ∈ old.filter cleared ∧ classify (f p)=p.1 ∧ f p%2^(depth p.1)=p.2 := by
    rw [show f p=(source p hp).choose from dif_pos hp]
    exact (source p hp).choose_spec
  rw [← code_count]
  apply card_le_card_of_injOn f
  · intro p hp
    exact (properties hp).1
  intro p hp q hq same
  obtain ⟨_,bp,ap⟩ := properties hp
  obtain ⟨_,bq,aq⟩ := properties hq
  rw [same,bq] at bp
  rw [same,←bp,aq] at ap
  exact Sigma.ext bp.symm (heq_of_eq ap.symm)

private theorem combine {s : Finset ℕ} {k : ℕ} (h : k ≤ (s.filter cleared).card) :
    (s.filter (fun x ↦ ¬cleared x)).card+k ≤ s.card := by
  have sum := card_filter_add_card_filter_not (s:=s) cleared
  exact (Nat.add_le_add_left h _).trans_eq ((Nat.add_comm _ _).trans sum)

theorem saved : (old.filter (fun x ↦ ¬cleared x)).card+2024787800822832 ≤ old.card :=
  combine actual

theorem ceiling : (old.filter (fun x ↦ ¬cleared x)).card ≤ 182279202480607855 :=
  Nat.le_of_add_le_add_right (saved.trans
    (JointCut.ceiling.trans (by decide :
      184303990281430687 ≤ 182279202480607855+2024787800822832)))

end CollatzMarks.TernaryPrice.Count
