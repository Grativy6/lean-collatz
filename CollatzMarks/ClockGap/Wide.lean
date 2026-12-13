import CollatzMarks.ClockGap.LastBit

/-! Release the unused bits in six clock proofs. The input j in
the even half gives the original address index 2j. -/
namespace CollatzMarks.ClockGap
open Side
variable {t r s v : ℕ}

structure Lane where
  rises : ℕ
  shift : ℕ
  residue : ℕ

def Lane.bits (l : Lane) := l.rises+l.shift+1

def Lane.valid (l : Lane) :=
  3≤l.rises ∧ 0<l.shift ∧ l.residue<2^l.bits ∧
  reads l.rises l.shift=true ∧
  3^l.rises*(turn l.residue+1) ≡ 2^l.rises [MOD 2^l.bits]

instance (l : Lane) : Decidable l.valid := by unfold Lane.valid;infer_instance

def lanes : List Lane := [
  ⟨11,5,103445⟩, ⟨15,7,1920021⟩, ⟨17,7,22727701⟩,
  ⟨26,11,101138877461⟩, ⟨27,11,47921548309⟩,
  ⟨158,79,340861967629252172858031802508078165085237597743218732974761629502196757⟩]

set_option maxRecDepth 4096 in
theorem checked_lanes : ∀ l∈lanes, l.valid := by decide +kernel

theorem Lane.first {l : Lane} (ok : l.valid) (res : t%2^l.bits=l.residue) :
    fresh (home t) (visitor t) (whenAt l.rises l.shift) := by
  obtain ⟨hi,pos,small,go,test⟩ := ok
  have sig : t ≡ l.residue [MOD 2^(l.rises+(l.shift+1))] := by
    rw [←Nat.add_assoc]
    exact res.trans (Nat.mod_eq_of_lt small).symm
  have base : segmentAt l.rises (l.shift+1) l.residue := by
    rw [binary,←Nat.add_assoc];exact test
  have actual := (cylinder base).mpr sig
  have pre : segmentAt l.rises l.shift t :=
    ⟨actual.1,(pow_dvd_pow 2 (Nat.le_succ l.shift)).trans actual.2⟩
  exact (last_bit hi pos pre).mpr ⟨go,actual⟩

def caught (j : ℕ) :=
  j%2=1 ∨ ∃ l∈lanes, (j/2)%2^l.bits=l.residue

instance (j : ℕ) : Decidable (caught j) := by unfold caught;infer_instance

theorem wins {j : ℕ} (h : caught j) : LocalFloor.Return (Thin.start 852989 j) := by
  by_cases odd : j%2=1
  · obtain ⟨lt,rem,a,b⟩ := odd_index (j/2)
    have eq : 2*(j/2)+1=j := by omega
    rw [eq] at lt a
    exact ⟨_,lt,rem,21,36,a.trans b.symm⟩
  obtain ⟨l,mem,res⟩ := (show j%2=1 ∨ _ from h).resolve_left odd
  have same : Thin.start 852989 j=home (j/2) := by rw [even_index,show 2*(j/2)=j by omega]
  have hit := Lane.first (checked_lanes l mem) res
  rw [same]
  exact ⟨_,(smaller _).1,(smaller _).2,_,_,hit.1.1.symm⟩

end CollatzMarks.ClockGap
