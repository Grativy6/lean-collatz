import CollatzMarks.Mirror.Roots

/-! Test one supplied original at the seventeenth rising odd update.
The ordinary meeting time is 33, with both clocks starting at zero. -/
namespace CollatzMarks.Mirror

theorem Aligns.code {b : Bool} {s h a c : ℕ} (sample : Aligns b s h c a)
    (lt : c<3^(s+b.toNat)) (u : ℕ) :
    Aligns b s h u a ↔ u%3^(s+b.toNat)=c := by
  have eq : u%3^(s+b.toNat)=c ↔ u ≡ c [MOD 3^(s+b.toNat)] := by
    rw [Nat.ModEq,Nat.mod_eq_of_lt lt]
  rw [eq]
  exact ⟨fun hit => hit.agree sample,fun h => sample.move h⟩

namespace Seventeen

def original (u : ℕ) := 2^17*u-1

theorem plain : Price false 17 0 31 33 :=
  ⟨by decide,(first_trit (by decide)).mono (by decide),by decide,
    ⟨273,(seed17 _).mpr rfl⟩,fun _ _ => min_time17,by decide +kernel,by decide +kernel⟩

theorem marked : Price true 17 0 33 33 :=
  ⟨by decide,plain.cover,by decide,plain.witness,plain.shortest,by decide +kernel,by decide +kernel⟩

theorem retained : Price false 17 1 34 36 :=
  ⟨by decide,first_trit (by decide),by decide,⟨727,(seed18 _).mpr (.inl rfl)⟩,
    fun _ _ => min_time,by decide +kernel,by decide +kernel⟩

theorem retainedMark : Price true 17 1 35 36 :=
  ⟨by decide,retained.cover,by decide,retained.witness,retained.shortest,
    by decide +kernel,by decide +kernel⟩

theorem original_eq {u : ℕ} (pos : 0<u) : original u+1=2^17*3^0*u := by
  unfold original
  rw [pow_zero,mul_one,Nat.sub_add_cancel (show 0<2^17*u by positivity)]

theorem retained_eq {u : ℕ} (pos : 0<u) : original (3*u)+1=2^17*3^1*u := by
  rw [original_eq (by positivity),pow_zero,mul_one,pow_one,Nat.mul_assoc]

theorem plain_iff {u : ℕ} (pos : 0<u) :
    AtMost false 17 (original u) 48 ↔ u%3^31=172282403051149 := by
  rw [plain.lookup (original_eq pos) (.inl (by decide))]
  simp only [Matches,Nat.add_zero,seed17,exists_eq_left]
  exact Aligns.code (c:=172282403051149) (b:=false) (s:=31) (h:=33) (a:=273)
    (by decide +kernel) (by decide) _

theorem marked_iff {u : ℕ} (pos : 0<u) :
    AtMost true 17 (original u) 50 ↔ u%3^34=12525750328730089 := by
  rw [marked.lookup (original_eq pos) (.inl (by decide))]
  simp only [Matches,Nat.add_zero,seed17,exists_eq_left]
  exact Aligns.code (c:=12525750328730089) (b:=true) (s:=33) (h:=33) (a:=273)
    (by decide +kernel) (by decide) _

private theorem three (b : Bool) (s u : ℕ) :
    Matches b 17 1 s 36 u ↔ Aligns b s 36 u 727 ∨ Aligns b s 36 u 729 ∨ Aligns b s 36 u 759 := by
  change (∃ a, Seed 18 36 a ∧ _) ↔ _
  simp only [seed18,or_and_right,exists_or,exists_eq_left]

theorem retained_iff {u : ℕ} (pos : 0<u) :
    AtMost false 17 (original (3*u)) 52 ↔
      u%3^34=10550547698367426 ∨ u%3^34=9293218387369364 ∨ u%3^34=7110460422065003 := by
  rw [retained.lookup (retained_eq pos) (.inl (by decide)),three]
  refine or_congr (Aligns.code (c:=10550547698367426) ?_ ?_ _)
    (or_congr (Aligns.code (c:=9293218387369364) ?_ ?_ _) (Aligns.code (c:=7110460422065003) ?_ ?_ _))
  all_goals decide +kernel

theorem retained_mark_iff {u : ℕ} (pos : 0<u) :
    AtMost true 17 (original (3*u)) 53 ↔
      u%3^36=77259274497033702 ∨ u%3^36=25970400087035933 ∨ u%3^36=7110460422065003 := by
  rw [retainedMark.lookup (retained_eq pos) (.inl (by decide)),three]
  refine or_congr (Aligns.code (c:=77259274497033702) ?_ ?_ _)
    (or_congr (Aligns.code (c:=25970400087035933) ?_ ?_ _) (Aligns.code (c:=7110460422065003) ?_ ?_ _))
  all_goals decide +kernel

end Seventeen
end CollatzMarks.Mirror
