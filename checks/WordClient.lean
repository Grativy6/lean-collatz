import CollatzMarks.Mixed.Targets

/-! One unbounded negative, a smaller reachable start, and the
consequence of the full grid width for word search. -/
namespace WordClient
open CollatzMarks Mixed Uniform

private theorem below {y : Ray} (a : 0<y.a) (s : Uniform.Small ⟨4,3⟩ y) :
    (terminal y).a<9 := by
  obtain ⟨m,n⟩ := y
  simp only [Uniform.Small] at a s
  obtain ⟨lo,hi,mx⟩ := s
  interval_cases m <;> interval_cases n <;> decide +kernel

private theorem none_here {t : Ray} (odd : t.a%2=1) (size : 9≤t.a) :
    ¬Sender ⟨4,3⟩ t := by
  rintro ⟨y,small,hit⟩
  have pos : 0<y.a := (positive_up hit).mpr (by omega)
  have eq : terminal y=t := (closed pos).agree ⟨hit,odd⟩ (.id _)
  have := below pos small
  rw [eq] at this
  omega

theorem all_words : ¬∃ w, follows ⟨4,3⟩ ⟨4,3⟩ w=true := by
  rw [classification (by decide : 0<(⟨4,3⟩ : Ray).a)]
  rintro (a|⟨_,a⟩|⟨_,a⟩) <;> exact none_here (by decide +kernel) (by decide +kernel) a

theorem small_example : ReachesOne 3 := ⟨7,by decide +kernel⟩

theorem horizon : cap (2^18*3^7)=119 := by decide +kernel

theorem positive (q : ℕ) : Lower (262144*q+19455) := by
  let k : Ray := ⟨262144,19455⟩
  have h : follows k k "UUUUUUUUUUUUUUUUUUOTOEOOEOEOOOOO".toList=true := by decide +kernel
  obtain ⟨w,_,ok⟩ := one_word h
  exact follows_sound ok q ⟨0,0,rfl⟩

#print axioms all_words
#print axioms bounded_iff
#print axioms classification
#print axioms positive
end WordClient
