import CollatzMarks.NextCheckpoint.Witness

/-! Combine the reverse exclusions with supplied positive witnesses.
The two questions retain separate incoming caps. -/
namespace CollatzMarks.NextCheckpoint
open FirstCheckpoint AfterTurn

variable {q T J u : ℕ}

theorem needed (time : T≤1) (cap : J≤47) (yes : FiveHit (origin q) T J) :
    early q T J := by
  by_cases old : J≤43
  · exact .inl (necessary_five time old yes)
  by_cases zero : T=0
  · subst T
    have fee : 46≤J := by
      by_contra! low
      have none := places_marked (T:=0) (h:=41)
        (mt marked_clean.mp (not_not.mpr (yes.extend le_rfl (by omega)))) 0
      rw [marked0] at none;contradiction
    have one := places_marked (h:=43) (mt marked_clean.mp (not_not.mpr (yes.extend le_rfl cap))) 12
    rw [direct47] at one
    exact .inr (.inr (.inl ⟨fee,List.mem_singleton.mp one⟩))
  have pos : 1≤T := by omega
  have short : q%531441%59049=q%59049 := Nat.mod_mod_of_dvd _ (by decide)
  have mid : q%531441%177147=q%177147 := Nat.mod_mod_of_dvd _ (by decide)
  by_cases next : J≤45
  · have a := places_marked (h:=41) (mt marked_clean.mp (not_not.mpr (yes.extend time next))) 11
    rw [through45,show (3:ℕ)^11=177147 by decide] at a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    have hint : q%177147%59049=q%59049 := Nat.mod_mod_of_dvd _ (by decide)
    have pair : q%59049=53464 ∨ q%177147=105952 := by omega
    exact pair.elim (fun h => .inl ⟨h,pos,by omega⟩)
      (fun h => .inr (.inl ⟨pos,by omega,h⟩))
  have switch : q%531441%59049=53464 ∨ q%531441%177147=105952 ∨
      q%531441=289128 ∨ q%531441=361831 ∨ (47≤J ∧ q%531441∈last) := by
    by_cases penultimate : J≤46
    · have a := places_marked (h:=42)
        (mt marked_clean.mp (not_not.mpr (yes.extend time penultimate))) 12
      rw [through46] at a
      have test : ∀ v ∈ [289128,361831,105952,283099,460246,53464,230611,407758,112513,289660,466807,171562,348709,525856],
          v%59049=53464 ∨ v%177147=105952 ∨ v=289128 ∨ v=361831 := by decide +kernel
      exact (test _ a).imp_right (Or.imp_right (Or.imp_right Or.inl))
    have a := places_marked (h:=43) (mt marked_clean.mp (not_not.mpr (yes.extend time cap))) 12
    rw [through47] at a
    have test : ∀ v ∈ [289128,387942,484750,102064,361831,243733,479929,224050,105952,283099,460246,53464,230611,407758,112513,289660,466807,171562,348709,525856,57838,296950,326434,121720,339538,50117],
        v%59049=53464 ∨ v%177147=105952 ∨ v=289128 ∨ v=361831 ∨ v∈last := by decide +kernel
    exact (test _ a).imp_right (Or.imp_right (Or.imp_right
      (Or.imp_right fun mem => ⟨by omega,mem⟩)))
  rw [short,mid] at switch
  rcases switch with low|middle|direct|next|⟨fee,hit⟩
  · exact .inl ⟨low,pos,by omega⟩
  · exact .inr (.inl ⟨pos,by omega,middle⟩)
  · exact .inr (.inr (.inl ⟨by omega,direct⟩))
  · exact .inr (.inr (.inr (.inl ⟨pos,by omega,next⟩)))
  exact .inr (.inr (.inr (.inr ⟨pos,fee,hit⟩)))

theorem two_times (time : T≤1) (cap : J≤47) :
    FiveHit (origin q) T J ↔ early q T J := ⟨needed time cap,enough⟩

theorem before (time : T≤179 ∨ u%2=1 ∧ T≤180) (cap : J≤47) :
    FiveHit (lane u) T J ↔ early (label u) T J := by
  refine ⟨fun hit => ?_,fun rule => by rw [as_origin];exact enough rule⟩
  by_cases one : T≤1
  · rw [as_origin] at hit;exact needed one cap hit
  have yes : FiveHit (lane u) 1 J := by
    by_contra no
    rcases time with le|⟨odd,le⟩
    · exact (marked_clean.mp (five_later cap (marked_clean.mpr no))) (hit.extend le le_rfl)
    obtain ⟨v,rfl⟩ : ∃ v, u=2*v+1 := ⟨u/2,by omega⟩
    exact (marked_clean.mp (odd_later cap (marked_clean.mpr no))) (hit.extend le le_rfl)
  rw [as_origin] at yes
  have h := needed le_rfl cap yes
  simpa only [early,earlyFive,show 1≤T by omega,le_refl] using h

theorem later_five (time : T≤180) (cap : J≤47) :
    FiveHit (lane u) T J ↔ early (label u) T J ∨ (T=180 ∧ 1≤J ∧ u%2=0) := by
  by_cases free : T≤179 ∨ u%2=1 ∧ T≤180
  · rw [before free cap]
    exact (or_iff_left (by omega)).symm
  have last : T=180 := by omega
  subst T
  constructor
  · intro h
    by_cases j : 1≤J
    · exact .inr ⟨rfl,j,by omega⟩
    have small := (FirstCheckpoint.five_iff le_rfl (by omega)).mp h
    exact small.elim (fun early => .inl (.inl early)) .inr
  rintro (e | ⟨_,cost,par⟩)
  · rw [as_origin];exact enough e
  exact (actual_five par).extend le_rfl cost

theorem later_any (time : T≤180) (cap : J≤45) :
    AnyHit (lane u) T J ↔ earlyAny (label u) T J ∨ (T=180 ∧ 1≤J) := by
  by_cases first : T≤179
  · rw [before_180 first cap]
    exact (or_iff_left (by omega)).symm
  by_cases cost : J≤42
  · exact any_iff time cost
  have last : T=180 := by omega
  subst T
  exact iff_of_true ((actual _).extend le_rfl (by omega)) (.inr ⟨rfl,by omega⟩)

theorem unchanged (time : T≤180) (old : 42≤J) (more : J≤45) :
    AnyHit (lane u) T J ↔ AnyHit (lane u) T 42 := by
  rw [later_any time more,any_iff time le_rfl]
  simp only [earlyAny,show 41≤J by omega,show 37≤J by omega,old,show 1≤J by omega]
  norm_num

end CollatzMarks.NextCheckpoint
