import CollatzMarks.FirstCheckpoint.Later

/-! Exact decision rules for the original single-even branch.
Both clocks count ordinary steps. A cutoff of zero permits the start itself. -/
namespace CollatzMarks.FirstCheckpoint
open AfterTurn Reverse
open private shift from CollatzMarks.Mirror.At53.Entries

private theorem base180 : (collatzStep^[180]) seed=349341068962836448 ∧
    oddMoves seed 180=70 := by decide +kernel

variable {T J u : ℕ}

theorem through_180 (u : ℕ) :
    (collatzStep^[180]) (source u)=state u ∧ (collatzStep^[1]) (sender u)=state u := by
  constructor
  · have eq : source u=seed+2^(180-70)*(2*u) := by
      unfold source;ring
    have after : 349341068962836448+3^70*(2*u)=state u := by unfold state;ring
    exact (congrArg (collatzStep^[180]) eq).trans
      (((shift base180.1 base180.2 u).1).trans after)
  rw [Function.iterate_one,collatzStep,if_neg (by rw [Nat.even_iff];unfold sender;omega)]
  unfold state sender;ring

theorem sender_size (u : ℕ) : sender u<source u ∧ source u<state u ∧
    state u/2<source u ∧ state u%2=0 := by
  have lt (a b c d : ℕ) (le : a≤b) (lo : c<d) : a*u+c<b*u+d :=
    Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right u le) lo
  refine ⟨lt _ _ _ _ (by decide) (by decide),lt _ _ _ _ (by decide) (by decide),?_,?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by decide),source,Nat.add_mul,Nat.mul_right_comm _ u]
    exact lt _ _ _ _ (by decide) (by decide)
  rw [state,Nat.mul_assoc,Nat.add_comm,Nat.add_mul_mod_self_left]

theorem first_drop (u : ℕ) : Cluster.FirstDrop (source u) 181 := by
  obtain ⟨_,big,low,even⟩ := sender_size u
  have hit := (through_180 u).1
  constructor
  · have step : collatzStep (state u)=state u/2 := if_pos (Nat.even_iff.mpr even)
    have endpt : (collatzStep^[181]) (source u)=state u/2 :=
      (Function.iterate_succ_apply' collatzStep 180 (source u)).trans
        ((congrArg collatzStep hit).trans step)
    exact lt_of_eq_of_lt endpt low
  intro i le
  by_cases last : i=180
  · subst i;exact le_trans big.le (le_of_eq hit.symm)
  exact (prior u).no_drop _ (by omega)

theorem sender_label (u : ℕ) : sender (3^7*u)%12=5 ↔ u%2=0 := by
  rw [sender,←Nat.mul_assoc,Nat.add_mod,Nat.mul_mod,show 2*3^69*3^7%12=6 by decide,
    show 116447022987612149%12=5 by decide]
  omega

theorem actual (u : ℕ) : AnyHit (lane u) 180 1 :=
  ⟨_,(sender_size _).1,_,le_rfl,_,le_rfl,(through_180 _).1.trans (through_180 _).2.symm⟩

theorem actual_five (even : u%2=0) : FiveHit (lane u) 180 1 :=
  ⟨_,(sender_size _).1,(sender_label u).mpr even,_,le_rfl,_,le_rfl,
    (through_180 _).1.trans (through_180 _).2.symm⟩

theorem before_180 (time : T≤179) (cap : J≤45) :
    AnyHit (lane u) T J ↔ earlyAny (label u) T J := by
  refine ⟨fun hit => ?_,fun rule => by rw [as_origin];exact sufficient rule⟩
  by_cases early : T≤1
  · rw [as_origin] at hit;exact necessary early cap hit
  have yes : AnyHit (lane u) 1 J := by
    by_contra no
    exact (clean.mp (all_later cap (clean.mpr no))) (hit.extend time le_rfl)
  rw [as_origin] at yes
  have h := necessary le_rfl cap yes
  rcases h with zero|⟨_,later⟩
  · exact .inl zero
  exact .inr ⟨by omega,later⟩

theorem before_five (time : T≤179 ∨ u%2=1 ∧ T≤180) (cap : J≤42) :
    FiveHit (lane u) T J ↔ earlyFive (label u) T J := by
  refine ⟨fun hit => ?_,fun rule => by rw [as_origin];exact sufficient_five rule⟩
  by_cases early : T≤1
  · rw [as_origin] at hit;exact necessary_five early (by omega) hit
  have yes : FiveHit (lane u) 1 J := by
    by_contra no
    rcases time with le|⟨odd,le⟩
    · exact (marked_clean.mp (five_later (by omega : J≤47) (marked_clean.mpr no))) (hit.extend le le_rfl)
    obtain ⟨q,rfl⟩ : ∃ q, u=2*q+1 := ⟨u/2,by omega⟩
    exact (marked_clean.mp (odd_later (by omega : J≤47) (marked_clean.mpr no))) (hit.extend le le_rfl)
  rw [as_origin] at yes
  have h := necessary_five le_rfl (by omega) yes
  exact ⟨h.1,by omega,h.2.2⟩

private theorem zero_price (time : T≤180) : ¬AnyHit (lane u) T 0 := by
  rintro ⟨p,sm,i,li,j,lj,hit⟩
  rw [show j=0 by omega,Function.iterate_zero_apply] at hit
  have := (first_drop (3^7*u)).2 i (by omega)
  unfold lane at sm hit
  omega

theorem any_iff (time : T≤180) (cap : J≤42) :
    AnyHit (lane u) T J ↔ earlyAny (label u) T J ∨ (T=180 ∧ 1≤J) := by
  by_cases first : T≤179
  · rw [before_180 first (by omega : J≤45)]
    exact (or_iff_left (by omega)).symm
  have last : T=180 := by omega
  subst T
  constructor
  · intro hit;exact .inr ⟨rfl,by by_contra! no;rw [show J=0 by omega] at hit;exact zero_price le_rfl hit⟩
  rintro (e|⟨_,le⟩)
  · rw [as_origin];exact sufficient e
  exact (actual _).extend le_rfl le

theorem five_iff (time : T≤180) (cap : J≤42) :
    FiveHit (lane u) T J ↔ earlyFive (label u) T J ∨ (T=180 ∧ 1≤J ∧ u%2=0) := by
  by_cases free : T≤179 ∨ u%2=1 ∧ T≤180
  · rw [before_five free cap]
    exact (or_iff_left (by omega)).symm
  have even : u%2=0 := by omega
  have last : T=180 := by omega
  subst T
  constructor
  · rintro ⟨p,sm,_,i,li,j,lj,hit⟩
    refine .inr ⟨rfl,?_,even⟩
    by_contra! no
    exact zero_price le_rfl (u:=u) ⟨p,sm,i,li,j,by omega,hit⟩
  rintro (e|⟨_,le,_⟩)
  · rw [as_origin];exact sufficient_five e
  exact (actual_five even).extend le_rfl le

end CollatzMarks.FirstCheckpoint
