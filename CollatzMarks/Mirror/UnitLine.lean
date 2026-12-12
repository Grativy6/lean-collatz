import CollatzMarks.Mirror.Seventeen

/-! On the complete inexpensive line, one more trit decides the unit
condition and three more decide the checkpoint condition. -/
namespace CollatzMarks.Mirror.Seventeen
open Reverse

def quotient (j : ℕ) := 172282403051149+3^31*j
def source (j : ℕ) := original (quotient j)
def partner (j : ℕ) := 20580775643620311039+2^66*j

theorem line (j : ℕ) : source j=22581399132720201727+2^17*3^31*j := by
  unfold source original quotient
  norm_num
  omega

/-- The whole set of successful originals for the unrestricted family price. -/
theorem family {w : ℕ} : AtMost false 17 w 48 ↔ ∃ j, w=source j := by
  constructor
  · intro ok
    obtain ⟨u,eq⟩ := ok.2.1
    have pos : 0<u := by by_contra! no;rw [show u=0 by omega,mul_zero] at eq;omega
    have start : w=original u := by unfold original;omega
    rw [start] at ok
    have a := (plain_iff pos).mp ok
    refine ⟨u/3^31,?_⟩
    rw [source,quotient,←a,Nat.mod_add_div,start]
  rintro ⟨j,rfl⟩
  exact (plain_iff (show 0<quotient j by unfold quotient;omega)).mpr
    (by unfold quotient;rw [Nat.add_mul_mod_self_left];decide)

theorem given (j : ℕ) : source j+1=2^17*3^0*quotient j :=
  original_eq (by unfold quotient;omega)

theorem winner (j : ℕ) : Wins false 17 0 31 33 (source j) (partner j) := by
  have pass : Passage false 17 0 31 33 (quotient j) (partner j) := by
    refine ⟨273,5919578294247804561784559+2^35*3^31*j,9583670480+2^35*j,
      (seed17 _).mpr rfl,?_,?_,?_⟩
    · unfold quotient;ring
    · change _ = 3^31*_
      ring
    change partner j+1=2^31*_
    unfold partner;ring
  obtain ⟨_,small,mark,_,paid,first⟩ := plain.connect (given j) pass
  exact ⟨small,mark,first (.inl (by decide)),paid⟩

/-- A smaller unit at cost 48 is available on two of three lifts.
The negative case uses uniqueness of the actual partner. -/
theorem unit_iff (j : ℕ) :
    (∃ q, q%3≠0 ∧ Wins false 17 0 31 33 (source j) q) ↔ j%3≠0 := by
  have eq : partner j%3=j%3 := by unfold partner;norm_num;omega
  constructor
  · rintro ⟨q,unit,any⟩
    have same := plain.unique (any.passage plain (given j)) ((winner j).passage plain (given j))
    omega
  exact fun good => ⟨_,by rw [eq];exact good,winner j⟩

/-- Of 27 adjacent lifts only one pays for the marked return at cost 50. -/
theorem checkpoint_iff (j : ℕ) :
    AtMost true 17 (source j) 50 ↔ j%27=20 := by
  rw [plain.gate marked (given j) (winner j)]
  have gate : Gate 31 33 (partner j) ↔ partner j ≡ partner 20 [MOD 27] := by
    rw [Nat.ModEq,show partner 20%27=20 by decide +kernel]
    simp [Gate]
  rw [gate]
  change (20580775643620311039+2^66*j ≡ 20580775643620311039+2^66*20 [MOD 27]) ↔
    j ≡ 20 [MOD 27]
  exact ⟨fun eq => (Nat.ModEq.add_left_cancel' _ eq).cancel_left_of_coprime
    ((by decide : Nat.Coprime 27 2).pow_right _).gcd_eq_one,
    fun eq => (eq.mul_left _).add_left _⟩

theorem eliminates {j : ℕ} (unit : j%3≠0) : ¬LeastUnitFailure (source j) := by
  obtain ⟨q,nonzero,small,_,hit,_⟩ := (unit_iff j).mpr unit
  intro bad
  exact bad.no_meeting small nonzero ⟨_,_,hit.1⟩

/-- Even the unrestricted partners on either unit lift still meet
every positive orbit. The statement does not assert their convergence. -/
theorem carries {z : ℕ} (pos : 0<z) (i d B : ℕ) :
    ∃ k≥B, Meet (partner (i+3^d*k)) z := by
  obtain ⟨k,big,_,ok⟩ := Progression.meets_every_address pos 66 d (partner i) B
  exact ⟨k,big,by rw [show partner (i+3^d*k)=partner i+2^66*3^d*k by unfold partner;ring];exact ok⟩

theorem partner_target (i d B : ℕ) :
    CollatzTarget ↔ ∀ k≥B, ReachesOne (partner (i+3^d*k)) := by
  constructor
  · exact fun all k _ => all _ (by unfold partner;omega)
  intro all z pos
  obtain ⟨k,big,hit⟩ := carries pos i d B
  exact hit.reachesOne_iff.mp (all _ big)

end CollatzMarks.Mirror.Seventeen
