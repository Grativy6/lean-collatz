import CollatzMarks.Second.Earlier

/-! The loss at step 94 exceeds every fixed additive correction
to the depth d. The exceptional depths admit an explicit cardinality
bound. Neither assertion presupposes the Collatz conjecture. -/
namespace CollatzMarks.Second.Line
open Thin Entrance Reverse Finset
variable {n H d q C : ℕ}

theorem expand {c k : ℕ} (yes : Visit n c H) (more : c≤k) :
    Visit n k H := by
  obtain ⟨p,pos,lt,i,hi,j,hit,fee⟩ := yes
  exact ⟨p,pos,lt,i,hi,j,hit,by omega⟩

theorem now (d q C : ℕ) : Visit (start d q) C 95 := by
  obtain ⟨pos,lt,hit,bill⟩ := small_visitor d q
  refine ⟨_,pos,lt,95,le_rfl,1,hit.symm,?_⟩
  rw [bill,show 95=94+1 by rfl,oddMoves,(at_94 ..).2]
  omega

theorem base_floor (d q : ℕ) : ¬Visit (start d q) d 94 := by
  rintro ⟨p,_,lt,seen⟩
  rw [at_last,(at_94 ..).1,(at_94 ..).2] at seen
  obtain ⟨i,hit,price⟩ := seen
  have := full_price lt hit
  omega

theorem threshold (none : ¬Visit n C 94) (yes : Visit n C 95) :
    Visit n C H ↔ 95≤H := by
  constructor
  · rintro ⟨p,lo,lt,seen⟩
    by_contra! small
    exact none ⟨p,lo,lt,seen.extend (by omega)⟩
  intro high
  obtain ⟨p,lo,lt,seen⟩ := yes
  exact ⟨p,lo,lt,seen.extend high⟩

def Exceptional (C d : ℕ) := ∃ q, Visit (start d q) (d+C) 94

/-- One odd start in the short list can account for only one
depth, because a path cannot visit 92 twice. -/
theorem finite_exception (C : ℕ) :
    ∃ rows : Finset ℕ, rows.card≤15*3^C/2^C ∧ ∀ d, d∈rows ↔ Exceptional C d := by
  classical
  let height (w : ℕ) :=
    if h : ∃ t, (shortcut^[t]) w=92 then odds (Nat.find h) w-37 else 0
  let possible := (range (15*3^C/2^C)).image fun i => height (2*i+1)
  refine ⟨possible.filter (Exceptional C),
    (card_filter_le ..).trans (card_image_le.trans (card_range _).le),?_⟩
  intro d
  rw [mem_filter]
  refine ⟨And.right,fun hit => ⟨?_,hit⟩⟩
  obtain ⟨q,p,_,lt,seen⟩ := hit
  obtain ⟨w,t,odd,go,ct,low,_⟩ := through lt seen
  obtain ⟨i,eq⟩ : ∃ i, w=2*i+1 := ⟨w/2,by omega⟩
  refine mem_image.mpr ⟨i,mem_range.mpr ?_,?_⟩
  · apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos C)).mpr
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
    calc
      _ = 2^C*(w+1) := by rw [Nat.succ_eq_add_one,eq];ring
      _ ≤ _ := low.le.trans_eq (by ring)
  · have ex : ∃ j, (shortcut^[j]) w=92 := ⟨t,go⟩
    rw [←eq,show height w=odds (Nat.find ex) w-37 from dif_pos ex,
      unique (Nat.find_spec ex) go,ct,Nat.add_sub_cancel]

theorem eventual (C : ℕ) :
    ∃ D, ∀ d≥D, ∀ q H, Visit (start d q) (d+C) H ↔ 95≤H := by
  obtain ⟨rows,_,exactSet⟩ := finite_exception C
  obtain ⟨m,top⟩ := rows.finite_toSet.bddAbove
  refine ⟨m+1,fun d high q H => threshold ?_ (now ..)⟩
  intro yes
  exact (show m<d from high).not_ge (top ((exactSet d).mpr ⟨q,yes⟩))

theorem log_value (d : ℕ) : Nat.log 3 (start d 1)=d+37 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · unfold start;rw [pow_add];norm_num;omega
  unfold start
  rw [show d+37+1=d+38 by omega,pow_add]
  have : 0<3^d := by positivity
  norm_num
  omega

theorem logarithmic (bonus : ℕ) :
    ∃ D, ∀ d≥D, ∀ H, Visit (start d 1) (Nat.log 3 (start d 1)+bonus) H ↔ 95≤H := by
  obtain ⟨D,hi⟩ := eventual (37+bonus)
  exact ⟨D,fun d far H => by rw [log_value,Nat.add_assoc];exact hi d far 1 H⟩

end CollatzMarks.Second.Line
