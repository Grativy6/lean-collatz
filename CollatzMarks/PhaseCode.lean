import CollatzMarks.Carry
import CollatzMarks.Sparse

/-! The receipt question is the entire future parity sequence, from
each possible position on one fixed orbit. Both the arbitrary decoder
and the deterministic state machine have the same sharp price. -/

namespace CollatzMarks.Carry
open Sparse Thin
open private reachable from CollatzMarks.Thin
open private to_short from CollatzMarks.RisingPrice

/-- The receiver gets only the label and the *relative* lookahead. -/
def Code (n N : ℕ) : Prop :=
  ∃ (send : ℕ → Fin N) (read : Fin N → ℕ → ℕ), ∀ i t : ℕ,
    read (send i) t = walk n (t+i)%2

/-- A machine with no extra clock, input or storage once started. -/
def Machine (n N : ℕ) : Prop :=
  ∃ (init : Fin N) (step : Fin N → Fin N) (emit : Fin N → ℕ), ∀ t : ℕ,
    emit ((step^[t]) init)=walk n t%2

def RepeatBy (n N : ℕ) : Prop :=
  ∃ i j, i<j ∧ j≤N ∧ walk n i=walk n j

theorem machine_code {n N : ℕ} (m : Machine n N) : Code n N := by
  obtain ⟨init,step,emit,correct⟩ := m
  refine ⟨fun i => (step^[i]) init,fun s t => emit ((step^[t]) s),?_⟩
  intro i t
  change emit ((step^[t]) ((step^[i]) init))=walk n (t+i)%2
  rw [←Function.iterate_add_apply]
  exact correct _

/-- Equality of every finite window forces equality of the actual carries. -/
theorem all_same {x y : ℕ} (h : ∀ t, walk x t%2=walk y t%2) : x=y := by
  let L := max x y + 1
  have room : max x y < 2^L :=
    lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (by decide : 1<2))
  exact recover (lt_of_le_of_lt (le_max_left _ _) room)
    (lt_of_le_of_lt (le_max_right _ _) room) (fun i _ => h i)

theorem code_repeats {n N : ℕ} (code : Code n N) : RepeatBy n N := by
  obtain ⟨send,read,right⟩ := code
  have eq {i j : ℕ} (same : send i=send j) : walk n i=walk n j := by
    apply all_same
    intro t
    unfold walk
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply,←right,←right,same]
  by_contra none
  have inj : Function.Injective (fun i : Fin (N+1) => send i.val) := by
    intro i j same
    have states := eq same
    rcases lt_trichotomy i.val j.val with lt|e|lt
    · exact False.elim (none ⟨_,_,lt,Nat.le_of_lt_succ j.isLt,states⟩)
    · exact Fin.ext e
    · exact False.elim (none ⟨_,_,lt,Nat.le_of_lt_succ i.isLt,states.symm⟩)
  have h := Fintype.card_le_of_injective _ inj
  simp at h

/-- Store the position until the end of the tabulated orbit, then
return to the entry with the identical state. -/
theorem repeat_machine {n N : ℕ} (r : RepeatBy n N) : Machine n N := by
  obtain ⟨i,j,lt,le,same⟩ := r
  let init : Fin N := ⟨0,by omega⟩
  let step (s : Fin N) : Fin N :=
    if h : s.val+1<j then ⟨s.val+1,h.trans_le le⟩ else ⟨i,lt.trans_le le⟩
  let emit (s : Fin N) := walk n s.val%2
  have exact_state (t : ℕ) :
      ((step^[t]) init).val<j ∧ walk n ((step^[t]) init).val=walk n t := by
    induction t with
    | zero => exact ⟨by simp [init];omega,rfl⟩
    | succ t ih =>
      let s := (step^[t]) init
      have next : walk n (s.val+1)=walk n (t+1) := by
        unfold walk
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        exact congrArg shortcut ih.2
      rw [Function.iterate_succ_apply']
      change (step s).val<j ∧ walk n (step s).val=walk n (t+1)
      by_cases early : s.val+1<j
      · simpa only [step,dif_pos early] using And.intro early next
      have endpt : s.val+1=j := by have hs : s.val<j := ih.1;omega
      rw [endpt] at next
      simpa only [step,dif_neg early] using And.intro lt (same.trans next)
  exact ⟨init,step,emit,fun t => congrArg (·%2) (exact_state t).2⟩

theorem machine_iff (n N : ℕ) : Machine n N ↔ RepeatBy n N :=
  ⟨fun m => code_repeats (machine_code m), repeat_machine⟩

theorem code_iff (n N : ℕ) : Code n N ↔ RepeatBy n N :=
  ⟨code_repeats, fun r => machine_code (repeat_machine r)⟩

/-- Arbitrarily late dips below a fixed ceiling characterize
finite-state encodability of a fixed orbit, including other cycles. -/
theorem finite_iff (a k : ℕ) {A : ℕ} (ha : 1≤A) :
    (∃ N, Machine (start a k) N) ↔
      ∀ B, ∃ b ≥ B, 3^score a (8*blocks b) (k%2^(8*blocks b)) ≤ A*2^(11+8*blocks b) := by
  rw [← fixed_iff a k ha]
  constructor
  · rintro ⟨N,works⟩
    obtain ⟨i,j,lt,_,eq⟩ := (machine_iff _ _).mp works
    exact ⟨i,j,lt,eq⟩
  · rintro ⟨i,j,lt,eq⟩
    exact ⟨j,repeat_machine ⟨i,j,lt,le_rfl,eq⟩⟩

theorem small_finishes {n N : ℕ} (pos : 0<n) (few : N<15241)
    (code : Code n N) : ReachesOne n := by
  obtain ⟨i,j,lt,le,eq⟩ := code_repeats code
  by_contra bad
  have high := Cycle.above Cycle.checked_floor pos bad i
  have loop : (shortcut^[j-i]) (walk n i)=walk n i := by
    unfold walk
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel lt.le]
    exact eq.symm
  have over : 2<walk n i := by unfold walk;omega
  have := (Cycle.minimum_period over (by omega) loop).1
  omega

/-- For a positive start, reaching one is equivalent to admitting a
tail with a parity table smaller than the cycle barrier. -/
theorem tail_iff {n : ℕ} (pos : 0<n) :
    ReachesOne n ↔ ∃ i N, N < 15241 ∧ Code (walk n i) N := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨i,hi,_⟩ := to_short (by decide : 1%2=1) hj
    refine ⟨i,2,by decide,?_⟩
    rw [walk,hi]
    exact (code_iff _ _).mpr ⟨0,2,by decide,le_rfl,by decide⟩
  · rintro ⟨i,N,few,code⟩
    obtain ⟨j,hj⟩ := reachable n i
    by_contra bad
    have high : 0<walk n i :=
      lt_trans (by decide : 0<4478976) (Cycle.above Cycle.checked_floor pos bad i)
    have done := small_finishes high few code
    exact bad ((reachesOne_iterate_iff n j).mp (hj.symm ▸ done))


/-- A first visit at u forbids every repeated state through that visit. -/
theorem first_forces_labels {n u N : ℕ} (one : walk n u=1)
    (first : ∀ i<u, walk n i≠1) (code : Code n N) : u<N := by
  obtain ⟨i,j,lt,le,eq⟩ := code_repeats code
  by_contra! small
  apply first (u-j+i) (by omega)
  unfold walk at eq ⊢
  rw [Function.iterate_add_apply,eq,←Function.iterate_add_apply,Nat.sub_add_cancel (by omega : j≤u)]
  exact one

private def waits : ℕ → ℕ → Bool
  | 0,x => x==1
  | t+1,x => x != 1 && waits t (shortcut x)

private theorem waits_sound {t n : ℕ} (test : waits t n=true) :
    walk n t=1 ∧ ∀ i<t, walk n i≠1 := by
  induction t generalizing n with
  | zero => exact ⟨eq_of_beq test,fun _ h => False.elim (by omega)⟩
  | succ t ih =>
    rw [waits,Bool.and_eq_true] at test
    obtain ⟨hit,avoid⟩ := ih test.2
    refine ⟨?_,?_⟩
    · rwa [walk,Function.iterate_succ_apply]
    intro j hj
    cases j with
    | zero => simpa [walk] using test.1
    | succ j =>
      rw [walk,Function.iterate_succ_apply]
      exact avoid j (by omega)

/-- A live carry from the second home example. The quotient k=1
has only one bit, but the future after consuming it needs 162 labels. -/
theorem one_bit_index (N : ℕ) : Code (value 236201 1 1) N ↔ 162≤N := by
  rw [one_more_bit.1]
  constructor
  · intro c
    obtain ⟨hit,avoid⟩ := waits_sound (by decide +kernel : waits 161 67975240=true)
    exact first_forces_labels hit avoid c
  · intro enough
    exact (code_iff _ _).mpr ⟨160,162,by decide,enough,by decide +kernel⟩

theorem eight_bits :
    Machine (value 236201 1 1) (2^8) ∧ ¬Code (value 236201 1 1) (2^7) := by
  refine ⟨(machine_iff _ _).mpr ((code_iff _ _).mp ((one_bit_index _).mpr (by decide))),?_⟩
  rw [one_bit_index]
  decide

end CollatzMarks.Carry
