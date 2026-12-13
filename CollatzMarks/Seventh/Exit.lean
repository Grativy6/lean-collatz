import CollatzMarks.Seventh.Census
import CollatzMarks.Seventh.Lift

/-! Keep price twelve globally. At the busiest parent, ask the
stronger price-fourteen question. Both negative tests are exact. -/
namespace CollatzMarks.Seventh
open Finset LocalFloor Across Thin
variable {a t n : ℕ}

def still (a t : ℕ) :=
  label (start a t) ∈ left ∧ (a=231413 → firstPrice (t%729) (t/729)=0)

theorem hardest (t : ℕ) : still 231413 t ↔ ¬VisitRay.By (start 231413 t) 14 7 := by
  have yes : key (start 231413 t)∈live := by rw [fixed];exact peak.1
  rw [still,survives,and_iff_right yes,at14]
  simp only [fourteen, forall_const]

theorem missed (ok : key a ∈ live) (t : ℕ) :
    label (start a t)∈left ↔ suffix (start a t)∈missesAt (key a) := by
  have h := (grid_iff _).mpr (show key (start a t) ∈ live by rw [fixed];exact ok)
  have small : suffix (start a t) ∈ range 729 := mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [left,mem_sdiff,hits,mem_filter,missesAt,mem_sdiff,hitsAt,mem_filter,
    and_iff_right h,and_iff_right h,and_iff_right small,and_iff_right small,label,fixed]

theorem slot_iff (t s : ℕ) (small : s<729) :
    suffix (start 231413 t)=index s ↔ t%729=s := by
  rw [slot]
  exact ⟨unique (Nat.mod_lt _ (by decide)) small,congrArg index⟩

theorem residual (ok : key a ∈ live) (t d : ℕ) :
    ∃ j < 729, still a (t+2^d*j) := by
  by_cases point : a=231413
  · subst a
    obtain ⟨j,⟨low,eq⟩,_⟩ := permute 231413 t d (index 61) (by decide)
    refine ⟨j,low,?_⟩
    rw [hardest,at14,(slot_iff _ _ (by decide)).mp eq]
    exact ⟨by decide +kernel,by simp [firstPrice]⟩
  have pos : 0 < (missesAt (key a)).card := by
    rw [miss_count];have := maximum ok;omega
  obtain ⟨i,mem⟩ := card_pos.mp pos
  obtain ⟨j,⟨lt,eq⟩,_⟩ := permute a t d i (mem_range.mp (mem_sdiff.mp mem).1)
  exact ⟨j,lt,(missed ok _).mpr (by rwa [eq]),fun h => (point h).elim⟩

def remains (a d t : ℕ) :=
  still a t ∧ start a (t%2^d) ∈ ClockGap.remainingCells d

theorem any_depth (low : a < 4478976) (ok : key a ∈ live) (d : ℕ) :
    ∃ k < 729*2^d, remains a d k := by
  obtain ⟨v,small,pass⟩ := ClockGap.each_parent low ok d
  obtain ⟨j,limit,openCell⟩ := residual ok v d
  have high := Nat.mul_le_mul_left (2^d) (show j+1 ≤ 729 from limit)
  rw [Nat.mul_succ,Nat.mul_comm (2^d) 729] at high
  exact ⟨_,by omega,openCell,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small];exact pass⟩

theorem least (bad : LeastFailingReturn n) : label n∈left := by
  refine (survives n).mpr ⟨keeps_minimum bad,?_⟩
  rintro ⟨p,lt,m,i,_,j,hit,_⟩
  exact bad.no_smaller_meeting lt m ⟨i,j,hit.symm⟩

theorem coverage : CollatzTarget ↔ ∀ a < 4478976, key a ∈ live →
    ∀ t, ∃ d, ¬remains a d t := by
  constructor
  · intro all a small ok t
    obtain ⟨d,out⟩ := ClockGap.coverage.mp all a small ok t
    exact ⟨d,fun yes => out yes.2⟩
  intro leave
  apply SievePath.conclude
  intro a small t cand _
  by_cases old : covered (start a t)
  · exact .inr (LocalFloor.smaller old)
  have liveA := (LocalFloor.read _).mpr ⟨cand,old⟩
  by_cases mem : still a t
  · rw [fixed] at liveA
    obtain ⟨d,no⟩ := leave a small liveA t
    exact Across.wins_early (d:=d) small liveA (fun yes => no ⟨mem,yes.2⟩)
  by_cases point : a=231413
  · subst a
    rw [hardest,not_not] at mem
    obtain ⟨p,lt,m,i,_,j,go,_⟩ := mem
    exact .inr ⟨p,lt,m,i,j,go.symm⟩
  have yes : MovingCut.By (start a t) 7 := by
    by_contra no
    exact mem ⟨(survives _).mpr ⟨liveA,no⟩,fun h => (point h).elim⟩
  obtain ⟨p,lt,m,i,_,j,go,_⟩ := yes
  exact .inr ⟨p,lt,m,i,j,go.symm⟩

end CollatzMarks.Seventh
