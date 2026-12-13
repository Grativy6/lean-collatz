import CollatzMarks.LocalFloor.Net

/-! A fixed index can be cleared either by its own price or by
a longer clock. The combined screen still has a rising child in
each live address at every finite depth. -/
namespace CollatzMarks.LocalFloor
open Finset Thin
open private earlier from CollatzMarks.Thin
variable {a d t n k : ℕ}

theorem tag_period (d k n : ℕ) : tag d (period d*k+n) ↔ tag d n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm _ (period d),Nat.add_assoc,tag_shift,ih]

theorem net_at (small : a<4478976) :
    start a (t%2^d)∈net d ↔ key a∈live ∧ passes d (start a t) ∧ ¬tag d (start a t) := by
  have eq : period d*(t/2^d)+start a (t%2^d)=start a t := by
    unfold period start
    rw [Nat.mul_assoc,Nat.add_left_comm,←Nat.mul_add,Nat.div_add_mod]
  have h := tag_period d (t/2^d) (start a (t%2^d))
  rw [eq] at h
  rw [keep,layer _ _ _ small,stays,fixed,h,and_assoc]

theorem escapes (small : a<4478976) (liveKey : key a∈live)
    (unit : (start a t)%3≠0) (out : start a (t%2^d)∉net d) : Resolved (start a t) := by
  by_cases h : tag d (start a t)
  · exact .inr (tag_return h)
  exact pays (d:=d) unit (fun ok => out ((net_at small).mpr ⟨liveKey,ok,h⟩))

theorem checkpoint_target : CollatzTarget ↔ ∀ a<4478976, key a∈live → ∀ t,
    ∃ d, start a (t%2^d)∉net d := by
  constructor
  · intro done a le keyA t
    obtain ⟨d,off⟩ := target.mp done a le keyA t
    exact ⟨d,fun inside => off ((net_at le).mp inside).2.1⟩
  intro hits
  apply SievePath.conclude
  intro a low t cand unit
  by_cases c : covered (start a t)
  · exact .inr (smaller c)
  have l := (read _).mpr ⟨cand,c⟩
  rw [fixed] at l
  obtain ⟨_,m⟩ := hits _ low l t
  exact escapes low l unit m

theorem rising_untagged (high : score a d t=odds 11 a+d) : ¬tag d (start a t) := by
  rintro ⟨k,v,hi,le,hit,eq⟩
  have early := earlier le a t high
  unfold score at early
  rw [←eq,(endpoint (by omega : 4≤k) hit).1] at early
  omega

theorem left_in_every (small : a<4478976) (l : key a∈live) (d : ℕ) :
    ∃ t<2^d, start a t∈net d := by
  obtain ⟨t,lt,full⟩ := rising_child a d
  have yes : key (start a t)∈live := by rwa [fixed]
  have base : odds 11 (start a t)=odds 11 a := by
    rw [SievePath.initial,SievePath.initial a,show start a t%2048=a%2048 from congrArg Prod.fst (fixed _ _)]
  have state := rise_state (n:=start a t) (d:=d) (by rw [base];exact full)
  have ok : passes d (start a t) := by
    intro j le
    rw [(state.2 j le).1,(state.2 j le).2]
    exact rising_price ((read _).mp yes).1 _
  have keep := (net_at (t:=t) (d:=d) small).mpr ⟨l,ok,rising_untagged full⟩
  rw [Nat.mod_eq_of_lt lt] at keep
  exact ⟨t,lt,keep⟩

end CollatzMarks.LocalFloor
