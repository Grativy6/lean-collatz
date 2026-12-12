import CollatzMarks.Guards.Proportion

/-!
A companion started partway through the orbit. If x=2j+1, the next
shortcut gives 3j+2. Carry j along an odd run, or use j/2 when j is even.
Both choices can rule out two even inputs later than the initial run.
-/
namespace CollatzMarks.Guards

open Thin CollatzMarks.Cycle
open private odds_next from CollatzMarks.Thin
open private two_steps from CollatzMarks.RunPair

inductive Mode where
  | free | carry | check | odd | out
deriving DecidableEq, Repr

open Mode

def onOdd (q t k : ℕ) (m : Mode) : Mode :=
  if m=carry ∨ below t k q=true then carry
  else if below t k (2*q)=true ∨ (m=check ∧ below t k 24=true) then check
  else free

def step (q t k bit : ℕ) (m : Mode) : Mode :=
  if m=out ∨ ¬enough (t+1) (k+bit) then out
  else if bit=1 then onOdd q t k m
  else match m with
    | carry | check => odd
    | free => free
    | odd | out => out

def read (q x : ℕ) : ℕ → Mode
  | 0 => free
  | t+1 => step q t (odds t x) (oddUpdate ((shortcut^[t]) x)) (read q x t)

/-- The active states have concrete meanings at the current value y. -/
def Valid (y : ℕ) : Mode → Prop
  | free => True
  | carry => ∃ j, y=3*j+2 ∧ ReachesOne j
  | check => ∃ j, y=3*j+2 ∧ (j%2=0 → ReachesOne j)
  | odd => y%2=1
  | out => False

/-- Once the side path is known to finish, it stays available for
as many odd inputs as occur. -/
theorem carry_odd {y : ℕ} (h : Valid y carry) (bit : y%2=1) :
    Valid (shortcut y) carry := by
  obtain ⟨j,rfl,ok⟩ := h
  refine ⟨shortcut j,?_,(transport j 1).mpr ok⟩
  simp [shortcut,bit,show j%2≠0 by omega]
  omega

/-- The even branch only needs the side path in the even case. -/
theorem forces_odd {y : ℕ} (h : Valid y check) (bit : y%2=0)
    (bad : ¬ReachesOne y) : (shortcut y)%2=1 := by
  obtain ⟨j,rfl,ok⟩ := h
  by_contra wrong
  simp [shortcut,bit] at wrong
  have pair := two_steps (by omega : j%4=2)
  apply bad
  rw [←transport _ 2,pair,transport]
  exact ok (by omega)

private theorem on_odd_valid {n y q t k : ℕ} {m : Mode}
    (fail : LeastUnitFailure n) (scope : Policy n q) (high : 4478976<y)
    (height : ∀ a, below t k a=true → 6*(y+1)≤a*n)
    (valid : Valid y m) (bit : y%2=1) :
    Valid (shortcut y) (onOdd q t k m) := by
  let j := y/2
  have pos : 0<j := by unfold j;omega
  have eq : y=2*j+1 := by unfold j;omega
  have start : shortcut y=3*j+2 := by simp [shortcut,bit];omega
  rw [onOdd]
  split
  · rename_i h
    rcases h with rfl|low
    · exact carry_odd valid bit
    have bound := height _ low
    exact ⟨j,start,side_finishes fail scope pos (by omega)⟩
  split
  · rename_i h
    refine ⟨j,start,?_⟩
    intro even
    have half : shortcut j=j/2 := by simp [shortcut,even]
    rw [←transport _ 1,Function.iterate_one,half]
    rcases h with low|⟨rfl,low⟩
    · have h := height _ low
      rw [Nat.mul_assoc 2 q] at h
      exact side_finishes fail scope (by omega) (by omega)
    · obtain ⟨v,hv,_⟩ := valid
      have := height _ low
      exact fail.smaller _ (by omega) (by omega)
  · trivial

theorem valid {n q : ℕ} (fail : LeastUnitFailure n) (scope : Policy n q)
    (d : ℕ) : Valid ((shortcut^[d]) n) (read q n d) := by
  have big := fail.above checked_floor
  have all (t : ℕ) := big.trans_le (fail.high t)
  induction d with
  | zero => trivial
  | succ t ih =>
    let y := (shortcut^[t]) n
    let m := read q n t
    have old : Valid y m := ih
    have live : m≠out := by intro e; rw [e] at old;exact old
    have bound : enough (t+1) (odds t n + oddUpdate y) := by
      have r := line fail (t:=t+1) (by omega)
      unfold enough at r ⊢
      rwa [odds_next] at r
    rw [read,step.eq_def,if_neg (not_or_intro live (not_not.mpr bound)),Function.iterate_succ_apply']
    by_cases bit : oddUpdate y=1
    · have oddBit : y%2=1 := by unfold oddUpdate at bit;split at bit <;> omega
      rw [if_pos bit]
      exact on_odd_valid fail scope (all t)
        (fun a ↦ below_sound fail (t:=t)) old oddBit
    rw [if_neg bit]
    have even : y%2=0 := by unfold oddUpdate at bit;split at bit <;> omega
    have bad : ¬ReachesOne y := fun done ↦ fail.bad ((transport n t).mp done)
    rw [show read q n t=m from rfl]
    clear_value m
    cases m with
    | free => trivial
    | carry =>
      obtain ⟨j,hj,finish⟩ := old
      exact forces_odd ⟨j,hj,fun _ ↦ finish⟩ even bad
    | check => exact forces_odd old even bad
    | odd => change y%2=1 at old;omega
    | out => contradiction

theorem live {n q : ℕ} (fail : LeastUnitFailure n) (scope : Policy n q)
    (d : ℕ) : read q n d≠out := by
  have ok := valid fail scope d
  intro e
  rw [e] at ok
  exact ok

theorem unconditional {n : ℕ} (fail : LeastUnitFailure n)
    (d : ℕ) : read 8 n d≠out :=
  live fail (.inl rfl) d

end CollatzMarks.Guards
