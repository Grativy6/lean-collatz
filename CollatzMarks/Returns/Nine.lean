import CollatzMarks.Returns.GuardedRead

/-! Room B. Two different senders after imposing the extra wide guard.
This part fixes the two counters and establishes completeness of the list.
The depth-dependent result on the original starts is in Screening. -/
namespace CollatzMarks.NineReturns

open SixReturns

def liftIndex (z : ℕ) := 59638 + 3^16*z

def arrival (z : ℕ) := 48909915392245767 + 3^36*liftIndex z

def high (z : ℕ) := 393941192074271635828787 + 2^80*liftIndex z
def low (z : ℕ) := 393941192074271635330151 + 2^80*liftIndex z

def startH (z : ℕ) := 45010621221571219563230641151 + 2^92*(3^8*z)
def startL (z : ℕ) := 45010621221571219563230329855 + 2^92*(3^8*z)

def Trip (z q : ℕ) := Wide.Path q 9 80 36 (arrival z)

/-- The complete backwards calculation at the least nonnegative
destination in the ternary class. Only two triples have the given totals. -/
theorem reduced :
    back 9 48909915392245767 =
      [(747872731828500058643716,73,31), (886367682167111180614772,78,34),
       (393941192074271635828787,80,36), (787882384148543271657575,81,36),
       (498581821219000038464723,74,32), (443183841083555589746420,77,34),
       (196970596037135817665075,79,36), (393941192074271635330151,80,36)] := by
  decide +kernel

private theorem base (q : ℕ) :
    Wide.Path q 9 80 36 48909915392245767 ↔
      q=393941192074271635828787 ∨ q=393941192074271635330151 := by
  rw [←back_iff,reduced]
  simp

/-- Exact sender list, before testing the two corresponding original starts. -/
theorem pair (z q : ℕ) : Trip z q ↔ q=high z ∨ q=low z := by
  constructor
  · intro path
    have split : arrival z/3^36=liftIndex z ∧ arrival z%3^36=48909915392245767 := by
      exact (Nat.div_mod_unique (by decide : 0<(3:ℕ)^36)).mpr ⟨rfl,by decide⟩
    obtain ⟨eq,rest⟩ := (digits ..).mp path
    rw [split.2,base] at rest
    have hit := Nat.mod_add_div q (2^80)
    rw [eq,split.1] at hit
    rcases rest with h|h
    · left
      rw [h] at hit
      exact hit.symm
    · right
      rw [h] at hit
      exact hit.symm
  · rintro (rfl|rfl)
    · exact ((base _).mpr (.inl rfl)).lift (liftIndex z)
    · exact ((base _).mpr (.inr rfl)).lift (liftIndex z)

theorem readings (z : ℕ) :
    high z=low z+76*6561 ∧ high z%8=3 ∧ low z%8=7 ∧
    startH z=startL z+19*2^14 ∧ startH z%2^14=15359 ∧ startL z%2^14=15359 ∧
    startH z%2^15=15359 ∧ startL z%2^15=31743 := by
  norm_num [high,low,startH,startL]
  omega

theorem both (z : ℕ) : Trip z (high z) ∧ Trip z (low z) ∧ high z ≠ low z :=
  ⟨(pair ..).mpr (.inl rfl),(pair ..).mpr (.inr rfl),by have := (readings z).1;omega⟩

theorem outputs {z q : ℕ} (h : Trip z q) :
    Roll.atLeft q 116=Roll.right (arrival z) ∧
    Roll.atRight q 116=Roll.left (arrival z) := by
  have out := Wide.Path.output h
  rw [if_neg (by decide),show 80+36=116 by decide,Prod.mk.injEq] at out
  exact out

theorem sources (z : ℕ) :
    Origin.Source (high z) (startH z) 8 ∧ Origin.Source (low z) (startL z) 8 := by
  constructor
  · refine ⟨Or.inr ?_,43955684786690644104717423+2^82*(3^8*z),?_,?_⟩
    · norm_num [startH]
      omega
    · unfold high liftIndex
      ring
    · unfold startH
      ring
  · refine ⟨Or.inl ?_,43955684786690644104717119+2^82*(3^8*z),?_,?_⟩
    · norm_num [startL]
      omega
    · unfold low liftIndex
      ring
    · unfold startL
      ring

theorem origins (z : ℕ) :
    Exit.start (high z)=startH z ∧ Exit.start (low z)=startL z ∧
    Exit.excess (high z)=8 ∧ Exit.excess (low z)=8 := by
  obtain ⟨a,b⟩ := sources z
  simp [Exit.start,Exit.excess,Origin.unique a,Origin.unique b]


end CollatzMarks.NineReturns
