import CollatzMarks.Mixed.Exhaust

/-! A progression with a smaller partner for every member,
an unbounded negative for the old affine language, and a single
checked word in the extended language. -/
namespace CollatzMarks.JumpFamily
open Mixed

def line : Ray := ⟨262144,244735⟩
def start (q : ℕ) := 262144*q+244735
def middle (q : ℕ) := 531441*q+496150
def left (q : ℕ) := 177147*q+165383
def right (q : ℕ) := 221184*q+206495
def script := "UUUUUUUUUUUUUUUUUUJEOOEOOOEOOOOO".toList

theorem accepted : Jump.accepts line line script=true := by decide +kernel

theorem lower (q : ℕ) : Lower (start q) := Jump.sound accepted q ⟨0,0,rfl⟩

theorem at_thirty (q : ℕ) : (collatzStep^[30]) (start q)=middle q := by
  have go := ordinary_profile 18 q 244735
  rw [show shortcutProfile 18 244735=(12,496150) by decide +kernel] at go
  exact go

theorem return_clock (q : ℕ) : (collatzStep^[23]) (right q)=3*middle q+1 := by
  have go := ordinary_profile 13 (27*q) 206495
  rw [show shortcutProfile 13 206495=(10,1488451) by decide +kernel] at go
  change (collatzStep^[23]) (8192*(27*q)+206495)=59049*(27*q)+1488451 at go
  rw [show 8192*(27*q)+206495=right q by unfold right;ring] at go
  rw [go];unfold middle;ring

def LeftWorks (q : ℕ) :=
  (collatzStep^[30]) (start q)=collatzStep (left q)
def RightWorks (q : ℕ) :=
  (collatzStep^[31]) (start q)=(collatzStep^[23]) (right q)

private theorem odd_step (x : ℕ) : collatzStep x=3*x+1 ↔ x%2=1 := by
  simp only [collatzStep,Nat.even_iff]
  split <;> omega

private theorem pick (q : ℕ) : left q%2=1 ↔ q%2=0 := by
  unfold left
  rw [Nat.add_mod, Nat.mul_mod]
  norm_num
  omega

private theorem middle_bit (q : ℕ) : middle q%2=1 ↔ q%2=1 := by
  unfold middle
  rw [Nat.add_mod, Nat.mul_mod]
  norm_num

private theorem later (q : ℕ) : (collatzStep^[31]) (start q)=collatzStep (middle q) :=
  (Function.iterate_succ_apply' collatzStep 30 (start q)).trans (congrArg collatzStep (at_thirty q))

/-- At these clocks the parity tells us exactly which witness fits. -/
theorem clocks (q : ℕ) :
    (LeftWorks q ↔ q%2=0) ∧ (RightWorks q ↔ q%2=1) := by
  constructor
  · rw [LeftWorks,at_thirty,show middle q=3*left q+1 by unfold middle left;ring,
        eq_comm,odd_step,pick]
  · rw [RightWorks,later,return_clock,odd_step,middle_bit]

theorem smaller (q : ℕ) :
    0<left q ∧ left q<start q ∧ 0<right q ∧ right q<start q := by
  unfold left right start;omega

/-- Every member is covered, even using the old alphabet when
the quotient parity is supplied. -/
theorem two_words :
    follows ⟨524288,244735⟩ ⟨524288,244735⟩ "UUUUUUUUUUUUUUUUUUUO".toList=true ∧
    follows ⟨524288,506879⟩ ⟨524288,506879⟩ "UUUUUUUUUUUUUUUUUUUEEOOEOOOEOOOOO".toList=true :=
  by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem no_old_word : ¬∃ w, follows line line w=true := by
  rw [←Uniform.Search.correct (by decide : 0<line.a)]
  decide +kernel

theorem strict_extension : (¬∃ w, follows line line w=true) ∧ (∃ w, Jump.accepts line line w=true) :=
  ⟨no_old_word,script,accepted⟩

end CollatzMarks.JumpFamily
