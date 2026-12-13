import CollatzMarks.Full158.Direct

/-! Retain the two old residues and split around them. The
other 241 residues modulo 243 require just 17 ternary prefixes. -/
namespace CollatzMarks.Full158
open Route Allowance Entrance
variable {t p j : ℕ}

def at3 : List ℕ := [53,260,269,296,342,350,431,506,539,620,670]
def at19 : List ℕ := [114,123,150,204,285,360,393,474,524,561,636]
def qualifies (r : ℕ) := r=706 ∨ r ∈ at3 ∨ r ∈ at19
instance {r : ℕ} : Decidable (qualifies r) := by unfold qualifies; infer_instance

def branches : List Line :=
  [⟨9,0⟩,⟨3,1⟩,⟨9,2⟩,⟨9,3⟩,⟨9,5⟩,⟨27,6⟩,⟨27,8⟩,⟨81,15⟩,⟨27,17⟩,
   ⟨27,24⟩,⟨81,26⟩,⟨81,42⟩,⟨243,69⟩,⟨81,80⟩,⟨243,134⟩,⟨243,215⟩,⟨243,231⟩]

def inside (r : ℕ) (a : Line) := decide (a.stride ∣ 243 ∧ r%a.stride=a.start)

theorem cover :
    ∀ r ∈ List.range 729, qualifies r ∨ branches.any (inside (r%243))=true := by
  decide +kernel

theorem locate (miss : ¬qualifies (t%729)) : ∃ a ∈ branches, ∃ q, t=a.value q := by
  have see := (cover (t%729) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))).resolve_left miss
  rw [Nat.mod_mod_of_dvd _ (by decide : 243 ∣ 729)] at see
  obtain ⟨a,mem,ok⟩ := List.any_eq_true.mp see
  obtain ⟨dv,rem⟩ := of_decide_eq_true ok
  rw [Nat.mod_mod_of_dvd _ dv] at rem
  exact ⟨a,mem,t/a.stride,by rw [Line.value,←rem,Nat.div_add_mod]⟩

def along (l a : Line) : Line := ⟨l.stride*a.stride,l.value a.start⟩
theorem read_along (l a : Line) (q : ℕ) :
    (along l a).value q = l.value (a.value q) := by
  unfold along Line.value; dsimp; ring

def accept (a _x : Line) (_j : ℕ) := decide (a.stride=729 ∧ qualifies a.start ∧ a.start < 729)
def checkBranch (a : Line) :=
  Allowance.tree accept 56 a (along source a) (along cut19 a) 20 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
set_option Elab.async false in
theorem checked_branches (i : Fin 17) :
    checkBranch (branches[i.val]'(show i.val < 17 from i.isLt))=true := by
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem necessary (yes : Side.By t 12 19) : qualifies (t%729) := by
  by_contra miss
  obtain ⟨a,mem,q,rfl⟩ := locate miss
  obtain ⟨p,lt,mark,visit⟩ := yes
  rw [at_last,(nineteen _).1,(nineteen _).2] at visit
  obtain ⟨j,hit,pay⟩ := visit
  rw [show Side.home (a.value q)=source.value (a.value q) by
    unfold Side.home source Line.value; dsimp; omega, ←read_along] at lt
  rw [←read_along] at hit
  have cert : checkBranch a=true := by
    obtain ⟨i,lo,h⟩ := List.mem_iff_getElem.mp mem
    rw [←h]; exact checked_branches ⟨i,lo⟩
  obtain ⟨⟨line,_,v,ok,row,_⟩,_⟩ := tree_ok cert lt mark hit pay
  obtain ⟨stride,tag,low⟩ := of_decide_eq_true ok
  rw [←row,Line.value,stride,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt low] at miss
  exact miss tag

end CollatzMarks.Full158
