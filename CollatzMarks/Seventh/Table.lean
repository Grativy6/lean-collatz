import CollatzMarks.Seventh.Seventh

/-! By seven, a single binary row selects the inverse tests.
They read only the twelve low trits of q in n = 5 + 12q. -/
namespace CollatzMarks.Seventh
open MovingCut Across LocalFloor
variable {n q : ℕ}

def branches : Rules → Tree
  | [] => .none
  | (b,c)::more => (search (20-b) b 0 (2^b*5+c)).join (branches more)

theorem branches_iff (rs : Rules) (small : ∀ p ∈ rs, p.1≤20) (q : ℕ) :
    (branches rs).read q=true ↔ Enter (5+12*q) rs := by
  induction rs with
  | nil => simp [branches,Tree.read,Enter]
  | cons p rest ih =>
    rcases p with ⟨b,c⟩
    have le : b≤20 := small (b,c) List.mem_cons_self
    rw [branches,Tree.both,Bool.or_eq_true,sound (show b+(20-b)=20 by omega) (by decide : 0≤12),
      ih (fun p h => small p (List.mem_cons_of_mem _ h)),
      show value b (2^b*5+c) q=2^b*(5+12*q)+c by unfold value;ring]
    simp [Enter]

inductive Arm where
  | a | b | c | d | quiet
deriving DecidableEq,BEq,Repr

def arm (b : ℕ) : Arm :=
  if b%32=1 then .a else if b%128=125 then .b else
  if b%2048=2037 then .c else if b%16=9 then .d else .quiet

def extra : Arm → Tree
  | .a => branches one
  | .b => Fifth.extra5.join (branches other)
  | .c => branches narrow
  | .d => Fifth.extra6
  | .quiet => .none

def earlier : Arm → Tree
  | .b | .c => bothTree
  | _ => Fourth.unionTree

def seen (k : Arm) := (earlier k).join (extra k)

theorem seven (ok : key n ∈ live) :
    By n 7 ↔ By n 4 ∨
      (n%32=1 ∧ Enter n one) ∨ (n%128=125 ∧ (Fifth.FifthTest n ∨ Enter n other)) ∨
      (n%2048=2037 ∧ Enter n narrow) ∨ (n%16=9 ∧ Fifth.SixthTest n) := by
  have mark := marked ok
  have no17 : n%128≠17 := by
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 128∣2048)] using
      ((LocalFloor.read _).mp ok).1.1.1
  have shape := Fifth.rows ok
  have step := Fifth.sixth mark shape
  rcases shape with a|a|a
  · rw [start1 mark a,step,Fifth.start1 mark a]
    simp only [no17,show n%128≠125 by omega,show n%2048≠2037 by omega,false_and,false_or]
    exact or_assoc.trans (or_congr Iff.rfl (or_comm ..))
  · rw [start125 mark a,step,Fifth.at13 mark (by omega) (by omega)]
    simp only [a,show n%32≠1 by omega,show n%2048≠2037 by omega,show n%16≠9 by omega,
      true_and,false_and,false_or,or_false,or_assoc]
  rw [start2037 mark a,step,Fifth.at5 mark (by omega)]
  simp only [a,show n%32≠1 by omega,show n%128≠125 by omega,show n%16≠9 by omega,
    true_and,false_and,false_or,or_false]

theorem arm_first (h : n%8=1) :
    arm n=.a ∨ arm n=.d ∨ arm n=.quiet := by
  unfold arm
  split_ifs <;> first | omega | simp

theorem arm_other (h : n%128=125) : arm n=.b := by
  unfold arm;rw [if_neg (by omega : n%32≠1),if_pos h]

theorem arm_narrow (h : n%2048=2037) : arm n=.c := by
  unfold arm;rw [if_neg (by omega : n%32≠1),if_neg (by omega : n%128≠125),if_pos h]

theorem old_answer (ok : key (5+12*q) ∈ live) :
    (earlier (arm (5+12*q))).read q=true ↔ By (5+12*q) 4 := by
  have mark : (5+12*q)%12=5 := by omega
  rcases Fifth.rows ok with a|a|a
  · have eq : earlier (arm (5+12*q))=Fourth.unionTree := by
      rcases arm_first a with h|h|h <;> rw [h] <;> rfl
    rw [eq];exact Fourth.union_iff q a
  · rw [arm_other a]
    have old := stop_iff q
    rw [if_pos (by omega)] at old
    rw [Fourth.even_cut mark (by omega),or_iff_left (by omega : (5+12*q)%96≠77)]
    exact old
  rw [arm_narrow a]
  have old := stop_iff q
  rw [if_pos (by omega)] at old
  rw [Fourth.even_cut mark (by omega),or_iff_left (by omega : (5+12*q)%96≠77)]
  exact old

private theorem choose (a b c d : Prop) (test : Arm → Prop)
    (ha : test .a ↔ a) (hb : test .b ↔ b) (hc : test .c ↔ c)
    (hd : test .d ↔ d) (off : ¬test .quiet) :
    test (arm n) ↔ (n%32=1 ∧ a) ∨ (n%128=125 ∧ b) ∨
      (n%2048=2037 ∧ c) ∨ (n%16=9 ∧ d) := by
  unfold arm
  by_cases a1 : n%32=1
  · simp [a1,ha,show n%128≠125 by omega,show n%2048≠2037 by omega,show n%16≠9 by omega]
  by_cases a2 : n%128=125
  · simp [a1,a2,hb,show n%2048≠2037 by omega,show n%16≠9 by omega]
  by_cases a3 : n%2048=2037
  · simp [a1,a2,a3,hc,show n%16≠9 by omega]
  by_cases a4 : n%16=9
  · simp [a1,a2,a3,a4,hd]
  simp [a1,a2,a3,a4,off]

theorem table (ok : key (5+12*q) ∈ live) :
    (seen (arm (5+12*q))).read q=true ↔ By (5+12*q) 7 := by
  rw [seen,Tree.both,Bool.or_eq_true,old_answer ok,seven ok]
  apply or_congr Iff.rfl
  apply choose _ _ _ _ (fun v => (extra v).read q=true)
  · exact branches_iff one (by decide) q
  · rw [extra,Tree.both,Bool.or_eq_true,Fifth.new5,branches_iff other (by decide)]
  · exact branches_iff narrow (by decide) q
  · exact Fifth.new6 q
  exact Bool.false_ne_true

end CollatzMarks.Seventh
