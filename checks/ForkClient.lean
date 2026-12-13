import CollatzMarks.FiveExit.Read

/-! Exercise the full statements on concrete starts and across the row. -/
namespace ForkClient
open CollatzMarks Beyond FiveExit.Fork

def labels (k : ℕ) := ((List.range 16).filter fun m => (FiveExit.Fork.schedule k m).isSome)

theorem bins :
    labels 10=[2,3,6,10,11,14] ∧ labels 11=[2,6,10,14] ∧
    labels 12=[14] ∧ labels 13=[14] ∧ labels 14=[14] ∧
    ∀ k≥15, labels k=[] := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,?_⟩
  intro k hi
  simp [labels,FiveExit.Fork.schedule,show ¬k≤11 by omega,show k≠10 by omega,show ¬k≤14 by omega]

theorem fastest :
    let n := 10263389785114790071111801353268783
    (∀ i, Clear n 0 i ↔ i<184) ∧ Shortest n 14 3 ∧
    ∀ i≤184, n≤(collatzStep^[i]) n := by
  let n := 10263389785114790071111801353268783
  have l : Label 14 15 (2048*14+453) n := by unfold Label n;decide +kernel
  obtain ⟨x,walk,code⟩ := (label_iff (by decide : (2048*14+453)%2=1) (by decide : 0<15)).mp l
  change x%32768=29125 at code
  have atExit : Track n 14 (x/2048) := by
    rw [Track,show 2048*(x/2048)+453=x by omega]
    exact walk
  exact two_clocks atExit (by decide) (by decide) (by omega) (d:=0) (by decide +kernel)

theorem sharp_width (z B : ℕ) (positive : 0<z) :
    ∃ n>B, ∃ y>B, ∃ m v, Track n 14 m ∧ Track y 14 v ∧
      n ≡ y [MOD 2^112] ∧ n%3^6=1 ∧ y%3^6=1 ∧ Meet n z ∧ Meet y z ∧
      ¬Clear n 6 184 ∧ Clear y 6 184 :=
  sharp (k:=14) (d:=6) (a:=1) positive (by decide) (by decide) (by decide) B

#print axioms CollatzMarks.FiveExit.Fork.through
#print axioms CollatzMarks.FiveExit.Fork.log_budget
#print axioms CollatzMarks.FiveExit.Fork.least
#print axioms CollatzMarks.FiveExit.Fork.sharp
#print axioms CollatzMarks.FiveExit.Fork.edge
#print axioms ForkClient.fastest

end ForkClient
