import CollatzMarks

/-! An independent client. These numerical examples use only the
six declared return families. The global condition stays explicit. -/
open CollatzMarks

theorem clocks_demo :
    Receiver.read 188025603 0 0=594253759 ∧
    Receiver.read 188025603 0 1=352150375 ∧
    Receiver.read 188025603 0 2=231607039 ∧
    Receiver.read 188025603 0 3=137248615 ∧
    SixReturns.back 5 188025603=[] := by decide +kernel

theorem known_pair :
    Cluster.jump 7=20 ∧ Cluster.jump 44=11 ∧ Cluster.jump 11=20 ∧
    (collatzStep^[1]) 7=(collatzStep^[1]) 44 ∧
    (collatzStep^[16]) 7=1 ∧ (collatzStep^[16]) 44=1 ∧
    (∀ t, 0<t → t<9 → ¬Cluster.Observed 7 t) := by
  have early := (Cluster.delayed (y:=7) (by decide)).2.2.2.2.2
  rw [show Cluster.index 7+2=9 by decide +kernel] at early
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide,
    by decide +kernel,by decide +kernel,early⟩

#print axioms clocks_demo
#print axioms known_pair
example : True := by
  fail_if_success have : CollatzTarget := Cluster.reduced_target
  fail_if_success have : CollatzTarget := Cluster.unbounded 1
  fail_if_success have : CollatzTarget := Receiver.terminal (fun _ => 23) (fun _ => 0)
  trivial
