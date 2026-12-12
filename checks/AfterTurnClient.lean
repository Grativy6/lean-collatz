import CollatzMarks

/-! These examples are computed from actual starts. The negative
result for the third start quantifies over every smaller integer. -/
namespace AfterTurnClient
open CollatzMarks CollatzMarks.AfterTurn CollatzMarks.PairMap
open CollatzMarks.SixReturns
open private time_sound from CollatzMarks.Returns.SixReturns

def a : ℕ := 1290985411254651
def b : ℕ := 5661237296642427
def c : ℕ := 15215807595088251

theorem witness :
    (collatzStep^[34]) 41311533160148839=6783775489910795008 ∧
    (collatzStep^[26]) 34856606103875583=6783775489910795008 ∧
    (collatzStep^[42]) 41311533160148839=26499123007464043 := by decide +kernel

theorem first : Clear 41311533160148839 33 42 ∧ Paid a 12 26 ∧
    Cluster.FirstDrop 41311533160148839 42 :=
  paid_early (v:=a) (by unfold highLabel a;decide +kernel) (by decide +kernel)

theorem only_sender {p i j : ℕ} (small : p<41311533160148839)
    (li : i≤34) (lj : j≤42)
    (seen : (collatzStep^[i]) 41311533160148839=(collatzStep^[j]) p) :
    i=34 ∧ 26≤j ∧ p=34856606103875583 ∧ p%3=0 := by
  have high := (high_shape (v:=a) (by unfold highLabel a;decide +kernel)).1
  obtain ⟨_,t,price,eq⟩ := AfterTurn.only (by decide) high (by decide +kernel : 3^((42+1)/2)∣a)
    small li lj seen
  exact ⟨t,price,eq,by rw [eq];decide +kernel⟩

theorem outside : ¬Paid b 12 42 ∧ Clear 486905843042824039 51 42 :=
  ⟨no_middle (by unfold middleLabel b;decide +kernel) (by decide +kernel),
    low_late (v:=c) (by unfold lowLabel c;decide +kernel) (by decide +kernel)⟩

theorem readings : start a%2^17=77671 ∧ start c%2^17=77671 ∧
    start a%2^18=208743 ∧ start b%2^18=208743 ∧ start c%2^18=77671 ∧
    start a%2^19=208743 ∧ start b%2^19=470887 ∧
    start a%3^21=7 ∧ start b%3^21=7 ∧ start c%3^21=7 := by decide +kernel

theorem first_nine (v h : ℕ) :
    Box (2*start v) (2*start v+1) h ↔ 9≤h := (pair v).clocks (by decide) h

set_option maxRecDepth 16000 in
theorem arrivals : FirstOne (start a) 350 ∧ FirstOne (start b) 678 ∧ FirstOne (start c) 620 := by
  exact ⟨time_sound (by decide +kernel),time_sound (by decide +kernel),time_sound (by decide +kernel)⟩

#print axioms first
#print axioms only_sender
#print axioms outside
#print axioms first_nine
#print axioms readings
#print axioms arrivals
end AfterTurnClient
