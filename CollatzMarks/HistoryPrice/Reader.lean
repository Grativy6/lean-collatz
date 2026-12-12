import CollatzMarks.HistoryPrice.Digits

/-! An executable reader for the exact price decision. No trajectory
simulation or unbounded inverse enumeration is needed. -/
namespace CollatzMarks.Receiver
open Wide

def row (n : ℕ) (i j : Fin 6) :=
  let a := n/(shape i).stride
  let mid := Origin.decode ((shape i).start a)
  let b := (mid.getD (0,0)).1/(shape j).stride
  let s := (mid.getD (0,0)).2
  n=(shape i).old a ∧ mid=some ((shape j).old b,s) ∧
    probe ((shape j).start b) (cutoff i j-s)

instance (n : ℕ) (i j : Fin 6) : Decidable (row n i j) := by
  unfold row
  dsimp only
  infer_instance

def test (n : ℕ) := decide (∃ j, row n 0 j ∨ row n 3 j)

private theorem reset (i : Fin 6) (a : ℕ) : (shape i).old a / (shape i).stride=a := by
  have h : (shape i).base<(shape i).stride := by fin_cases i <;> decide
  rw [Shape.old,Nat.mul_add_div (by omega),Nat.div_eq_of_lt h,Nat.add_zero]

private theorem row_sound {n i j} (r : row n i j) : wins n := by
  unfold row at r
  dsimp only at r
  obtain ⟨src,h,cap⟩ := r
  exact ⟨i,j,_,_,_,⟨src,(Origin.exact_source ..).mp h⟩,cap⟩

theorem test_iff {n : ℕ} (ok : Clean n) : test n=true ↔ wins n := by
  rw [test,decide_eq_true_eq]
  constructor
  · rintro ⟨j,h|h⟩
    · exact row_sound h
    · exact row_sound h
  · rintro ⟨i,j,a,b,s,⟨rfl,m⟩,cap⟩
    have good : row ((shape i).old a) i j := by
      unfold row
      dsimp only
      rw [reset,Origin.unique m]
      simp only [Option.getD_some,reset]
      exact ⟨trivial,trivial,cap⟩
    rcases (last_letter ok m).1 with rfl|rfl
    · exact ⟨j,.inl good⟩
    · exact ⟨j,.inr good⟩

/-- Add a whole period after reducing so that the representative
respects the same large-input hypotheses as the original. -/
def period : ℕ := 8*3^22

def canonical (n : ℕ) := n%period+period

def answer (n : ℕ) := test (canonical n)

theorem canonical_iff {n : ℕ} (ok : Clean n) : answer n=true ↔ wins n := by
  have same : canonical n ≡ n [MOD 8*3^22] := by
    change (n%period+period)%period=n%period
    rw [Nat.add_mod_right,Nat.mod_mod]
  have low : canonical n%6561=n%6561 := same.of_dvd (by decide)
  have eligible : Clean (canonical n) := by
    obtain ⟨⟨a,b,c,d,e,f⟩,g,_⟩ := ok
    have len : 4478976<period := by decide
    have big : period≤canonical n := Nat.le_add_left _ _
    refine ⟨?_,by omega,by omega⟩
    unfold Clear
    rw [←Nat.mod_mod_of_dvd (canonical n) (by decide : 27∣6561),
      ←Nat.mod_mod_of_dvd (canonical n) (by decide : 243∣6561),
      ←Nat.mod_mod_of_dvd (canonical n) (by decide : 2187∣6561),low]
    simp only [Nat.mod_mod_of_dvd n (by decide : 27∣6561),Nat.mod_mod_of_dvd n (by decide : 243∣6561),
      Nat.mod_mod_of_dvd n (by decide : 2187∣6561)]
    exact ⟨a,b,c,d,e,f⟩
  exact (test_iff eligible).trans (periodic eligible ok same)

theorem fast {q d : ℕ} (h : Cluster.retained d q) :
    answer (Exit.start q)=true ↔ Gain q :=
  (canonical_iff (clean (Cluster.both h).2.1.1)).trans (decision h).symm

theorem works (t : ℕ) : answer (TwoEarlier.start t)=true := by
  have ok := (TwoEarlier.previous t 0 (by simp [Guards.read])).1
  have eq : Exit.start (TwoEarlier.exitQ t)=TwoEarlier.start t := by
    simp [Exit.start,Origin.unique (TwoEarlier.source t)]
  rw [←eq,fast ok,Gain,eq]
  exact TwoEarlier.cheaper t

theorem remaining (depth : ℕ → ℕ) : CollatzTarget ↔
    ∀ q, Cluster.retained (depth q) q → answer (Exit.start q)=false →
      ∃ k, Cluster.Repeated.pick ((Cluster.jump^[k]) (27*q+20)) < Exit.start q := by
  rw [TwoEarlier.revised depth (fun _ => 2)]
  apply forall_congr'
  intro q
  rw [TwoEarlier.screened]
  constructor
  · intro f live no
    exact f ⟨live,(screened_iff (Cluster.both live).2.1.1).mpr
      (fun w => Bool.false_ne_true (no.symm.trans ((fast live).mpr ((decision live).mpr w))))⟩
  · rintro f ⟨live,stays⟩
    apply f live
    rw [Bool.eq_false_iff,ne_eq,fast live,Gain,stays]
    exact lt_irrefl _

end CollatzMarks.Receiver
