import CollatzMarks.Returns.Screening
import CollatzMarks.Returns.Checkpoint

/-! One smaller checkpoint works on the whole two-sender family. -/
namespace CollatzMarks.NineReturns

open private sound advance from CollatzMarks.Returns.Checkpoint

def point (w : ℕ) := 8*w+5
def joint (z : ℕ) := 3*point (arrival z)+1

private theorem ends (z : ℕ) :
    ((collatzStep^[133]) (startH z)=2*joint z ∧
      ∀ i ≤ 133, (collatzStep^[i]) (startH z) ≠ joint z) ∧
    ((collatzStep^[133]) (startL z)=point (arrival z) ∧
      ∀ i ≤ 133, (collatzStep^[i]) (startL z) ≠ joint z) := by
  have j : joint z=24*3^52*z+214833426474187819775176 := by
    unfold joint point arrival liftIndex
    ring
  have p : point (arrival z)=8*3^52*z+71611142158062606591725 := by
    unfold point arrival liftIndex
    ring
  rw [j,p,show 2*(24*3^52*z+214833426474187819775176)=
      48*3^52*z+429666852948375639550352 by ring]
  simp only [startH,startL,←Nat.mul_assoc,Nat.add_comm 45010621221571219563230641151,
    Nat.add_comm 45010621221571219563230329855]
  exact ⟨sound (by decide +kernel) z,sound (by decide +kernel) z⟩

theorem step (z : ℕ) :
    point (arrival z)%12=5 ∧ point (arrival z)<startL z ∧ startL z<startH z ∧
    (collatzStep^[134]) (startH z)=joint z ∧
    (collatzStep^[134]) (startL z)=joint z := by
  obtain ⟨⟨a,_⟩,b,_⟩ := ends z
  have mod : point (arrival z)%12=5 := by norm_num [point,arrival];omega
  refine ⟨mod,?_,?_,?_,?_⟩
  · norm_num [point,arrival,liftIndex,startL]
    omega
  · have := (readings z).2.2.2.1
    omega
  · rw [Function.iterate_succ_apply',a,collatzStep,if_pos (Nat.even_iff.mpr (by omega))]
    omega
  · rw [Function.iterate_succ_apply',b,collatzStep,if_neg (by rw [Nat.even_iff];omega),joint]

/-- The two clocks here start at two different original numbers.
The common endpoint is absent from both strict prefixes. -/
theorem square (z i j : ℕ) (hi : i ≤ 134) (hj : j ≤ 134) :
    (collatzStep^[i]) (startH z)=(collatzStep^[j]) (startL z) ↔ i=134 ∧ j=134 := by
  obtain ⟨⟨a,ax⟩,b,bx⟩ := ends z
  obtain ⟨_,_,_,left,right⟩ := step z
  constructor
  · intro hit
    rcases lt_trichotomy i j with lt|rfl|gt
    · have e := advance (d:=134-j) hit
      rw [Nat.sub_add_cancel hj,right] at e
      exact False.elim (ax _ (by omega) e)
    · by_cases eq : i=134
      · exact ⟨eq,eq⟩
      have e := advance (d:=133-i) hit
      rw [Nat.sub_add_cancel (by omega : i≤133),a,b,joint] at e
      omega
    · have e := advance (d:=134-i) hit
      rw [Nat.sub_add_cancel hi,left] at e
      exact False.elim (bx _ (by omega) e.symm)
  · rintro ⟨rfl,rfl⟩
    exact left.trans right.symm

/-- No information about the hidden sender is needed for this answer. -/
theorem answer {z q : ℕ} (path : Trip z q) :
    let p := point (arrival z)
    p%12=5 ∧ p<Exit.start q ∧ (collatzStep^[134]) (Exit.start q)=collatzStep p := by
  obtain ⟨mod,lt,sm,a,b⟩ := step z
  obtain ⟨x,y,_⟩ := origins z
  have next : collatzStep (point (arrival z))=joint z := by
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega),joint]
  dsimp only
  rw [next]
  rcases (pair ..).mp path with rfl|rfl
  · rw [x]
    exact ⟨mod,lt.trans sm,a⟩
  · rw [y]
    exact ⟨mod,lt,b⟩

theorem settled {z q : ℕ} (path : Trip z q) :
    Thin.Resolved (Exit.start q) ∧ RunPair.Settled (Exit.start q) := by
  obtain ⟨mod,lt,matchStep⟩ := answer path
  have hit : Meet (Exit.start q) (point (arrival z)) := by
    refine ⟨134,1,?_⟩
    rw [Function.iterate_one]
    exact matchStep
  exact ⟨.inr ⟨_,lt,mod,hit⟩,.inr ⟨_,lt,by omega,hit⟩⟩


end CollatzMarks.NineReturns
