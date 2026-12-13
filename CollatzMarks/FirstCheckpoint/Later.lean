import CollatzMarks.FirstCheckpoint.Positive
import CollatzMarks.FirstCheckpoint.Tables

/-! On the long progression, every earlier contact is already
visible at original time zero or one. -/
namespace CollatzMarks.FirstCheckpoint
open Route AfterTurn

def lane (u : ℕ) := source (3^7*u)
def label (u : ℕ) := 20708686956168 + 2^109*u

theorem as_origin (u : ℕ) : lane u=origin (label u) := by
  unfold lane source seed origin label;ring

theorem as_line (u : ℕ) : lane u=(family 7).value u := by
  unfold lane source family Line.value;dsimp;ring

theorem on_odd (u : ℕ) : lane (2*u+1)=(oddSide 7).value u := by
  unfold lane oddSide Line.value source;dsimp;ring

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

private theorem later_all :
    FirstCheckpoint.walk false (family 7) (family 7) 44 178 (step (family 7))=true := by decide +kernel
private theorem later_five :
    FirstCheckpoint.walk true (family 7) (bound (family 7)) 43 178 (step (family 7))=true := by decide +kernel
private theorem later_odd :
    FirstCheckpoint.walk true (oddSide 7) (bound (oddSide 7)) 43 179 (step (oddSide 7))=true := by decide +kernel

variable {J T u : ℕ}

theorem all_later (cap : J≤45) (no : Clear (lane u) 1 J) : Clear (lane u) 179 J := by
  rw [as_line] at no ⊢
  let n := family 7
  have even : n.stride%2=0 := by decide
  have cur : SafeAt false n (step n) u J := by
    intro p lt _ j le hit
    apply no p lt 1 le_rfl j (by simpa using le)
    rw [Function.iterate_one,hit,read_step even]
  intro p lt i li j lj h
  cases i with
  | zero => exact no p lt _ (by decide) j lj h
  | succ i =>
    obtain ⟨y,safe,_,eq⟩ := travel cur (by simpa using cap) (by simp) later_all i (by omega)
    apply safe p lt (by simp [accepts]) j (by simpa using lj)
    rw [Function.iterate_succ_apply,←read_step even] at h
    exact h.symm.trans (eq u)

private theorem through {n : Line} (res : n.start%4=3) (div : n.stride%4=0)
    (tested : first n (step n)=true)
    (later : FirstCheckpoint.walk true n (bound n) 43 T (step n)=true)
    (cap : J≤47) (no : MarkedClear (n.value u) 1 J) :
    MarkedClear (n.value u) (T+1) J := by
  have even : n.stride%2=0 := by omega
  have cur : SafeAt true (bound n) (step n) u J := by
    intro p lt yes j le hit
    obtain ⟨a,rfl⟩ : ∃ a, p=9*a+4 := ⟨p/9,by have := yes rfl;omega⟩
    have low : 12*a+5<n.value u := by
      have eq : n.stride*u=4*(n.stride/4*u) := by
        rw [←Nat.mul_assoc,show 4*(n.stride/4)=n.stride by omega]
      simp only [bound,Line.value,Nat.mul_assoc] at lt
      unfold Line.value;omega
    apply no _ low (by omega) 1 le_rfl (j+3) le
    rw [Function.iterate_one,Function.iterate_add_apply,show 12*a+5=4*(3*a+1)+1 by ring,
      three_steps_four_one,show 3*(3*a+1)+1=9*a+4 by ring,hit,read_step even]
  intro p lt resP i li j lj h
  cases i with
  | zero => exact no p lt resP _ (by decide) j lj h
  | succ i =>
    obtain ⟨y,safe,test,eq⟩ := travel cur (by simpa using cap) (fun _ => tested) later i (by omega)
    rw [Function.iterate_succ_apply,←read_step even] at h
    exact read_checkpoint res div safe (test rfl) lt resP lj (h.symm.trans (eq u))

theorem five_later (cap : J≤47) (no : MarkedClear (lane u) 1 J) :
    MarkedClear (lane u) 179 J := by
  rw [as_line] at no ⊢
  exact through (by decide) (by decide) (by decide +kernel) later_five cap no

theorem odd_later (cap : J≤47) (no : MarkedClear (lane (2*u+1)) 1 J) :
    MarkedClear (lane (2*u+1)) 180 J := by
  rw [on_odd] at no ⊢
  exact through (by decide) (by decide) (by decide +kernel) later_odd cap no

end CollatzMarks.FirstCheckpoint
