import CollatzMarks.Mirror.Status

/-! A short inverse test before the final 48 odd moves. The
initial state is either a unit or the image of a checkpoint after its two-cut. -/
namespace CollatzMarks.Mirror.At53
open Reverse

def Accept (mark : Bool) (c : ℕ) : Prop := if mark then c=4 else c%3≠0
instance (mark : Bool) (c : ℕ) : Decidable (Accept mark c) := by
  unfold Accept;split <;> infer_instance

def Pre (mark : Bool) (f k x : ℕ) := ∃ y i, Accept mark (y%9) ∧ i≤f ∧ (collatzStep^[i]) y=x ∧ oddMoves y i=k

def test (mark : Bool) : ℕ → ℕ → ℕ → Bool
  | 0,k,x => k==0 && decide (Accept mark (x%9))
  | f+1,k,x =>
    if f+2<2*k then false else
      (k==0 && decide (Accept mark (x%9))) || test mark f k (2*x) ||
        (k != 0 && x%6==4 && test mark f (k-1) (x/3))

/-- Equivalence with a search over all prefix lengths through f. -/
theorem correct (mark : Bool) (f k x : ℕ) : test mark f k x=true ↔ Pre mark f k x := by
  induction f generalizing k x with
  | zero =>
    simp only [test,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Pre]
    constructor
    · rintro ⟨rfl,ok⟩
      exact ⟨x,0,ok,le_rfl,rfl,rfl⟩
    rintro ⟨y,i,res,bound,go,paid⟩
    rw [show i=0 by omega,Function.iterate_zero_apply] at go
    rw [show i=0 by omega,oddMoves] at paid
    exact ⟨paid.symm,go ▸ res⟩
  | succ f ih =>
    rw [test]
    split
    · rename_i no
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨y,i,res,le,_,ct⟩
      have := spacing y i
      omega
    simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq,ih]
    constructor
    · rintro ((⟨rfl,res⟩|⟨y,i,res,le,go,ct⟩)|⟨⟨nz,mod⟩,y,i,res,le,go,ct⟩)
      · exact ⟨x,0,res,by omega,rfl,rfl⟩
      · refine ⟨y,i+1,res,by omega,?_,?_⟩
        · rw [Function.iterate_succ_apply',go];simp [collatzStep]
        rw [oddMoves,go,oddUpdate,if_pos (by omega)]
        omega
      refine ⟨y,i+1,res,by omega,?_,?_⟩
      · rw [Function.iterate_succ_apply',go,collatzStep,if_neg (by rw [Nat.even_iff];omega)]
        omega
      rw [oddMoves,go,oddUpdate,if_neg (by omega)]
      omega
    rintro ⟨y,i,res,le,go,ct⟩
    cases i with
    | zero => exact .inl (.inl ⟨ct.symm,by simpa using go ▸ res⟩)
    | succ i =>
      rw [Function.iterate_succ_apply',collatzStep] at go
      rw [oddMoves,oddUpdate] at ct
      split at go
      · rename_i e
        rw [Nat.even_iff] at e
        rw [if_pos e] at ct
        exact .inl (.inr ⟨y,i,res,by omega,by omega,by omega⟩)
      rename_i ne
      rw [Nat.even_iff] at ne
      rw [if_neg ne] at ct
      exact .inr ⟨⟨by omega,by omega⟩,y,i,res,by omega,by omega,by omega⟩

/-- The initial test reads two ternary digits for the checkpoint
or one to exclude multiples of three. Each reversed odd move needs one more. -/
def digits (mark : Bool) : ℕ := if mark then 2 else 1

private theorem same_initial (mark : Bool) {k x y : ℕ}
    (same : x ≡ y [MOD 2*3^(k+digits mark)]) :
    decide (Accept mark (x%9))=decide (Accept mark (y%9)) := by
  cases mark
  · have three : x%3=y%3 := same.of_dvd ((pow_dvd_pow 3 (by omega : 1≤k+1)).trans (dvd_mul_left ..))
    have eq : Accept false (x%9) ↔ Accept false (y%9) := by
      change x%9%3≠0 ↔ y%9%3≠0
      rw [Nat.mod_mod_of_dvd _ (by decide : 3∣9),Nat.mod_mod_of_dvd _ (by decide : 3∣9),three]
    exact decide_eq_decide.mpr eq
  have nine : x%9=y%9 := same.of_dvd ((pow_dvd_pow 3 (by omega : 2≤k+2)).trans (dvd_mul_left ..))
  rw [nine]

theorem stable (mark : Bool) (f k : ℕ) {x y : ℕ} (same : x ≡ y [MOD 2*3^(k+digits mark)]) :
    test mark f k x=test mark f k y := by
  induction f generalizing k x y with
  | zero =>
    have nine := same_initial mark same
    rw [test,test,nine]
  | succ f ih =>
    have nine := same_initial mark same
    have six : x%6=y%6 := same.of_dvd (Nat.mul_dvd_mul (dvd_refl 2)
      (pow_dvd_pow 3 (by cases mark <;> simp [digits] : 1≤k+digits mark)))
    rw [test,test,nine,six,ih k (same.mul_left 2)]
    cases k with
    | zero => simp
    | succ k =>
      by_cases ok : y%6=4
      · have hx : x=3*(x/3)+1 := by omega
        have hy : y=3*(y/3)+1 := by omega
        have div : x/3 ≡ y/3 [MOD 2*3^(k+digits mark)] := by
          apply Nat.ModEq.mul_left_cancel' (by decide : 3≠0)
          apply Nat.ModEq.add_right_cancel' 1
          rw [←hx,←hy,Nat.mul_left_comm,←pow_succ',show k+digits mark+1=k+1+digits mark by omega]
          exact same
        rw [Nat.add_sub_cancel,ih k div]
      rw [show (y%6==4)=false from beq_eq_false_iff_ne.mpr ok]
      simp

end CollatzMarks.Mirror.At53
