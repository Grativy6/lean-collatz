import CollatzMarks.Mirror.Witness

/-! The minima concern first meetings at a specified clock. Each
class has a lower bound. The affine subfamilies attain it, including
on arbitrarily large inputs after the older search has closed. -/
namespace CollatzMarks.Mirror
open Reverse ClockCheck

def param : Domain → ℕ → ℕ
  | .full, z => 2^15*3^41*z+754598411328707895244832
  | .kept, z => 2^15*3^51*z+66359834932919236379075885088

private theorem less {p q : Line} (low : p.a≤q.a ∧ p.b<q.b) (z : ℕ) : p.eval z<q.eval z :=
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right z low.1) low.2

private theorem residue_line {p : Line} {m r : ℕ} (test : p.a%m=0 ∧ p.b%m=r) (z : ℕ) :
    p.eval z%m=r := by
  rw [Line.eval,Nat.add_mod,Nat.mul_mod,test.1,zero_mul,Nat.zero_mod,zero_add,Nat.mod_mod,test.2]

theorem coord (f : Domain) (z : ℕ) : (original f).eval z=start (param f z) := by
  cases f <;> simp only [original,Line.eval,start,param] <;> ring

private theorem power (f : Domain) (z : ℕ) : 2^17∣raised (param f z)+1 := by
  have e : raised (param f z)+1=2^17*(match f with
      | .full => 3^49*z+151090093283924942038005
      | .kept => 3^59*z+13286953033291110531100979067) := by
    cases f <;> simp only [raised,param] <;> ring
  rw [e];exact dvd_mul_right _ _

theorem data (f : Domain) (z : ℕ) :
    let v := param f z
    (original f).eval z=start v ∧ 2^17∣raised v+1 ∧
    (marked f).eval z<(partner f).eval z ∧ (partner f).eval z<start v ∧
    (marked f).eval z%12=5 ∧ (partner f).eval z%12=11 := by
  dsimp only
  rw [←coord]
  exact ⟨rfl,power f z,less (by cases f <;> decide +kernel) z,less (by cases f <;> decide +kernel) z,
    residue_line (by cases f <;> decide +kernel) z,residue_line (by cases f <;> decide +kernel) z⟩

theorem residue (z : ℕ) : start (param .kept z)%6561=6193 := by
  rw [←coord];exact residue_line (by decide +kernel) z

/-- All eligible competitors have a cost at least c. The witness
at d ordinary steps has exactly that cost and is itself eligible. -/
def minimumAt (n p d c : ℕ) (allow : ℕ → Prop) :=
  p<n ∧ allow p ∧ fresh n p 51 d ∧ oddMoves p d=c ∧
    ∀ a j, a<n → allow a → fresh n a 51 j → c≤oddMoves a j

theorem sharp (f : Domain) (z : ℕ) :
    let n := (original f).eval z
    minimumAt n ((partner f).eval z) (clock f-5) (price f-2) (fun _ => True) ∧
    minimumAt n ((marked f).eval z) (clock f) (price f) (fun a => a%12=5) := by
  obtain ⟨eq,long,lt,sm,mark,_⟩ := data f z
  have lower (p j : ℕ) (low : p<(original f).eval z) (first : fresh ((original f).eval z) p 51 j) :
      price f-2≤oddMoves p j ∧ (p%12=5 → price f≤oddMoves p j) := by
    rw [eq] at low first
    cases f with
    | full => exact broad long low first
    | kept => exact screened long (by have := residue z;omega) low first
  obtain ⟨new,_,ct⟩ := witnessed f z
  obtain ⟨early,spend⟩ := shorter f z
  have bound := sm.trans_eq eq.symm
  exact ⟨⟨bound,trivial,early,spend,fun p j low _ fresh' => (lower p j low fresh').1⟩,
    ⟨lt.trans bound,mark,new,ct,fun p j low lane fresh' => (lower p j low fresh').2 lane⟩⟩

end CollatzMarks.Mirror
