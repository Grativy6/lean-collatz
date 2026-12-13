import CollatzMarks.FirstCheckpoint.Height

/-! Each line represents all nonnegative high parts q. A test
which fails to preserve parity or an inverse residue reports false. -/
namespace CollatzMarks.FirstCheckpoint
open Route

variable {l x : Line} {q : ℕ}

def twice (x : Line) : Line := ⟨2*x.stride,2*x.start⟩
def parent (x : Line) : Line := ⟨x.stride/3,x.start/3⟩
def step (x : Line) : Line :=
  if x.start%2=0 then ⟨x.stride/2,x.start/2⟩ else ⟨3*x.stride,3*x.start+1⟩

def below (l x : Line) : Bool := l.start≤x.start && l.stride≤x.stride
def divides (m : ℕ) (x : Line) : Bool := x.stride%m==0 && x.start%m==0

theorem read_twice (x : Line) (q : ℕ) : (twice x).value q=2*x.value q := by
  unfold twice Line.value;dsimp;ring

theorem flag {m : ℕ} (fixed : x.stride%m=0) (q : ℕ) : x.value q%m=x.start%m := by
  have div := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero fixed) q
  rw [Line.value,Nat.add_mod,Nat.mod_eq_zero_of_dvd div,Nat.zero_add,Nat.mod_mod]

theorem read_parent (fixed : x.stride%3=0) (q : ℕ) :
    (parent x).value q=x.value q/3 := by
  have h : x.stride/3*3=x.stride := by omega
  have eq : x.stride*q=x.stride/3*q*3 := by rw [Nat.mul_right_comm,h]
  unfold parent Line.value
  dsimp;omega

theorem read_step (fixed : x.stride%2=0) (q : ℕ) :
    (step x).value q=collatzStep (x.value q) := by
  unfold step
  simp only [collatzStep,Nat.even_iff,flag fixed]
  split
  · have h : x.stride/2*2=x.stride := by omega
    have eq : x.stride*q=x.stride/2*q*2 := by rw [Nat.mul_right_comm,h]
    simp only [Line.value];omega
  simp only [Line.value];ring

theorem read_le (ok : below l x=true) (q : ℕ) : l.value q≤x.value q := by
  simp only [below,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact Nat.add_le_add (Nat.mul_le_mul_right _ ok.2) ok.1

theorem read_div {m : ℕ} (ok : divides m x=true) (q : ℕ) : x.value q%m=0 := by
  simp only [divides,Bool.and_eq_true,beq_iff_eq] at ok
  exact (flag ok.1 q).trans ok.2

/-- A smaller checkpoint 12u+5 visits 9u+4 after three steps.
The marked search can therefore ignore other residues at its root. -/
def accepts (mark : Bool) (p : ℕ) : Prop := mark=true → p%9=4

def root (mark : Bool) (l x : Line) : Bool :=
  below l x || (mark && ((x.stride%9==0 && x.start%9!=4) ||
    (x.stride%3==0 && x.start%3!=1)))

def Safe (mark : Bool) (l x : Line) (H : ℕ) : Prop :=
  ∀ q p, p<l.value q → accepts mark p → ∀ j≤H, (collatzStep^[j]) p≠x.value q

theorem root_ok {mark : Bool} (ok : root mark l x=true) (p : ℕ) (bound : p<l.value q)
    (yes : accepts mark p) : p≠x.value q := by
  intro same
  simp only [root,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
  rcases ok with high|⟨m,⟨div,ne⟩|⟨div,ne⟩⟩
  · exact bound.not_ge (same.symm ▸ read_le high q)
  · exact ne ((flag div q).symm.trans (same ▸ yes m))
  have := yes m
  have := flag div q
  omega

/-- Too high to be reached by any allowed sender in the remaining steps. -/
def tall (l x : Line) (d : ℕ) : Bool :=
  3^(d+1)*l.start < 2^d*(x.start+1) && 3^(d+1)*l.stride ≤ 2^d*x.stride

theorem tall_ok {d : ℕ} (ok : tall l x d=true) (mark : Bool) :
    Safe mark l x (2*d+2) := by
  intro q p small _ j cap hit
  have hi := (height cap p).trans (Nat.mul_le_mul_left _ (show p+1≤l.value q from small))
  rw [hit] at hi
  simp only [tall,Bool.and_eq_true,decide_eq_true_eq] at ok
  have large : 3^(d+1)*l.value q < 2^d*(x.value q+1) := by
    unfold Line.value
    rw [Nat.add_assoc,Nat.mul_add (2^_), Nat.mul_add (3^_),←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q ok.2) ok.1
  exact large.not_ge hi

end CollatzMarks.FirstCheckpoint
