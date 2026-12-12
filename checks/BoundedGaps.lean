import CollatzMarks.PairMap.Runs

/-! A separate client of the block construction. A set which hits
every sufficiently late window of one fixed length intersects every
positive component. The progression corollary gives the ordinary-step
form of K. M. Monks, Theorem 1.1 (2006). -/
namespace BoundedGaps
open CollatzMarks CollatzMarks.PairMap CollatzMarks.SixReturns CollatzMarks.Reverse

def Covers (S : ℕ → Prop) := ∃ B H : ℕ, ∀ n>H, ∃ k≤B, S (n+k)

variable {S : ℕ → Prop}

/-- The block can start in S. The checkpoint still serves every member. -/
theorem through (cover : Covers S) {z : ℕ} (pos : 0<z) (L D floor : ℕ) :
    ∃ n p, floor<n ∧ S n ∧ p%12=5 ∧ D*p<n ∧ Meet p z ∧
      ∀ k≤L, Meet (n+k) p := by
  obtain ⟨B,H,choose⟩ := cover
  obtain ⟨n,p,_,large,mark,small,same,all⟩ :=
    component_blocks pos 0 0 0 (B+L+1) D (floor+H)
  obtain ⟨a,le,ok⟩ := choose n (by omega)
  refine ⟨n+a,p,by omega,ok,mark,by omega,same,fun k hk => ?_⟩
  rw [Nat.add_assoc]
  exact all _ (by omega)

theorem sufficient (cover : Covers S) {z : ℕ} (pos : 0<z) (floor : ℕ) :
    ∃ n>floor, S n ∧ Meet n z := by
  obtain ⟨n,p,large,ok,_,_,same,all⟩ := through cover pos 0 1 floor
  exact ⟨n,large,ok,(all 0 le_rfl).trans same⟩

/-- Even the starts of first-hit plateaux of every required length can
be selected from S. This does not assert that all members of S converge. -/
theorem same_time (cover : Covers S) (L floor : ℕ) :
    ∃ n t o : ℕ, floor<n ∧ S n ∧ ∀ k≤L, FirstOne (n+k) t ∧ oddMoves (n+k) t=o := by
  obtain ⟨B,H,choose⟩ := cover
  obtain ⟨n,t,o,large,_,all⟩ := runs 0 0 0 (B+L) (floor+H)
  obtain ⟨a,le,ok⟩ := choose n (by omega)
  refine ⟨n+a,t,o,by omega,ok,fun k hk => ?_⟩
  rw [Nat.add_assoc]
  exact all _ (by omega)

theorem progressions {m : ℕ} (step : 0<m) (r : ℕ) :
    Covers (fun n => ∃ q, n=r+m*q) := by
  refine ⟨m,r,fun n big => ?_⟩
  have := Nat.mod_add_div (n-r) m
  have lt := Nat.mod_lt (n-r) step
  exact ⟨m-((n-r)%m),by omega,(n-r)/m+1,by rw [Nat.mul_succ];omega⟩

theorem monks {m z : ℕ} (step : 0<m) (pos : 0<z) (r B : ℕ) :
    ∃ q>B, Meet (r+m*q) z := by
  obtain ⟨n,large,⟨q,rfl⟩,hit⟩ := sufficient (progressions step r) pos (r+m*B)
  exact ⟨q,lt_of_not_ge (fun le => large.not_ge (Nat.add_le_add_left
    (Nat.mul_le_mul_left m le) r)),hit⟩

theorem any_residue {m : ℕ} (step : 0<m) (r L floor : ℕ) :
    ∃ q t o : ℕ, floor<r+m*q ∧
      ∀ k≤L, FirstOne (r+m*q+k) t ∧ oddMoves (r+m*q+k) t=o := by
  obtain ⟨n,t,o,large,⟨q,rfl⟩,all⟩ := same_time (progressions step r) L floor
  exact ⟨q,t,o,large,all⟩

/-- Once a common progression is available, its base line can be
placed in any positive component, keeping an arbitrary address. -/
theorem simultaneous {A m z : ℕ} (base : 0<A) (step : 0<m) (pos : 0<z)
    (x r floor : ℕ) (lines : List (ℕ × ℕ)) (fit : ∀ l ∈ lines, Compatible l.1 A) :
    ∃ q>floor, Meet (A*(r+m*q)+x) z ∧
      ∃ i : ℕ, ∀ l ∈ lines, ∃ j : ℕ, (collatzStep^[i]) (A*(r+m*q)+x) =
        (collatzStep^[j]) (l.1*(r+m*q)+l.2) := by
  obtain ⟨a,h,i,go⟩ := together base x r step lines fit
  obtain ⟨t,big,yes⟩ := monks (Nat.mul_pos base (Nat.mul_pos step (Nat.two_pow_pos h)))
    pos (A*(r+m*a)+x) floor
  have lt : floor<a+2^h*t := by have := Nat.le_mul_of_pos_left t (Nat.two_pow_pos h);omega
  refine ⟨a+2^h*t,lt,?_,i,?_⟩
  · convert yes using 1
    ring
  intro l mem
  obtain ⟨j,hit⟩ := go l mem
  exact ⟨j,hit t⟩

#print axioms simultaneous
#print axioms through
#print axioms sufficient
#print axioms same_time
#print axioms monks
#print axioms any_residue

end BoundedGaps
