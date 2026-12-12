import CollatzMarks.Cluster.Inverse

/-! The smallest source is the unique input at the second-longest
clock when there is a choice. Compress every step by this minimum. -/
namespace CollatzMarks.Cluster

def slot (w : ℕ) := 2*rank w-1
def least (w : ℕ) := source w (slot w)

theorem chosen (w : ℕ) : jump (least w)=w ∧ index (least w)=slot w :=
  round_trip (Nat.sub_le _ _)

theorem formula (w : ℕ) : least w+1=2^(rank w-1)*core w := by
  rw [least,source_succ,show slot w/2=rank w-1 by unfold slot;omega,
    show remaining w (slot w)=0 by unfold remaining slot;omega,pow_zero,one_mul]

/-- Compare every possible sender directly, even if it is not
itself the least representative of its orbit. -/
theorem lower {n w : ℕ} (eq : jump n=w) : least w≤n := by
  have cap := bound (n:=n) ⟨eq,rfl⟩
  have exactN : n+1=2^(index n/2)*(3^remaining w (index n)*core w) := by
    conv => lhs;rw [←back n]
    rw [eq,source_succ]
  apply Nat.le_of_succ_le_succ
  change least w+1≤n+1
  rw [formula,exactN,←Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ 2^(index n/2+remaining w (index n)) :=
      Nat.pow_le_pow_right (by decide) (by unfold remaining;omega)
    _ ≤ _ := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

theorem minimum_iff {w n : ℕ} (e : jump n=w) :
    n=least w ↔ index n=2*rank w-1 := by
  constructor
  · rintro rfl
    exact (chosen _).2
  · intro t
    exact unique (e.trans (chosen w).1.symm) (t.trans (chosen w).2.symm)

theorem zero : jump 0=0 := small.1

theorem least_pos {w : ℕ} (hw : 0<w) : 0<least w := by
  by_contra! no
  have h := (chosen w).1
  rw [show least w=0 by omega,zero] at h
  omega

def reduce (n : ℕ) := least (jump n)

theorem smaller (n : ℕ) : reduce n ≤ n := lower rfl

theorem preserve (n : ℕ) : jump (reduce n)=jump n := (chosen _).1

theorem twice (n : ℕ) : reduce (reduce n)=reduce n := by
  unfold reduce
  rw [(chosen _).1]

theorem meet {x y : ℕ} (eq : jump x=jump y) : Meet x y :=
  ⟨_,_,(clock x).trans (eq.trans (clock y).symm)⟩

theorem criterion (n : ℕ) : ReachesOne (reduce n) ↔ ReachesOne n :=
  (meet (preserve n)).reachesOne_iff

theorem rep_iff (x y : ℕ) : reduce x=reduce y ↔ jump x=jump y :=
  ⟨fun h => (preserve _).symm.trans ((congrArg jump h).trans (preserve _)),
    congrArg least⟩

/-- Move once, then retain just the smallest source of the next jump. -/
def nextRep (x : ℕ) := reduce (jump x)

theorem commute (k x : ℕ) :
    (nextRep^[k]) (reduce x)=reduce ((jump^[k]) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,nextRep,preserve]

theorem reaches_one (n : ℕ) : ReachesOne n ↔ ∃ k, (nextRep^[k]) (reduce n)=1 := by
  rw [target]
  constructor
  · rintro ⟨k,hit⟩
    exact ⟨k,by rw [commute,hit];decide +kernel⟩
  · rintro ⟨k,hit⟩
    rw [commute] at hit
    refine ⟨k+1,?_⟩
    rw [Function.iterate_succ_apply',←preserve,hit,small.2.1]

theorem reduced_target : CollatzTarget ↔
    ∀ n : ℕ, 0<n → reduce n=n → ∃ k, (nextRep^[k]) n=1 := by
  constructor
  · intro all n pos e
    rw [←e]
    exact (reaches_one n).mp (all n pos)
  · intro check n pos
    exact (reaches_one n).mpr (check _ (least_pos (positive pos)) (twice n))

end CollatzMarks.Cluster
