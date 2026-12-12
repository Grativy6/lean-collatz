import CollatzMarks.HistoryPrice.Gate

/-! Two-point certificates. Equality of the branch index on the two
endpoints supplies an affine rule for the entire progression. -/
namespace CollatzMarks.Cluster.Repeated
open private peel_pow from CollatzMarks.Origin

def line (x y t : ℕ) := x+(y-x)*t

theorem line_le {x y a b : ℕ} (t : ℕ) (one : x≤a) (slope : y-x≤b-a) :
    line x y t ≤ line a b t := Nat.add_le_add one (Nat.mul_le_mul_right t slope)

theorem line_lt {x y a b : ℕ} (t : ℕ) (one : x<a) (slope : y-x≤b-a) :
    line x y t < line a b t := Nat.add_lt_add_of_lt_of_le one (Nat.mul_le_mul_right t slope)

private theorem scaling {a b x y u v c : ℕ} (low : x≤y) (_pos : 0<a) (pos' : 0<b)
    (e : a*x+c=b*u) (f : a*y+c=b*v) (t : ℕ) :
    u≤v ∧ a*line x y t+c=b*line u v t := by
  have d : a*(y-x)=b*(v-u) := by rw [Nat.mul_sub,Nat.mul_sub];omega
  refine ⟨Nat.le_of_mul_le_mul_left (by have := Nat.mul_le_mul_left a low;omega) pos',?_⟩
  rw [line,line,Nat.mul_add,Nat.mul_add,←Nat.mul_assoc a (y-x),d,←Nat.mul_assoc b (v-u)]
  omega

theorem step {x y : ℕ} (low : x≤y) (same : index x=index y) (t : ℕ) :
    jump x≤jump y ∧ jump (line x y t)=line (jump x) (jump y) t ∧ index (line x y t)=index x := by
  obtain ⟨u,a,b⟩ := (ticket x (jump x) (index x)).mp ⟨rfl,rfl⟩
  obtain ⟨v,c,d⟩ := (ticket y (jump y) (index x)).mp ⟨rfl,same.symm⟩
  obtain ⟨le,orig⟩ := scaling low (by decide : 0<1) (Nat.two_pow_pos (index x/2)) (u:=u) (v:=v) (c:=1)
    (by simpa only [one_mul] using b) (by simpa only [one_mul] using d) t
  have rise := Nat.mul_le_mul_left (3^(index x/2+index x%2)) le
  have past : jump x≤jump y := by omega
  have result := scaling past (by decide : 0<4) (by positivity) a c t
  exact ⟨past,(ticket ..).mpr ⟨_,result.2,by simpa only [one_mul] using orig⟩⟩

def aligned : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | k+1,x,y => index x==index y && aligned k (jump x) (jump y)

theorem path {x y k : ℕ} (low : x≤y) (same : aligned k x y=true) (t : ℕ) :
    arrival k x≤arrival k y ∧ arrival k (line x y t)=line (arrival k x) (arrival k y) t ∧
      delay k (line x y t)=delay k x := by
  induction k generalizing x y with
  | zero => exact ⟨low,rfl,rfl⟩
  | succ k ih =>
    rw [aligned,Bool.and_eq_true,beq_iff_eq] at same
    obtain ⟨le,j,i⟩ := step low same.1 t
    have go := ih le same.2
    simp only [arrival,Function.iterate_succ_apply,delay,i,j,go.2.2]
    exact ⟨go.1,go.2.1,trivial⟩

def compatible (x y : ℕ) := rank x=rank y ∧ core x%3=core y%3
instance (x y) : Decidable (compatible x y) := by unfold compatible;infer_instance

theorem core_line {x y : ℕ} (low : x≤y) (ok : compatible x y) (t : ℕ) :
    rank (line x y t)=rank x ∧ core (line x y t)=line (core x) (core y) t := by
  have a := (factors x).1
  have b := (factors y).1
  rw [←ok.1] at b
  obtain ⟨le,go⟩ := scaling low (by decide) (by positivity) a b t
  have div : 3∣core y-core x := by have := ok.2;omega
  have nz : line (core x) (core y) t%3≠0 := by
    have scaled := dvd_mul_of_dvd_left div t
    have := (factors x).2
    unfold line
    omega
  rw [rank,core,go,peel_pow nz]
  exact ⟨rfl,rfl⟩

theorem least_line {x y : ℕ} (low : x≤y) (ok : compatible x y) (t : ℕ) :
    least x≤least y ∧ least (line x y t)=line (least x) (least y) t := by
  obtain ⟨a,b⟩ := core_line low ok t
  have c := formula x
  have d := formula y
  rw [←ok.1] at d
  have f := formula (line x y t)
  rw [a,b] at f
  have le : core x ≤ core y := by
    have h := (factors y).1
    rw [←ok.1] at h
    exact Nat.le_of_mul_le_mul_left (by have := (factors x).1;omega) (show 0<3^rank x by positivity)
  have more := Nat.mul_le_mul_left (2^(rank x-1)) le
  have g := scaling (by omega : least x≤least y) (by decide : 0<1) (Nat.two_pow_pos (rank x-1))
    (u:=core x) (v:=core y) (c:=1) (by simpa using c) (by simpa using d) t
  exact ⟨by omega,by have h := g.2;rw [one_mul] at h;omega⟩

end CollatzMarks.Cluster.Repeated
