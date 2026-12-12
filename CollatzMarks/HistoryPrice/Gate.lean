import CollatzMarks.HistoryPrice.Layers
import CollatzMarks.Cluster.Unit

/-! The minimum among one AND two levels can be read without
enumerating the fibre. Only one intermediate can improve the answer. -/
namespace CollatzMarks.Cluster.Repeated

theorem active {x y : ℕ} (e : jump x=y) (small : x<y) : y%9=2 := by
  by_contra no
  have cap : rank y≤1 := by
    by_contra! high
    have div : 9 ∣ 4*y+1 := by
      rw [(factors y).1]
      exact (pow_dvd_pow 3 high).trans (dvd_mul_right _ _)
    omega
  have time : index x≤2 := (bound (n:=x) ⟨e,rfl⟩).trans (by omega)
  obtain ⟨u,a,b⟩ := (ticket x y (index x)).mp ⟨e,rfl⟩
  generalize index x=t at a b time
  interval_cases t <;> norm_num at a b <;> omega

private theorem recover_succ {y w : ℕ} (h : jump y=w) :
    y+1=2^(index y/2)*(3^remaining w (index y)*core w) := by
  have s : source w (index y)=y := by rw [←h];exact back y
  exact (congrArg (·+1) s.symm).trans (source_succ w _)

theorem middle_slot {y w : ℕ} (h : jump y=w) (a : y%9=2) :
    index y=2*rank w-3 ∨ index y=2*rank w-2 := by
  have eq := recover_succ h
  have cap : index y≤2*rank w := bound ⟨h,rfl⟩
  have one : remaining w (index y)=1 := by
    by_cases z : remaining w (index y)=0
    · rw [z,pow_zero,one_mul] at eq
      have div : 3 ∣ 2^(index y/2)*core w := by rw [←eq];omega
      have d := (((by decide : Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left div)
      exact False.elim ((factors w).2 (Nat.mod_eq_zero_of_dvd d))
    by_contra bad
    have div : 9 ∣ y+1 := by
      rw [eq]
      exact dvd_mul_of_dvd_right ((pow_dvd_pow 3
        (by omega : 2≤remaining w (index y))).trans (dvd_mul_right _ _)) _
    omega
  unfold remaining at one
  omega

def partner (w : ℕ) := source w (2*rank w-2)
theorem partner_eq {w : ℕ} (high : 2≤rank w) : partner w=2*second w+1 := by
  have a := second_formula high
  have b := source_succ w (2*rank w-2)
  rw [show (2*rank w-2)/2=rank w-2+1 by omega,
    show remaining w (2*rank w-2)=1 by unfold remaining;omega,pow_one,pow_succ',
    Nat.mul_assoc] at b
  unfold partner
  omega

theorem unique_high {x y w : ℕ} (a : jump x=w) (b : jump y=w)
    (hx : x%9=2) (hy : y%9=2) : x=y := by
  have cases' {n : ℕ} (go : jump n=w) (mod9 : n%9=2) : n=second w ∨ n=partner w := by
    have s : n=source w (index n) := by rw [←go,back]
    rcases middle_slot go mod9 with z|z
    · left;rw [s,z];rfl
    right;rw [s,z];rfl
  have law : partner w=second w ∨ partner w=2*second w+1 := by
    by_cases ge : 2≤rank w
    · exact .inr (partner_eq ge)
    left
    rw [partner,second,show 2*rank w-2=2*rank w-3 by omega]
  have := cases' a hx
  have other := cases' b hy
  omega

/-- Fall back to 4w when neither slot has a predecessor below itself. -/
def gate (w : ℕ) :=
  if second w%9=2 then second w else if partner w%9=2 then partner w else 4*w

theorem high_eq {y w : ℕ} (h : jump y=w) (r : y%9=2) : gate w=y := by
  have a := (next_clock w).1
  have b : jump (partner w)=w := (round_trip (Nat.sub_le (2*rank w) 2)).1
  have s : source w (index y)=y := by rw [←h,back]
  unfold gate
  split_ifs with l k
  · exact unique_high a h l r
  · exact unique_high b h k r
  rcases middle_slot h r with z|z <;> rw [z] at s
  · exact False.elim (l (by rw [second,s,r]))
  exact False.elim (k (by rw [partner,s,r]))

theorem gate_ok {w : ℕ} (hw : w%3≠0) : jump (gate w)=w ∧ gate w%3≠0 := by
  unfold gate
  split_ifs
  · exact ⟨(next_clock w).1,by omega⟩
  · exact ⟨(round_trip (Nat.sub_le (2*rank w) 2)).1,by omega⟩
  exact ⟨((at_zero ..).mpr rfl).1,by omega⟩

theorem unit_best {w : ℕ} (hw : w%3≠0) : best w%3≠0 :=
  (best_unit (n:=4*w) ((at_zero ..).mpr rfl).1 (by omega)).1

theorem forward {n : ℕ} (u : n%3≠0) : jump n%3≠0 := by
  intro no
  have := forced (by omega : jump n%3≠2) (rfl : jump n=jump n)
  omega

def pick (w : ℕ) := min (best w) (best (gate w))

def near (x w : ℕ) := jump x=w ∨ jump (jump x)=w

theorem minimum {w : ℕ} (hw : w%3≠0) :
    near (pick w) w ∧ pick w%3≠0 ∧
    ∀ x, near x w → x%3≠0 → pick w≤x := by
  obtain ⟨lifted,unit⟩ := gate_ok hw
  have witness : near (pick w) w ∧ pick w%3≠0 := by
    rcases le_total (best w) (best (gate w)) with l|l
    · rw [pick,min_eq_left l]
      exact ⟨.inl (best_jump _),unit_best hw⟩
    rw [pick,min_eq_right l]
    exact ⟨.inr (by rw [best_jump,lifted]),unit_best unit⟩
  refine ⟨witness.1,witness.2,?_⟩
  rintro x (e|e) u
  · exact (min_le_left _ _).trans (best_unit e u).2
  by_cases drop : x<jump x
  · have jumpGate := high_eq e (active rfl drop)
    rw [pick,jumpGate]
    exact (min_le_right _ _).trans (best_unit rfl u).2
  exact (min_le_left _ _).trans ((best_unit e (forward u)).2.trans (by omega))

end CollatzMarks.Cluster.Repeated
