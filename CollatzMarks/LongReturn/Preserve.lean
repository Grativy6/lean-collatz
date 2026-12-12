import CollatzMarks.LongReturn.Family

/-! Keep any finite binary and ternary reading of a supplied input.
The actual original is allowed to move to a larger number. -/
namespace CollatzMarks.LongReturn
open Mirror

def stepV (r b d : ℕ) := stride (max r b) (prefixLen (r+d)+d)

private theorem offset {v v' b d : ℕ} (dv : 2^b*3^d∣v') :
    v+v' ≡ v [MOD 2^b*3^d] := by
  simpa using (Nat.modEq_zero_iff_dvd.mpr dv).add_left v

private theorem advance_eq (v e d u : ℕ) :
    advance v e (3^d*u) ≡ v [MOD 2^e*3^(d+8)] := by
  apply offset
  exact ⟨u,by rw [pow_add];ring⟩

private theorem up (v e d u : ℕ) : start v≤start (advance v e (3^d*u)) := by
  unfold advance start;omega

/-- No finite number of matching binary and ternary digits rules out
a fresh meeting at a given rise. The extra d trits have a cost. -/
theorem preserve {v r : ℕ} (pos : 0<r) (rise : 2^r∣raised v+1) (b d B : ℕ) :
    ∃ w p a, B<start w ∧ 2*a≤5*(r+d+16)+3 ∧
      ∀ j, let x := w+stepV r b d*j
           x ≡ v [MOD 2^b*3^(d+8)] ∧ 2^r∣raised x+1 ∧
           Return x r (r+d) (p+3*2^(prefixLen (r+d)+(a+(max r b-r+4))+2)*j)
             (duration (r+d) a) := by
  let e := max r b
  have le : r≤e := le_max_left ..
  let u := 4^(10*(r+d)+133)+B+1
  let y := advance v e (3^d*u)
  have big : u≤start y := by
    have scale := Nat.le_mul_of_pos_left u (by positivity : 0<2^e*3^8*3^d)
    rw [Nat.mul_assoc (2^e*3^8)] at scale
    unfold start y advance;omega
  have high : 4^(10*(r+d)+133)≤start y :=
    ((Nat.le_add_right _ B).trans (Nat.le_succ _)).trans big
  have prior : B<start y := (Nat.succ_le_succ (Nat.le_add_left ..)).trans big
  have shift : 2^r∣raised y+1 := shift_length rise le _
  obtain ⟨t,p,a,paid,entry⟩ := extend pos shift e d le high
  refine ⟨advance y e (3^d*t),p,a,prior.trans_le (up ..),paid,?_⟩
  intro j
  let k := t+3^(prefixLen (r+d)+2)*j
  have eq : advance y e (3^d*t)+stepV r b d*j=advance y e (3^d*k) := by
    unfold advance stepV stride e k
    rw [pow_add 3 (prefixLen (r+d)+d) 10,pow_add 3 (prefixLen (r+d)) d,
        pow_add 3 (prefixLen (r+d)) 2]
    ring
  dsimp only
  rw [eq]
  have result := (advance_eq y e d k).trans (advance_eq v e d u)
  exact ⟨result.of_dvd (Nat.mul_dvd_mul (pow_dvd_pow 2 (le_max_right ..)) (dvd_refl _)),
    shift_length shift le _,entry j⟩

theorem same_start {a b m : ℕ} (h : a ≡ b [MOD m]) :
    start a ≡ start b [MOD m] := (h.mul_left 4096).add_right 3175

end CollatzMarks.LongReturn
