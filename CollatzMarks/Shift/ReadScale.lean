import CollatzMarks.Shift.Scale

/-! The columns of each scaled price are read from the target z. For
comparisons z+lo = 2^a n+hi we can instead tabulate the original n. -/
namespace CollatzMarks.ShiftPrice
open TernaryPrice Reverse

def test (a z : ℕ) : ℕ → Bool
  | 0 => false
  | r+1 => test a z r || branch (r+1) (halves (r+1)-a) z

private theorem range_iff (a z R : ℕ) :
    test a z R=true ↔ ∃ r, 0<r ∧ r≤R ∧ branch r (halves r-a) z=true := by
  induction R with
  | zero => simp [test]
  | succ R ih =>
    rw [test,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨r,pos,le,h⟩ | endpt)
      · exact ⟨r,pos,by omega,h⟩
      · exact ⟨R+1,by omega,le_rfl,endpt⟩
    rintro ⟨r,pos,le,h⟩
    rcases le.eq_or_lt with rfl|lt
    · exact .inr h
    · exact .inl ⟨r,pos,by omega,h⟩

theorem test_iff {a z R : ℕ} (odd : z%2=1) :
    test a z R=true ↔ Saves z a R := by
  rw [range_iff]
  constructor
  · rintro ⟨r,pos,cap,yes⟩
    obtain ⟨p,w,u,h,len,small⟩ := (branch_iff odd).mp yes
    have enough := List.length_le_sum_of_one_le _ h.cuts_positive
    have upper : 2^(w.sum+a)≤3^r :=
      (Nat.pow_le_pow_right (by decide) (show w.sum+a≤halves r by omega)).trans
        (Nat.pow_log_le_self 2 (Nat.pow_pos (by decide : 0<3)).ne')
    have parity : 3^r%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
    have even : 2 ∣ 2^(w.sum+a) := dvd_pow_self 2 (by omega)
    exact ⟨p,w,u,h,len.trans_le cap,by rw [len];omega⟩
  rintro ⟨p,w,u,h,len,up⟩
  have pos : 0<w.length := by
    by_contra! low
    rw [show w.length=0 by omega,pow_zero] at up
    have := Nat.two_pow_pos (w.sum+a)
    omega
  have le : w.sum+a≤halves w.length := Nat.le_log_of_pow_le (by decide) up.le
  exact ⟨_,pos,len,(branch_iff odd).mpr ⟨p,w,u,h,rfl,by omega⟩⟩

theorem test_congr {R y z : ℕ} (a : ℕ) (eq : y ≡ z [MOD 3^(R+1)]) :
    test a y R=test a z R := by
  induction R with
  | zero => rfl
  | succ R ih =>
    have prev := eq.of_dvd (pow_dvd_pow 3 (show R+1 ≤ R+1+1 by omega))
    rw [test,test,ih prev,branch_congr eq]

theorem read_reach {n z a F R K : ℕ} (band : Band n z a) (large : 3≤n)
    (floor : F<n) (gap : Gap F R) (cap : K≤R) :
    test a (z%3^(K+1)) K=true ↔ Reach n z K := by
  rw [test_congr a (Nat.mod_modEq z _),test_iff band.target,exact_iff band large floor gap cap]

/-- Solve for n modulo 3^(r+1) when z+lo=2^a n+hi and z has residue w. -/
def original (r a lo hi w : ℕ) :=
  let m := 3^(r+1)
  (((m+1)/2)^a * (w+lo+(m*hi-hi)))%m

private theorem original_iff {r w a lo hi n z : ℕ} (small : w<3^(r+1))
    (eq : z+lo=2^a*n+hi) :
    original r a lo hi w=n%3^(r+1) ↔ z%3^(r+1)=w := by
  let m := 3^(r+1)
  let v := w+lo+(m*hi-hi)
  let code := original r a lo hi w
  have pos : 0<m := Nat.pow_pos (by decide)
  have parity : m%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  have inv : 2*((m+1)/2) ≡ 1 [MOD m] := by
    rw [show 2*((m+1)/2)=1+m*1 by omega]
    exact Nat.add_mul_mod_self_left _ _ _
  have e := (inv.pow a).mul_right v
  rw [mul_pow,Nat.mul_assoc,one_pow,one_mul] at e
  have rate : 2^a*code ≡ v [MOD m] := ((Nat.mod_modEq _ _).mul_left _).trans e
  have align : v+hi ≡ w+lo [MOD m] := by
    rw [show v+hi=w+lo+m*hi by unfold v;rw [Nat.add_assoc,Nat.sub_add_cancel
      (Nat.le_mul_of_pos_left _ pos)]]
    exact Nat.add_mul_mod_self_left _ _ _
  have target : 2^a*code+hi ≡ w+lo [MOD m] := (rate.add_right hi).trans align
  constructor
  · intro h
    have congr : code ≡ n [MOD m] :=
      (Nat.mod_eq_of_lt (show code<m from Nat.mod_lt _ pos)).trans h
    have same := ((congr.symm.mul_left (2^a)).add_right hi).trans target
    rw [←eq] at same
    exact (show z%m=w%m from Nat.ModEq.add_right_cancel' _ same).trans (Nat.mod_eq_of_lt small)
  intro h
  have forward : z ≡ w [MOD m] := h.trans (Nat.mod_eq_of_lt small).symm
  have both := target.trans (forward.symm.add_right lo)
  rw [eq] at both
  have same := Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left (r+1)).pow_right a)
    (Nat.ModEq.add_right_cancel' _ both)
  exact (Nat.mod_eq_of_lt (show code<m from Nat.mod_lt _ pos)).symm.trans same

def raw (a lo hi r : ℕ) :=
  (columns r (halves r-a)).map (original r a lo hi)

private theorem raw_iff {a lo hi r n z : ℕ} (eq : z+lo=2^a*n+hi) :
    n%3^(r+1) ∈ raw a lo hi r ↔ branch r (halves r-a) z=true := by
  rw [raw,List.mem_map,←columns_iff]
  constructor
  · rintro ⟨w,mem,h⟩
    rwa [(original_iff (column_lt mem) eq).mp h]
  intro mem
  exact ⟨_,mem,(original_iff (column_lt mem) eq).mpr rfl⟩

def flags (a lo hi n : ℕ) : ℕ → Bool
  | 0 => false
  | r+1 => flags a lo hi n r || decide (n%3^(r+2) ∈ raw a lo hi (r+1))

theorem flags_eq {a lo hi n z : ℕ} (eq : z+lo=2^a*n+hi) (k : ℕ) :
    flags a lo hi n k=test a z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [flags,test,ih]
    exact congrArg (_ || ·) (Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,raw_iff eq]))

def newRows (a lo hi r : ℕ) :=
  ((raw a lo hi r).filter fun n ↦ decide (n%27 ∈ Guards.ternary) &&
    !(flags a lo hi n (r-1))).eraseDups

theorem flags_congr {R n m : ℕ} (a lo hi : ℕ) (eq : n ≡ m [MOD 3^(R+1)]) :
    flags a lo hi n R=flags a lo hi m R := by
  induction R with
  | zero => rfl
  | succ R ih =>
    have prev := eq.of_dvd (pow_dvd_pow 3 (show R+1 ≤ R+1+1 by omega))
    rw [flags,flags,ih prev,show n%3^(R+2)=m%3^(R+2) from eq]

/-- On admitted starts, append just the new columns for the next price.
Depth one is handled separately, since it knows fewer than three trits. -/
theorem extend {r n : ℕ} (enough : 1≤r) (ok : n%27 ∈ Guards.ternary) (a lo hi : ℕ) :
    flags a lo hi n (r+1)=true ↔
    flags a lo hi n r=true ∨ n%3^(r+2) ∈ newRows a lo hi (r+1) := by
  have known : n%3^(r+2)%27=n%27 :=
    Nat.mod_mod_of_dvd n (pow_dvd_pow 3 (show 3≤r+2 by omega))
  have same := (Nat.mod_modEq n (3^(r+2))).of_dvd
    (pow_dvd_pow 3 (show r+1 ≤ r+2 by omega))
  rw [flags,Bool.or_eq_true,decide_eq_true_eq,newRows,List.mem_eraseDups,
    List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,known,Nat.add_sub_cancel,
    flags_congr a lo hi same]
  cases flags a lo hi n r <;> simp [ok]

theorem exact_flags {n z a lo hi K : ℕ} (band : Band n z a)
    (eq : z+lo=2^a*n+hi) (big : 4478976<n) (cap : K≤7620) :
    Reach n z K ↔ flags a lo hi n K=true := by
  rw [flags_eq eq,exact_iff band (by omega) big gap_small cap,test_iff band.target]

end CollatzMarks.ShiftPrice
