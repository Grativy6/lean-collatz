import CollatzMarks.Ternary.TernaryReader

/-! Generate the possible residues backwards. Each predecessor residue z
yields one residue (3z+1)/2^a at the next ternary precision. The division
is modular, even when the ordinary integer 3z+1 would not divide by 2^a. -/
namespace CollatzMarks.TernaryPrice

private def extend (r a z : ℕ) :=
  let m := 3^(r+2)
  (((m+1)/2)^a*(3*z+1))%m

private theorem mul_extend (r a z : ℕ) :
    2^a*extend r a z ≡ 3*z+1 [MOD 3^(r+2)] := by
  let m := 3^(r+2)
  have odd : m%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  have inv : 2*((m+1)/2) ≡ 1 [MOD m] := by
    rw [show 2*((m+1)/2)=1+m*1 by omega]
    exact Nat.add_mul_mod_self_left _ _ _
  have e := ((inv.pow a).mul_right (3*z+1))
  rw [mul_pow,Nat.mul_assoc,one_pow,one_mul] at e
  exact ((Nat.mod_modEq _ _).mul_left _).trans e

private theorem turn {r z : ℕ} (bound : z<3^(r+1)) (y a : ℕ) :
    extend r a z=y%3^(r+2) ↔ (2^a*y)%3=1 ∧ (2^a*y/3)%3^(r+1)=z := by
  have recode : extend r a z=y%3^(r+2) ↔ 2^a*y ≡ 3*z+1 [MOD 3^(r+2)] := by
    constructor
    · intro eq
      have h := mul_extend r a z
      rw [eq] at h
      exact (((Nat.mod_modEq _ _).symm).mul_left _).trans h
    · intro eq
      have same := Nat.ModEq.cancel_left_of_coprime
        (((by decide : Nat.Coprime 3 2).pow_left (r+2)).pow_right a)
        ((mul_extend r a z).trans eq.symm)
      exact (Nat.mod_eq_of_lt (show extend r a z<3^(r+2) from
        Nat.mod_lt _ (Nat.pow_pos (by decide)))).symm.trans same
  rw [recode,pow_succ' 3 (r+1)]
  constructor
  · intro eq
    have h : (2^a*y)%3=(3*z+1)%3 := eq.of_dvd (dvd_mul_right _ _)
    refine ⟨by omega,?_⟩
    rw [← Nat.mod_mul_right_div_self,show (2^a*y)%(3*3^(r+1))=_ from eq,
      Nat.mod_eq_of_lt (by omega : 3*z+1<3*3^(r+1))]
    omega
  rintro ⟨unit,rem⟩
  have he : 2^a*y/3 ≡ z [MOD 3^(r+1)] := rem.trans (Nat.mod_eq_of_lt bound).symm
  have lift := (he.mul_left' 3).add_right 1
  rwa [show 3*(2^a*y/3)+1=2^a*y by omega] at lift

def columns : ℕ → ℕ → List ℕ
  | 0,_ => [1,2]
  | r+1,s => (List.range (s-r)).flatMap fun i =>
      (columns r (s-(i+1))).map (extend r (i+1))

theorem column_lt {y r s : ℕ} (mem : y ∈ columns r s) : y<3^(r+1) := by
  cases r with
  | zero =>
    simp only [columns,List.mem_cons,List.not_mem_nil,or_false] at mem
    omega
  | succ r =>
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem columns_iff (r s y : ℕ) :
    y%3^(r+1) ∈ columns r s ↔ branch r s y=true := by
  induction r generalizing s y with
  | zero =>
    simp only [columns,List.mem_cons,List.not_mem_nil,or_false,branch,decide_eq_true_eq]
    omega
  | succ r ih =>
    rw [columns,List.mem_flatMap,branch,List.any_eq_true]
    constructor
    · rintro ⟨i,hi,mem⟩
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp mem
      obtain ⟨lo,high⟩ := (turn (column_lt hz) y (i+1)).mp eq
      refine ⟨i,hi,?_⟩
      dsimp only
      rw [Bool.and_eq_true,decide_eq_true_eq,← ih,high]
      exact ⟨lo,hz⟩
    rintro ⟨i,hi,valid⟩
    dsimp only at valid
    rw [Bool.and_eq_true,decide_eq_true_eq,← ih] at valid
    exact ⟨i,hi,List.mem_map.mpr ⟨_,valid.2,
      (turn (column_lt valid.2) y (i+1)).mpr ⟨valid.1,rfl⟩⟩⟩

/-- Retain only first appearances. Different words can in principle
give the same residue, hence the count below uses distinct columns. -/
def fresh (r : ℕ) :=
  if r=0 then [] else ((columns r (halves r)).filter (fun z ↦ !(accepts z (r-1)))).eraseDups

theorem fresh_iff {n r : ℕ} (pos : 0<r) :
    n%3^(r+1) ∈ fresh r ↔ accepts n r=true ∧ accepts n (r-1)=false := by
  obtain ⟨s,rfl⟩ : ∃ s,r=s+1 := ⟨r-1,by omega⟩
  have eq := (Nat.mod_modEq n (3^(s+1+1))).of_dvd
    (pow_dvd_pow 3 (show s+1 ≤ s+1+1 by omega))
  rw [fresh,if_neg pos.ne',List.mem_eraseDups,List.mem_filter,columns_iff,
    Bool.not_eq_true',Nat.add_sub_cancel,accepts_congr (R:=s) eq,accepts,Bool.or_eq_true]
  exact ⟨fun h ↦ ⟨.inr h.1,h.2⟩,fun h ↦ ⟨h.1.resolve_left (by simp [h.2]),h.2⟩⟩

theorem price_iff {F R n r : ℕ} (odd : n%2=1) (large : F≤n) (gap : Gap F R)
    (pos : 0<r) (cap : r≤R) :
    Least n r ↔ n%3^(r+1) ∈ fresh r := by
  have ok (b : ℕ) (limit : b≤R) : accepts n b=true ↔ Direct n b := by
    rw [accepts_saving odd,saving_iff odd large (gap.shrink limit)]
  rw [fresh_iff pos,Bool.eq_false_iff,ne_eq,ok r cap,ok _ (by omega : r-1≤R)]
  constructor
  · exact fun h ↦ ⟨h.1,h.2 _ (by omega)⟩
  · rintro ⟨yes,no⟩
    refine ⟨yes,?_⟩
    rintro b h ⟨p,lt,u,j,hit,c⟩
    exact no ⟨p,lt,u,j,hit,by omega⟩

end CollatzMarks.TernaryPrice
