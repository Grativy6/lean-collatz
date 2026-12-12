import CollatzMarks.Ternary.FirstTime

/-! A finite ternary reader. At budget r it inspects the r+1 low ternary
digits. It never bounds the number of even steps by assumption. -/
namespace CollatzMarks.TernaryPrice
open Reverse

/-- Reverse one cut at a time. Each remaining odd input requires at least
one halving, so a last mark a may be at most s-r when r other marks remain. -/
def branch : ℕ → ℕ → ℕ → Bool
  | 0, _, y => decide (y%3≠0)
  | r+1, s, y => (List.range (s-r)).any fun i =>
    let z := 2^(i+1)*y
    decide (z%3=1) && branch r (s-(i+1)) (z/3)

theorem branch_iff {r s y : ℕ} (odd : y%2=1) :
    branch r s y=true ↔
      ∃ p w, p%3≠0 ∧ History 3 p w y ∧ w.length=r ∧ w.sum≤s := by
  induction r generalizing s y with
  | zero =>
    rw [branch,decide_eq_true_eq]
    constructor
    · intro unit
      exact ⟨y,[],unit,.nil odd,rfl,Nat.zero_le _⟩
    rintro ⟨p,w,unit,h,len,_⟩
    rw [List.length_eq_zero_iff.mp len] at h
    cases h
    exact unit
  | succ r ih =>
    rw [branch,List.any_eq_true]
    constructor
    · rintro ⟨i,hi,keep⟩
      rw [List.mem_range] at hi
      dsimp only at keep
      rw [Bool.and_eq_true,decide_eq_true_eq] at keep
      obtain ⟨rem,rest⟩ := keep
      let z := 2^(i+1)*y/3
      have hz : 3*z+1=2^(i+1)*y := by unfold z;omega
      have even : 2 ∣ 2^(i+1)*y := (dvd_pow_self 2 (by omega : i+1≠0)).trans (dvd_mul_right _ _)
      have ho : z%2=1 := by omega
      obtain ⟨p,w,u,h,len,cap⟩ := (ih ho).mp rest
      have one : History 3 z [i+1] y := .cons ho (by omega) hz (.nil odd)
      exact ⟨p,w++[i+1],u,h.append one,by simp [len],by simp; omega⟩
    rintro ⟨p,w,u,h,len,cap⟩
    induction w using List.reverseRecOn with
    | nil => simp at len
    | append_singleton w a _ =>
      obtain ⟨x,pre,post⟩ := history_append_iff.mp h
      have e : 3*x+1=2^a*y := by cases post with | cons _ _ cut t => cases t; exact cut
      have pos := post.cuts_positive a (by simp)
      have lower := List.length_le_sum_of_one_le _ pre.cuts_positive
      simp only [List.length_append,List.length_cons,List.length_nil,List.sum_append,
        List.sum_cons,List.sum_nil,Nat.add_zero] at len cap
      refine ⟨a-1,List.mem_range.mpr (by omega),?_⟩
      dsimp only
      rw [Bool.and_eq_true,decide_eq_true_eq,Nat.sub_add_cancel pos,←e,
        show (3*x+1)/3=x by omega]
      exact ⟨by omega,(ih pre.end_odd).mpr ⟨p,w,u,pre,by omega,by omega⟩⟩

/-- The extra digit records whether the recovered source is a unit. -/
theorem branch_congr {r y z : ℕ} (eq : y ≡ z [MOD 3^(r+1)]) (s : ℕ) :
    branch r s y=branch r s z := by
  induction r generalizing y z s with
  | zero =>
    have same : y%3=z%3 := eq
    rw [branch,branch,same]
  | succ r ih =>
    rw [branch,branch]
    apply List.any_congr rfl
    intro i
    have whole := eq.mul_left (2^(i+1))
    rw [pow_succ' 3 (r+1)] at whole
    have low : (2^(i+1)*y)%3=(2^(i+1)*z)%3 := whole.of_dvd (dvd_mul_right _ _)
    have tail : 2^(i+1)*y/3 ≡ 2^(i+1)*z/3 [MOD 3^(r+1)] := by
      unfold Nat.ModEq
      rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self]
      exact congrArg (·/3) whole
    dsimp only
    rw [low,ih tail]

def accepts (y : ℕ) : ℕ → Bool
  | 0 => false
  | r+1 => accepts y r || branch (r+1) (halves (r+1)) y

private theorem range_iff (y R : ℕ) :
    accepts y R=true ↔ ∃ r, 0<r ∧ r≤R ∧ branch r (halves r) y=true := by
  induction R with
  | zero => simp [accepts]
  | succ R ih =>
    rw [accepts,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨r,hr,le,hit⟩|last)
      · exact ⟨r,hr,by omega,hit⟩
      · exact ⟨R+1,by omega,le_rfl,last⟩
    rintro ⟨r,pos,le,h⟩
    rcases le.eq_or_lt with rfl|lt
    · exact .inr h
    · exact .inl ⟨r,pos,by omega,h⟩

theorem accepts_congr {R x y : ℕ} (eq : x ≡ y [MOD 3^(R+1)]) :
    accepts x R=accepts y R := by
  induction R with
  | zero => rfl
  | succ R ih =>
    have prev := eq.of_dvd (pow_dvd_pow 3 (show R+1≤R+1+1 by omega))
    rw [accepts,accepts,ih prev,branch_congr eq]

theorem accepts_saving {n R : ℕ} (odd : n%2=1) :
    accepts n R=true ↔ Saving n R := by
  rw [range_iff]
  constructor
  · rintro ⟨r,pos,cap,yes⟩
    obtain ⟨p,w,u,h,len,low⟩ := (branch_iff odd).mp yes
    have upper : 2^w.sum≤3^r :=
      (Nat.pow_le_pow_right (by decide) low).trans (Nat.pow_log_le_self 2
        (Nat.pow_pos (by decide : 0<3)).ne')
    have parity : 3^r%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
    have two : 2 ∣ 2^w.sum := dvd_pow_self 2 (by
      have := List.length_le_sum_of_one_le _ h.cuts_positive
      omega)
    exact ⟨p,w,u,h,len.trans_le cap,by rw [len];omega⟩
  rintro ⟨p,w,u,h,len,up⟩
  have pos : 0<w.length := by
    by_contra! no
    rw [List.length_eq_zero_iff.mp (show w.length=0 by omega)] at up
    exact (by decide : ¬ (2:ℕ)^0<3^0) up
  exact ⟨_,pos,len,(branch_iff odd).mpr ⟨p,w,u,h,rfl,Nat.le_log_of_pow_le (by decide) up.le⟩⟩

theorem Gap.shrink {F R K : ℕ} (gap : Gap F R) (le : K≤R) : Gap F K :=
  fun _ _ pos cap ↦ gap _ _ pos (cap.trans le)

/-- Only the retained remainder is required. In particular zero or even
remainders are legitimate inputs to the code, despite n itself being odd. -/
theorem decide_direct {n F R K : ℕ} (odd : n%2=1) (big : F≤n) (gap : Gap F R)
    (cap : K≤R) :
    accepts (n%3^(K+1)) K=true ↔ Direct n K := by
  rw [accepts_congr (Nat.mod_modEq n _),accepts_saving odd,saving_iff odd big (gap.shrink cap)]

theorem excludes_failure {n K : ℕ} (fail : LeastUnitFailure n) :
    accepts (n%3^(K+1)) K=false := by
  rw [accepts_congr (Nat.mod_modEq n _),Bool.eq_false_iff]
  intro yes
  have odd : n%2=1 := by have := fail.mod_four;omega
  obtain ⟨p,small,unit,j,hit,_⟩ := ((accepts_saving odd).mp yes).direct
  exact fail.no_meeting small unit ⟨0,j,hit.symm⟩

end CollatzMarks.TernaryPrice
