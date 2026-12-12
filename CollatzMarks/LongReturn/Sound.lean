import CollatzMarks.LongReturn.Table
import CollatzMarks.LongReturn.Route

/-! Only one further ternary digit is spent on each backward odd
move. A successful search on a residue gives a path on the full input. -/
namespace CollatzMarks.LongReturn

private def Can (m d x i a : ℕ) :=
  ∃ y j c, j≤d ∧ Route x y j c ∧ enough m (i+j) (a+c) y

private theorem stop {m d b i a x : ℕ} (pos : 0<x) (eq : x%3=b%3) (h : enough m i a b) :
    Can m d x i a := by
  refine ⟨x,0,0,Nat.zero_le _,Route.nil pos,?_⟩
  unfold enough at *
  omega

private theorem branch {d x b e : ℕ} (cost : 1≤e)
    (unit : 2^e*b%3=1)
    (eq : x ≡ b [MOD 3^(d+1+1)]) :
    let y := 2^e*x/3
    Route x y 1 e ∧ y ≡ 2^e*b/3 [MOD 3^(d+1)] := by
  have h := eq.mul_left (2^e)
  have hr : 2^e*x%3=2^e*b%3 :=
    h.of_dvd (pow_dvd_pow 3 (show 1≤d+1+1 by omega))
  have tx : 3*(2^e*x/3)+1=2^e*x := by omega
  have tb : 3*(2^e*b/3)+1=2^e*b := by omega
  dsimp only
  refine ⟨Route.one cost tx,?_⟩
  apply Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ)≠0)
  apply Nat.ModEq.add_right_cancel' 1
  rw [tx,tb,←pow_succ']
  exact h

theorem trial_sound {m d b i a x : ℕ} (pos : 0<x)
    (eq : x ≡ b [MOD 3^(d+1)]) (ok : trial m d b i a=true) :
    ∃ y j c, j≤d ∧ Route x y j c ∧ enough m (i+j) (a+c) y := by
  change Can m d x i a
  induction d generalizing b i a x with
  | zero =>
    rw [trial,decide_eq_true_eq] at ok
    exact stop pos eq ok
  | succ d ih =>
    have digit : x%3=b%3 := eq.of_dvd (pow_dvd_pow 3 (show 1≤d+1+1 by omega))
    rw [trial,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with done|⟨⟨_,good,_⟩,more⟩
    · exact stop pos digit done
    have grow {e : ℕ} (cost : 1≤e) (u : 2^e*b%3=1)
        (found : trial m d (2^e*b/3) (i+1) (a+e)=true) : Can m (d+1) x i a := by
      obtain ⟨r,lo⟩ := branch cost u eq
      obtain ⟨y,j,c,le,s,final⟩ := ih r.positive lo found
      exact ⟨y,1+j,e+c,by omega,r.append s,by rw [←Nat.add_assoc,←Nat.add_assoc a];exact final⟩
    dsimp only at more
    split at more
    · simp only [Bool.or_eq_true] at more
      rcases more with (go|go)|go <;> exact grow (by decide) (by norm_num;omega) go
    · simp only [Bool.or_eq_true] at more
      rcases more with (go|go)|go <;> exact grow (by decide) (by norm_num;omega) go

end CollatzMarks.LongReturn
