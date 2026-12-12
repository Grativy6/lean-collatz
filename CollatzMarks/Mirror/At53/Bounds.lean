import CollatzMarks.Mirror.At53.Entries


/-! Ordinary clock bounds for marked entries on the unrestricted line.
The lower height estimate comes from the 75-move trial. -/
namespace CollatzMarks.Mirror.At53
open Reverse Seventeen
open private distinct from CollatzMarks.Mirror.Connect

theorem base_lower (t p : ℕ) :
    6^(oddMoves p t)*p ≤ 2^t*(collatzStep^[t]) p := by
  induction t with
  | zero => simp [oddMoves]
  | succ t ih =>
    let z := (collatzStep^[t]) p
    have a : 6^(oddUpdate z)*z≤2*collatzStep z := by
      simp only [oddUpdate,collatzStep,Nat.even_iff]
      split <;> norm_num <;> omega
    rw [oddMoves,Function.iterate_succ_apply',pow_add,pow_succ]
    calc
      _ = 6^(oddUpdate z)*(6^(oddMoves p t)*p) := by unfold z;ring
      _ ≤ 6^(oddUpdate z)*(2^t*z) := Nat.mul_le_mul_left _ ih
      _ = 2^t*(6^(oddUpdate z)*z) := by ring
      _ ≤ 2^t*(2*collatzStep z) := Nat.mul_le_mul_left _ a
      _ = _ := by rw [Nat.mul_assoc (2^t) 2]

/-- Maximum additional halvings for e odd moves beyond the initial
two-cut and the last 48 odd operations. -/
def spare (e : ℕ) := e-2

theorem clock_cap {e j y t : ℕ} (pos : 1≤e) (cap : e≤4)
    (small : 4*y≤3*source j)
    (go : (collatzStep^[t]) y=target j) (ct : oddMoves y t=48+e) :
    t≤112+2*e+spare e := by
  apply Alternates.early go ct
  rw [line] at small
  unfold target spare
  interval_cases e <;> norm_num at small ⊢ <;> omega

theorem cheaper {e j y t : ℕ} (pos : 1≤e) (cap : e≤4)
    (go : (collatzStep^[t]) y=target j) (ct : oddMoves y t=48+e)
    (short : t≤112+2*e+spare e) :
    4*y≤3*source j := by
  have lo := base_lower t y
  rw [go,ct] at lo
  have le := lo.trans (Nat.mul_le_mul_right (target j)
    (Nat.pow_le_pow_right (by decide) short))
  clear * - le pos cap
  rw [line]
  unfold target spare at *
  interval_cases e <;> norm_num at le ⊢ <;> omega

def Route (j e : ℕ) :=
  ∃ y t, y%9=4 ∧ t≤112+2*e+spare e ∧
    (collatzStep^[t]) y=target j ∧ oddMoves y t=48+e

theorem from_route {j e : ℕ} (pos : 1≤e) (cap : e≤4) (ok : Route j e) :
    AtMost true 17 (source j) (49+e) := by
  obtain ⟨y,t,code,short,go,ct⟩ := ok
  have low := cheaper pos cap go ct short
  let p := (4*y-1)/3
  have mark : p%12=5 := by unfold p;omega
  have lt : p<source j := by unfold p;omega
  obtain ⟨lead,cost⟩ := LongReturn.cut (a:=2) (p:=p) (x:=y) (by decide)
    (by unfold p;norm_num;omega)
  have right : (collatzStep^[3+t]) p=target j := by
    rw [Nat.add_comm,Function.iterate_add_apply]
    exact (congrArg (collatzStep^[t]) lead).trans go
  have last : (collatzStep^[3+t+1]) p=2*(collatzStep^[34]) (source j) := by
    rw [Function.iterate_succ_apply',right,←target_eq,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
    omega
  have run : 2^17∣source j+1 := ⟨quotient j,by rw [given,pow_zero,mul_one]⟩
  obtain ⟨odd,_,hit,_⟩ := branch (h:=16) run
  change ((collatzStep^[32]) (source j))%2=1 at odd
  have big : 4<2*(collatzStep^[34]) (source j) := by
    have h := target_eq j
    have l : 8<target j := by unfold target;norm_num;omega
    clear * - h l
    omega
  refine ⟨by decide,run,p,3+t+1,lt,fun _ => mark,?_,?_⟩
  · apply distinct (i:=32) (j:=3+t) hit last _ big (.inl (by unfold spare at short;omega))
    rw [right,←target_eq];omega
  · rw [oddMoves,right,oddUpdate,if_pos (by unfold target;omega),oddMoves_add,
      show (collatzStep^[3]) p=y from lead,show oddMoves p 3=1 from cost,ct]
    omega

theorem to_route {j k : ℕ} (cap : k≤53) (ok : AtMost true 17 (source j) k) :
    ∃ e, 1≤e ∧ 49+e≤k ∧ Route j e := by
  have lo : 50≤k := (one_trit_prices k).2.1.mp (ok.retain (by simp))
  obtain ⟨_,run,p,b,small,rule,first,paid⟩ := ok
  have atLeast : 50≤oddMoves p b := (one_trit_prices _).2.1.mp
    ⟨by decide,_,p,b,small,rule,by rw [pow_zero,mul_one];exact run,first,le_rfl⟩
  obtain ⟨_,u,term,hit,count⟩ := enter (h:=16) le_rfl small run first
  change (collatzStep^[u]) p=4*(collatzStep^[34]) (source j) at hit
  rw [target_eq] at hit
  have mark := rule rfl
  let y := (3*p+1)/4
  have code : y%9=4 := by unfold y;omega
  obtain ⟨step,one⟩ := LongReturn.cut (a:=2) (p:=p) (x:=y) (by decide)
    (by unfold y;norm_num;omega)
  have := moves_le p u
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3≤u)
  rw [Nat.add_comm 3,Function.iterate_add_apply,show (collatzStep^[3]) p=y from step] at hit
  rw [oddMoves_add,show (collatzStep^[3]) p=y from step,show oddMoves p 3=1 from one] at count
  let e := oddMoves p b-49
  have pos : 1≤e := by unfold e;omega
  have stop : e≤4 := by unfold e;omega
  have ct : oddMoves y t=48+e := by unfold e;omega
  have limit := clock_cap pos stop (by unfold y;omega : 4*y≤3*source j) hit ct
  exact ⟨e,pos,by unfold e;omega,y,t,code,limit,hit,ct⟩

end CollatzMarks.Mirror.At53
