import CollatzMarks.Cluster.Neighbours
import CollatzMarks.Returns.ClockCheck

/-! A clock change preserves the existence of all two-time meetings.
A meeting may occur strictly inside a grouped step on either path. -/
namespace CollatzMarks.Cluster
open ClockCheck

def Observed (x t : ℕ) : Prop := ∃ k, elapsed true k x=t

theorem zero_time (x : ℕ) : Observed x 0 := ⟨0,rfl⟩

theorem advance {x t : ℕ} (h : Observed (jump x) t) :
    Observed x (index x+2+t) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k+1,rfl⟩

theorem positive_time {x t : ℕ} (h : Observed x t) (pos : 0<t) :
    ∃ s, Observed (jump x) s ∧ t=index x+2+s := by
  obtain ⟨k,rfl⟩ := h
  cases k with
  | zero => exact (Nat.lt_irrefl 0 pos).elim
  | succ k => exact ⟨_,⟨k,rfl⟩,rfl⟩

theorem odd_start {x : ℕ} (o : x%2=1) :
    jump x=jump ((collatzStep^[2]) x) ∧ index x=index ((collatzStep^[2]) x)+2 := by
  obtain ⟨a,rfl⟩ : ∃ a, x=2*a+1 := ⟨x/2,by omega⟩
  have eq : (collatzStep^[2]) (2*a+1)=Bridge.up a := by
    change collatzStep (collatzStep (2*a+1))=_
    simp only [collatzStep,Nat.even_iff,Bridge.up]
    split_ifs <;> omega
  rw [eq]
  exact Bridge.same a

theorem even_start (x : ℕ) :
    index (2*x)=x%2 ∧ jump (2*x)=shortcut x := by
  have h := decode (n:=2*x) (e:=0) (u:=2*x+1) (by simp) (Nat.odd_iff.mpr (by omega))
  simp only [pow_zero,one_mul,zero_add,mul_zero,extra,shortcut] at h ⊢
  split_ifs at h ⊢ <;> norm_num at h <;> omega

/-- Every occurrence of an odd a gives a guaranteed later observation,
at exactly the ordinary time required to make one grouped move from a. -/
theorem anchor {a x d : ℕ} (odd : a%2=1) (hit : (collatzStep^[d]) x=a) :
    Observed x (d+(index a+2)) := by
  induction d using Nat.strongRecOn generalizing x with
  | ind d ih =>
    by_cases later : index x+2≤d
    · have step : (collatzStep^[d-(index x+2)]) (jump x)=a := by
        rw [←clock,←Function.iterate_add_apply,Nat.sub_add_cancel later,hit]
      have h := advance (ih _ (by omega) step)
      rwa [show index x+2+(d-(index x+2)+(index a+2))=d+(index a+2) by omega] at h
    by_cases first : d=0
    · subst d
      change x=a at hit
      subst x
      simpa only [Nat.add_zero,Nat.zero_add] using advance (x:=a) (zero_time (jump a))
    by_cases oddX : x%2=1
    · have lo : 2≤d := by
        by_contra! small
        rw [show d=1 by omega,Function.iterate_one,collatzStep,if_neg (by rw [Nat.even_iff];omega)] at hit
        omega
      have step : (collatzStep^[d-2]) ((collatzStep^[2]) x)=a := by
        rw [←Function.iterate_add_apply,Nat.sub_add_cancel lo,hit]
      obtain ⟨s,seen,eq⟩ := positive_time (ih _ (by omega) step) (by omega)
      obtain ⟨same,fee⟩ := odd_start oddX
      rw [←same] at seen
      rw [show d+(index a+2)=index x+2+s by omega]
      exact advance seen
    obtain ⟨u,rfl⟩ : ∃ u, x=2*u := ⟨x/2,by omega⟩
    obtain ⟨i,j⟩ := even_start u
    have step : collatzStep (2*u)=u := by simp [collatzStep]
    have lo : d=1 ∨ (d=2 ∧ u%2=1) := by omega
    rcases lo with rfl|⟨rfl,o⟩
    · rw [Function.iterate_one,step] at hit
      subst a
      have e := (odd_start odd).2
      have h : jump (2*u)=(collatzStep^[2]) u := by
        rw [j,←ordinary_shortcut,oddUpdate,if_neg (by omega)]
      have see := advance (x:=2*u) (advance (zero_time _))
      rw [h] at see
      rwa [show index (2*u)+2+(index ((collatzStep^[2]) u)+2+0)=1+(index u+2) by omega] at see
    · change collatzStep (collatzStep (2*u))=a at hit
      rw [step,collatzStep,if_neg (by rw [Nat.even_iff];omega)] at hit
      omega

/-- After any ordinary meeting at a positive value, both clocks
will sample the same point on its tail. Neither trajectory needs
a convergence hypothesis. -/
theorem rejoin {x y v i j : ℕ} (l : (collatzStep^[i]) x=v)
    (r : (collatzStep^[j]) y=v) {a e : ℕ} (fac : v=2^e*a) (odd : Odd a) :
    let delay := e+(index a+2)
    Observed x (i+delay) ∧ Observed y (j+delay) ∧
    (collatzStep^[i+delay]) x=jump a ∧ (collatzStep^[j+delay]) y=jump a := by
  have any (n t : ℕ) (h : (collatzStep^[t]) n=v) :
      Observed n (t+(e+(index a+2))) ∧ (collatzStep^[t+(e+(index a+2))]) n=jump a := by
    have meet : (collatzStep^[t+e]) n=a := by
      rw [Nat.add_comm,Function.iterate_add_apply,h,fac,halve_pow]
    rw [←Nat.add_assoc]
    refine ⟨anchor (Nat.odd_iff.mp odd) meet,?_⟩
    rw [Nat.add_comm,Function.iterate_add_apply,meet,clock]
  exact ⟨(any _ _ l).1,(any _ _ r).1,(any _ _ l).2,(any _ _ r).2⟩

theorem clocks {x y : ℕ} (hx : 0<x) :
    Meet x y ↔ ∃ k l, (jump^[k]) x=(jump^[l]) y := by
  constructor
  · rintro ⟨i,j,e⟩
    have pos : 0<(collatzStep^[i]) x := by
      clear e
      induction i with
      | zero => exact hx
      | succ d ih =>
        rw [Function.iterate_succ_apply',collatzStep]
        split <;> first | omega | rename_i a;rw [Nat.even_iff] at a;omega
    obtain ⟨d,a,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
    obtain ⟨⟨k,left⟩,⟨m,right⟩,p,q⟩ := rejoin (x:=x) (i:=i) rfl e.symm fac odd
    have start (z b : ℕ) : (collatzStep^[elapsed true b z]) z=(jump^[b]) z := ClockCheck.replay true b z
    exact ⟨k,m,by rw [←start,←start,left,right,p,q]⟩
  · rintro ⟨k,l,e⟩
    refine ⟨elapsed true k x,elapsed true l y,?_⟩
    rw [ClockCheck.replay,ClockCheck.replay]
    exact e

end CollatzMarks.Cluster
