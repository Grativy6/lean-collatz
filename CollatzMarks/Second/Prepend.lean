import CollatzMarks.Second.Realize

/-! Construct predecessors on each sign. Four possible shift
lengths suffice to preserve a unit. Six allow the final mirror
seed to be chosen divisible by three. -/
namespace CollatzMarks.Second
open Mirror Reverse
open private profile_end from CollatzMarks.Window

private theorem choose (x : ℕ) (unit : x%3≠0) :
    (∃ m, 1≤m ∧ m≤4 ∧ ((2^m*x)%9=4 ∨ (2^m*x)%9=7)) ∧
    (∃ m, 1≤m ∧ m≤4 ∧ ((2^m*x)%9=2 ∨ (2^m*x)%9=5)) ∧
    (∃ m, 1≤m ∧ m≤6 ∧ (2^m*x)%9=8) := by
  have check : ∀ y∈List.range 9, y%3≠0 →
      (∃ m∈[1,2,3,4], (2^m*y)%9=4 ∨ (2^m*y)%9=7) ∧
      (∃ m∈[1,2,3,4], (2^m*y)%9=2 ∨ (2^m*y)%9=5) ∧
      (∃ m∈[1,2,3,4,5,6], (2^m*y)%9=8) := by decide +kernel
  obtain ⟨⟨i,u,a⟩,⟨j,v,b⟩,⟨k,w,c⟩⟩ := check (x%9) (List.mem_range.mpr (by omega))
    (by rwa [Nat.mod_mod_of_dvd _ (by decide : 3∣9)])
  have eq (m : ℕ) : (2^m*(x%9))%9=(2^m*x)%9 := (Nat.mod_modEq x 9).mul_left _
  rw [eq] at a b c
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u v w
  exact ⟨⟨i,by omega,by omega,a⟩,⟨j,by omega,by omega,b⟩,⟨k,by omega,by omega,c⟩⟩

private theorem parent {x : ℕ} (pos : 0<x) (unit : x%3≠0) :
    ∃ m y, 1≤m ∧ m≤4 ∧ 0<y ∧ y%2=1 ∧ y%3≠0 ∧ 3*y+1=2^m*x := by
  obtain ⟨m,lo,hi,res⟩ := (choose x unit).1
  have even := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : m≠0)) x
  have live := Nat.mul_pos (Nat.two_pow_pos m) pos
  exact ⟨m,(2^m*x-1)/3,lo,hi,by omega,by omega,by omega,by omega⟩

theorem ascend {B : ℕ} (pos : 0<B) (odd : B%2=1) (unit : B%3≠0) (r : ℕ) :
    ∃ c w, c≤3*r ∧ 0<w ∧ w%2=1 ∧ w%3≠0 ∧ shortcutProfile (r+c) w=(r,B) := by
  induction r with
  | zero => exact ⟨0,B,le_rfl,pos,odd,unit,rfl⟩
  | succ i ih =>
    obtain ⟨c,w,width,high,_,live,hit⟩ := ih
    obtain ⟨m,y,lo,hi,hy,par,rem,eq⟩ := parent high live
    obtain ⟨first,paid⟩ := LongReturn.cut lo eq
    have previous := Entrance.path hit 0
    simp only [Nat.mul_zero,Nat.zero_add] at previous
    have go : (collatzStep^[1+m+(i+c+i)]) y=B := by
      rw [Nat.add_comm,Function.iterate_add_apply,first,previous.1]
    have fee : oddMoves y (1+m+(i+c+i))=i+1 := by
      rw [oddMoves_add,first,paid,previous.2,Nat.add_comm]
    obtain ⟨t,h,dur⟩ := Cycle.ordinary_to_short odd go
    have bill := (Incoming.profile_bill t y).1
    rw [dur,fee] at bill
    let b := c+(m-1)
    have length : i+1+b=t := by unfold b;omega
    refine ⟨b,y,by unfold b;omega,hy,par,rem,?_⟩
    rw [length]
    exact Prod.ext bill.symm ((profile_end ..).trans h)

private theorem reverse {x : ℕ} (big : 4≤x) (unit : x%3≠0) (last : Bool) :
    ∃ m y, 1≤m ∧ m≤(if last then 6 else 4) ∧ 3≤y ∧ y%2=1 ∧
      (if last then y%3=0 else 4≤y ∧ y%3≠0) ∧ 3*y=2^m*x+1 := by
  have lower {m : ℕ} (lo : 1≤m) : 8≤2^m*x :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) lo) big
  have even {m : ℕ} (lo : 1≤m) : 2∣2^m*x :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  cases last with
  | false =>
    obtain ⟨m,lo,hi,res⟩ := (choose x unit).2.1
    have := lower lo
    have := even lo
    exact ⟨m,(2^m*x+1)/3,lo,hi,by omega,by omega,by simp;omega,by omega⟩
  | true =>
    obtain ⟨m,lo,hi,res⟩ := (choose x unit).2.2
    have := lower lo
    have := even lo
    exact ⟨m,(2^m*x+1)/3,lo,hi,by omega,by omega,by simp;omega,by omega⟩

end CollatzMarks.Second
