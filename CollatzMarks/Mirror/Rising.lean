import CollatzMarks.Mirror.Height
import CollatzMarks.Mirror.Plateau

/-! Ordinary-step consequences for the progression whose first
two grouped observations occur at times nine and eighteen. -/
namespace CollatzMarks.Mirror
open Reverse Cluster Cluster.Repeated
open private stays stays_ok from CollatzMarks.Cluster.Early

def start (v : ℕ) := 4096*v+3175
def raised (v : ℕ) := 26244*v+20351

theorem at_eighteen (v : ℕ) :
    (collatzStep^[18]) (start v)=raised v ∧
    ∀ i≤18, start v≤(collatzStep^[i]) (start v) := by
  refine ⟨?_,stays_ok (c:=4096) (d:=3175) (t:=18) (a:=4096) (b:=3175)
    (by decide +kernel) v⟩
  have h := ordinary_profile 10 (4*v) 3175
  rw [show shortcutProfile 10 3175=(8,20351) by decide +kernel] at h
  rw [show start v=2^10*(4*v)+3175 by unfold start;ring]
  exact h.trans (by dsimp only;unfold raised;ring)

theorem transfer {v p i j : ℕ} (h : fresh (start v) p (18+i) j) :
    fresh (raised v) p i j := by
  rw [←(at_eighteen v).1]
  constructor
  · rw [←Function.iterate_add_apply,Nat.add_comm];exact h.1
  · intro a ha b hb
    rw [←Function.iterate_add_apply]
    exact h.2 _ (by omega) b hb

theorem run_bound {v p i j d : ℕ} (long : 2^d∣raised v+1)
    (small : p<start v) (pos : 0 < i) (room : i≤2*d)
    (first : fresh (start v) p (18+i) j) :
    ∃ r, 1≤r ∧ r≤d ∧ i+1=2*r ∧ fits 5 31 r (oddMoves p j) ∧
      ∀ m, 2*r+1≤11^m → 2*r+5≤oddMoves p j+m := by
  have high : start v≤raised v := by unfold start raised;omega
  obtain ⟨r,l,h,e,b⟩ := first_cost high small long pos room (transfer first)
  have price := normalized (by omega) (by unfold start raised;omega) b
  exact ⟨r,l,h,e,price,fun _ cap => log_allowance price cap⟩

theorem seventeen_cost {n w p j : ℕ} (big : 10≤n) (small : p<n)
    (high : 32*n≤5*(w+1)) (long : 2^17∣w+1) (three : 3∣w+1)
    (first : fresh w p 33 j) :
    56≤oddMoves p j ∧ (p%12=5 → 58≤oddMoves p j) := by
  have large : n≤w := by omega
  obtain ⟨base,b,_,meet,oddCount⟩ := enter (h:=16) large small long first
  have prior := seventeen (normalized (by omega) high base)
  have comb : 2^17*3∣w+1 :=
    (by decide : Nat.Coprime (2^17) 3).mul_dvd_of_dvd_of_dvd long three
  obtain ⟨u,fac⟩ := comb
  let y := (collatzStep^[34]) w
  have endEq : y+1=3^18*u := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 17)
    have a := row long
    rw [fac] at a
    change 2^17*((collatzStep^[2*17]) w+1)=_
    rw [a];ring
  obtain ⟨i,t,eq,odd,cnt⟩ := odd_suffix (by decide : 0<18)
    (by omega : 18≤oddMoves p b)
  rw [eq,Nat.add_comm,Function.iterate_add_apply] at meet
  have scale := expensive endEq meet cnt
  have cost := prefix_cost big small odd (by norm_num at scale fac ⊢;omega) rfl
  rw [eq,oddMoves_add,cnt] at oddCount
  exact ⟨by omega,fun mark => by have := cost.2 mark;omega⟩

/-- Step 51 is the seventeenth rising odd update after step 18.
This statement concerns a new meeting, not every visit to its value. -/
theorem fifty_one {v p j : ℕ} (long : 2^17∣raised v+1)
    (small : p<start v) (first : fresh (start v) p 51 j) :
    56≤oddMoves p j ∧ (p%12=5 → 58≤oddMoves p j) :=
  seventeen_cost (by unfold start;omega) small (by unfold start raised;omega)
    long (by unfold raised;omega) (transfer (i:=33) first)

end CollatzMarks.Mirror
