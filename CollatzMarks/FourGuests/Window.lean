import CollatzMarks.FourGuests.Narrow

/-! At this exit the two relevant edges into 3v+1 are v and
2(3v+1). The second is the old edge. After four steps in reverse from v,
only a short explicit list and the route via 16v survive. -/
namespace CollatzMarks.FourGuests
open Beyond MinusFive Reverse Entrance
variable {n k u v d p j : ℕ}

theorem row (big : 10≤k) (src : n+5=2^(3*k)*u) (phase : 9^k*u%16=15) :
    ∃ v, Row n k u v := by
  refine ⟨9^k*u/8,big,src,?_,by omega⟩
  rw [pow_mul,show 3^2=9 by decide]
  omega

theorem Row.lines (c : Row n k u v) :
    turn n k=8*v+2 ∧ u%4=3 ∧ v%9=7 := by
  have big := c.big
  have phase := c.phase
  obtain ⟨go,rem⟩ := turn_line (by omega) c.source
  have div := dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : 2≤2*k)) u
  rw [pow_mul 3 2 k,show 3^2=9 by decide] at phase div
  have odd := c.par
  omega

theorem Row.before (c : Row n k u v) (tag : n%3^d≤1) :
    (collatzStep^[5*k+3]) n=2*(3*v+1) ∧ oddMoves n (5*k+3)=2*k+1 ∧
    Clear n d (5*k+3) := by
  obtain ⟨zero,par,_⟩ := c.lines
  have hi : 10≤k := by have := c.big;omega
  have old := odd_side c.source hi par tag
  obtain ⟨go,fee,_,_⟩ := after_one c.source hi (by omega) tag
  rw [zero,show (8*v+2)/2=4*v+1 by omega] at go
  have two : (collatzStep^[5*k+2]) n=2*(2*(3*v+1)) := by
    rw [show 5*k+2=5*k+1+1 by omega,Function.iterate_succ_apply',go,collatzStep,
      if_neg (by rw [Nat.even_iff];omega)]
    omega
  refine ⟨?_,?_,(even_next two (by have := c.large.2;omega) (.inr (by omega))).mpr old⟩
  · rw [show 5*k+3=5*k+2+1 by omega,Function.iterate_succ_apply',two]
    simp [collatzStep]
  rw [show 5*k+3=5*k+2+1 by omega,oddMoves,oddUpdate,two,if_pos (by omega),add_zero,
    show 5*k+2=5*k+1+1 by omega,oddMoves,go,fee,oddUpdate,if_neg (by omega)]

theorem Row.now (c : Row n k u v) :
    (collatzStep^[5*k+4]) n=3*v+1 ∧ oddMoves n (5*k+4)=2*k+1 := by
  obtain ⟨go,fee,_⟩ := c.before (d:=0) (by norm_num;omega)
  rw [show 5*k+4=5*k+3+1 by omega,oddMoves,go,fee,Function.iterate_succ_apply',go]
  simp [oddUpdate,collatzStep]

def Short (v p j a : ℕ) :=
  (p=v ∧ j=1 ∧ a=1) ∨ (p=2*v ∧ j=2 ∧ a=1) ∨
  (3*p+1=4*v ∧ j=4 ∧ a=2)

private theorem back {z : ℕ} (live : 0<j) (safe : z%2=1 ∨ z%3=2)
    (hit : (collatzStep^[j]) p=z) :
    ∃ i, j=i+1 ∧ (collatzStep^[i]) p=2*z ∧ oddMoves p j=oddMoves p i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero live.ne'
  rw [Function.iterate_succ_apply',collatzStep] at hit
  split at hit <;> rename_i h <;> rw [Nat.even_iff] at h
  · exact ⟨i,rfl,by omega,by rw [oddMoves,oddUpdate,if_pos h];omega⟩
  omega

theorem Row.reduce (c : Row n k u v) (tag : n%3^d≤1) (pos : 0<p) (low : p<n)
    (hit : (collatzStep^[j]) p=3*v+1) (fee : oddMoves p j≤2*k+1+d) :
    Short v p j (oddMoves p j) ∨
      ∃ i, j=i+5 ∧ (collatzStep^[i]) p=16*v ∧ oddMoves p j=oddMoves p i+1 := by
  have rem := c.lines.2.2
  have high := c.large.2
  obtain ⟨go,paid,earlier⟩ := c.before tag
  rw [clear_iff,go,paid] at earlier
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by
    intro eq;rw [eq,Function.iterate_zero_apply] at hit;omega)
  rw [Function.iterate_succ_apply',collatzStep] at hit
  rw [oddMoves,oddUpdate] at fee
  split at hit
  · rename_i even
    rw [Nat.even_iff] at even
    exact (earlier ⟨p,pos,low,j,by omega,by omega⟩).elim
  rename_i odd
  rw [Nat.even_iff] at odd
  rw [oddMoves,oddUpdate,if_neg odd]
  have atV : (collatzStep^[j]) p=v := by omega
  by_cases now : j=0
  · subst j;rw [Function.iterate_zero_apply] at atV
    exact .inl (.inl ⟨atV,rfl,rfl⟩)
  obtain ⟨a,ja,ha,pa⟩ := back (by omega) (.inl c.par) atV
  by_cases next : a=0
  · rw [next,Function.iterate_zero_apply] at ha
    rw [next,oddMoves] at pa
    exact .inl (.inr (.inl (by omega)))
  obtain ⟨b,ab,hb,pb⟩ := back (by omega) (.inr (by omega)) ha
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by
    intro eq;rw [eq,Function.iterate_zero_apply] at hb;omega)
  rw [Function.iterate_succ_apply',collatzStep] at hb
  rw [oddMoves,oddUpdate] at pb
  split at hb <;> rename_i side <;> rw [Nat.even_iff] at side
  · rw [if_pos side] at pb
    have large : (collatzStep^[i]) p=8*v := by omega
    have live : 0 < i := by
      by_contra! no;rw [show i=0 by omega,Function.iterate_zero_apply] at large;omega
    obtain ⟨g,ig,hg,pg⟩ := back live (.inr (by omega)) large
    exact .inr ⟨g,by omega,by omega,by omega⟩
  rw [if_neg side] at pb
  cases i with
  | zero =>
    rw [Function.iterate_zero_apply] at hb
    rw [oddMoves] at pb
    exact .inl (.inr (.inr (by omega)))
  | succ f =>
    rw [Function.iterate_succ_apply',collatzStep] at hb
    split at hb <;> rename_i parity <;> rw [Nat.even_iff] at parity
    · exact (Halving.no_start (by omega : 3∣(collatzStep^[f]) p)
        (by omega : n≤(collatzStep^[f]) p) low rfl).elim
    omega

theorem Row.finish (c : Row n k u v) (visit : (collatzStep^[j]) p=16*v) :
    (collatzStep^[j+5]) p=3*v+1 ∧ oddMoves p (j+5)=oddMoves p j+1 := by
  obtain ⟨go,cost⟩ := Entrance.path (s:=4) (x:=0) (y:=0) (a:=0) (by decide +kernel) v
  change (collatzStep^[4]) (16*v)=1*v at go
  rw [one_mul] at go
  have yes : ¬Even v := by rw [Nat.even_iff];have := c.par;omega
  rw [oddMoves_add,visit,Nat.add_comm j,Function.iterate_add_apply,visit,
    show 5=4+1 by decide,Function.iterate_succ_apply',go,collatzStep,if_neg yes,
    oddMoves,go,oddUpdate,if_neg (by have := c.par;omega)]
  change oddMoves (16*v) 4=0 at cost
  simp [cost]

end CollatzMarks.FourGuests
