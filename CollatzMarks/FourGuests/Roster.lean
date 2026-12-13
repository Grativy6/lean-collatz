import CollatzMarks.FourGuests.Extra

/-! All visits at the first meeting time, including their
individual clocks and exact odd counts. -/
namespace CollatzMarks.FourGuests
open Beyond Reverse
variable {n k u v p t a d : ℕ}

def base (n k : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(guest n 0,5*k+1,2*k), (guest n 1,5*k-4,2*k-2),
   (guest n 2,5*k-9,2*k-4), (n-2,5*k+4,2*k+1)]

def roster (n k d : ℕ) :=
  if d=1 ∧ n%3=1 then ((2*n-5)/3,5*k+6,2*k+2) :: base n k else base n k

def Visit (n k d p t a : ℕ) :=
  0<p ∧ p<n ∧ (collatzStep^[t]) p=(collatzStep^[5*k+4]) n ∧
    oddMoves p t=a ∧ a≤oddMoves n (5*k+4)+d

theorem Row.listed (c : Row n k u v) :
    (p,t,a)∈roster n k d ↔ ∃ j r, t=j+5 ∧ a=r+1 ∧ Entry n k p j r d := by
  have hi := c.big
  have large := c.large.1
  have answer : (p,t,a)∈base n k ↔ ∃ j r, t=j+5 ∧ a=r+1 ∧ Route n k p j r := by
    simp only [base,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    constructor
    · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
      · exact ⟨5*k-4,2*k-1,by omega,by omega,
          .inl ⟨0,by decide,c.number (by decide),by omega,by omega⟩⟩
      · exact ⟨5*k-9,2*k-3,by omega,by omega,
          .inl ⟨1,by decide,c.number (by decide),by omega,by omega⟩⟩
      · exact ⟨5*k-14,2*k-5,by omega,by omega,
          .inl ⟨2,by decide,c.number (by decide),by omega,by omega⟩⟩
      exact ⟨5*k-1,2*k,by omega,rfl,.inr (by omega)⟩
    rintro ⟨j,r,rfl,rfl,⟨b,small,eq,len,bill⟩|⟨near,len,bill⟩⟩
    · rw [←c.number small] at eq
      have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) eq
      interval_cases b <;> omega
    omega
  constructor
  · intro mem
    have split : (p,t,a)∈base n k ∨
        (d=1 ∧ n%3=1 ∧ p=(2*n-5)/3 ∧ t=5*k+6 ∧ a=2*k+2) := by
      unfold roster at mem
      split at mem
      · simp only [List.mem_cons,Prod.mk.injEq] at mem
        rcases mem with eq|old
        · exact .inr (by omega)
        exact .inl old
      exact .inl mem
    rcases split with old|new
    · obtain ⟨j,r,x,y,route⟩ := answer.mp old
      exact ⟨j,r,x,y,.inl route⟩
    exact ⟨5*k+1,2*k+1,by omega,by omega,.inr (by omega)⟩
  rintro ⟨j,r,x,y,route|new⟩
  · have old := answer.mpr ⟨j,r,x,y,route⟩
    unfold roster;split
    · exact List.mem_cons_of_mem _ old
    exact old
  rw [roster,if_pos (by omega : d=1 ∧ n%3=1)]
  exact List.mem_cons.mpr (.inl (by simp only [Prod.mk.injEq];omega))

theorem Row.short (c : Row n k u v) (h : Short v p t a) :
    0<p ∧ (collatzStep^[t]) p=3*v+1 ∧ oddMoves p t=a ∧ a≤2*k+1+d := by
  have odd := c.par
  have high := c.big
  have jump : collatzStep v=3*v+1 := by rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨step,rfl,rfl⟩
  · simp [jump,oddMoves,oddUpdate,odd];omega
  · have even : collatzStep (2*v)=v := by simp [collatzStep]
    simp [Function.iterate_succ_apply',even,jump,oddMoves,oddUpdate,odd,show 2*v%2=0 by omega];omega
  have begin : collatzStep p=2*(2*v) := by
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)];omega
  have even (x : ℕ) : collatzStep (2*x)=x := by simp [collatzStep]
  simp [Function.iterate_succ_apply',begin,even,jump,oddMoves,oddUpdate,odd,
    show p%2≠0 by omega,show 2*v%2=0 by omega,show 2*(2*v)%2=0 by omega]
  omega

theorem Row.exact (c : Row n k u v) (lim : d≤1) (tag : n%3^d≤1) :
    Visit n k d p t a ↔ (p,t,a)∈roster n k d ∨ (p<n ∧ Short v p t a) := by
  rw [c.listed,Visit,c.now.1,c.now.2]
  constructor
  · rintro ⟨pos,lo,hit,charge,price⟩
    rcases c.reduce tag pos lo hit (by omega) with short|⟨j,len,go,paid⟩
    · exact .inr ⟨lo,charge ▸ short⟩
    left
    exact ⟨j,oddMoves p j,len,by omega,c.required lim lo go rfl (by omega)⟩
  rintro (⟨j,r,rfl,rfl,rule⟩|⟨lt,short⟩)
  case inr =>
    obtain ⟨pos,go,paid,fee⟩ := c.short (d:=d) short
    exact ⟨pos,lt,go,paid,fee⟩
  obtain ⟨pos,lo,go,paid,cap⟩ := c.allow rule
  obtain ⟨hit,fee⟩ := c.finish go
  exact ⟨pos,lo,hit,by omega,by omega⟩

theorem distinct (large : 1000<n) (k d : ℕ) :
    ((roster n k d).map Prod.fst).Nodup := by
  obtain ⟨p,lo,hi,last⟩ := order large
  have extra : (2*n-5)/3 < guest n 0 := by norm_num [guest];omega
  unfold roster
  split <;> simp [base] <;> omega

theorem count (n k d : ℕ) : (roster n k d).length=if d=1 ∧ n%3=1 then 5 else 4 := by
  unfold roster;split <;> rfl

end CollatzMarks.FourGuests
