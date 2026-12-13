import CollatzMarks.FourGuests.Distinct

/-! The partner n−2 uses exactly the original clock. A first
meeting at 5k+4 is compatible with four through eight distinct
visitors. Dropping the trit condition can move it to time zero. -/
namespace CollatzMarks.FourGuests
open Beyond Reverse IntervalMap
variable {n k u v d : ℕ}

theorem Row.neighbour (c : Row n k u v) : Visit n k 0 (n-2) (5*k+4) (2*k+1) := by
  have mem : (n-2,5*k+4,2*k+1)∈roster n k 0 := by simp [roster,base]
  exact (c.all (by decide : 0≤1) (by norm_num;omega)).mpr (List.mem_append.mpr (.inl mem))

theorem Row.first (c : Row n k u v) (tag : n%3^d≤1) (i : ℕ) :
    Clear n d i ↔ i<5*k+4 := by
  have absent := (c.before tag).2.2
  obtain ⟨pos,lt,go,_,fee⟩ := c.neighbour
  constructor
  · intro no
    by_contra! late
    exact no _ pos lt ⟨_,late,_,go,by omega⟩
  intro early
  exact absent.earlier (by omega)

theorem Row.excluded (c : Row n k u v) : ¬Minimum n := by
  obtain ⟨pos,lt,go,_⟩ := c.neighbour
  exact fun bad => lt.not_ge (bad.floor pos ⟨_,_,go.symm⟩)

theorem Row.no_drop (c : Row n k u v) :
    ∀ i≤5*k+4, n≤(collatzStep^[i]) n := by
  intro i le
  have big := c.large
  rcases le.eq_or_lt with rfl|before
  · rw [c.now.1];omega
  have ok := (c.first (by norm_num;omega : n%3^0≤1) i).mpr before
  by_contra! low
  exact ok _ (iter_pos (by omega : 0<n) i) (by omega)
    ⟨i,le_rfl,0,rfl,by rw [oddMoves];omega⟩

theorem Row.early (c : Row n k u v) (tag : n%3=2) (live : 1≤d) :
    ¬Clear n d 0 := by
  have large := c.large.1
  let p := (2*n-1)/3
  have h : 3*p+1=2*n := by unfold p;omega
  have go : (collatzStep^[2]) p=n := by
    change collatzStep (collatzStep p)=n
    conv_lhs => arg 1;rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
    rw [h];simp [collatzStep]
  have paid : oddMoves p 2=1 := by
    simp [oddMoves,oddUpdate,show p%2≠0 by omega,collatzStep,
      show ¬Even p by rw [Nat.even_iff];omega,h]
  exact fun no => no p (by omega) (by omega) ⟨0,le_rfl,2,go,by omega⟩

theorem Row.first_iff (c : Row n k u v) :
    (∀ j, Clear n 1 j ↔ j<5*k+4) ↔ n%3≠2 := by
  constructor
  · exact fun h eq => c.early eq le_rfl ((h 0).mpr (by omega))
  intro tag
  exact c.first (by norm_num;omega)

theorem Row.deep (c : Row n k u v) (late : 18≤k) (lim : d≤1) (tag : n%3^d≤1) :
    (∀ p j a, Visit n k d p j a ↔ (p,j,a)∈roster n k d) ∧
      ((roster n k d).map Prod.fst).Nodup ∧
      (roster n k d).length=(if d=1 ∧ n%3=1 then 5 else 4) := by
  refine ⟨?_,distinct c.large.1 _ _,count ..⟩
  intro p j a
  rw [c.all lim tag,allVisits,quick,if_neg (by omega : ¬k<18),
    if_neg (by omega : ¬k<12),if_neg (by omega : ¬k<16)]
  simp

end CollatzMarks.FourGuests
