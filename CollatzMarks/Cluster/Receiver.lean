import CollatzMarks.Cluster.Descent
import CollatzMarks.Returns.Incoming

/-! Read the least possible failing origin without identifying an
arbitrary sender. The backward search permits any clock, either
orientation and all lengths up to a supplied bound. -/
namespace CollatzMarks.Receiver
open Wide Roll Origin Cluster

def side (orientation q : ℕ) :=
  if orientation%2=0 then left q else right q

def priceAt (orientation q : ℕ) :=
  if orientation%2=0 then best (27*q+20) else best (jump (right q))

theorem rooted (orientation q : ℕ) :
    priceAt orientation q % 3≠0 ∧ Meet (side orientation q) (priceAt orientation q) := by
  unfold priceAt side
  split
  · have e : (collatzStep^[2]) (left q)=27*q+20 := by
      change collatzStep (collatzStep (18*q+13))=_
      simp only [collatzStep,Nat.even_iff]
      split_ifs <;> omega
    have hi := (factors_exit q).1
    exact ⟨(cheapest (w:=27*q+20) (by omega)).2.1,
      ⟨2,index (best (27*q+20))+2,by rw [e,Cluster.clock,best_jump]⟩⟩
  · exact ⟨(best_unit (n:=right q) rfl (by unfold right;omega)).1,
      Cluster.meet (best_jump _).symm⟩

theorem follows {q b h j w : ℕ} (p : Path q j b h w) (k : ℕ) :
    Meet (side (k+j) q) (side k w) := by
  have e := p.output
  unfold side
  unfold atLeft atRight at e
  by_cases a : j%2=0
  · rw [if_pos a,Prod.mk.injEq] at e
    by_cases c : k%2=0
    · rw [if_pos c,if_pos (by omega : (k+j)%2=0)]
      exact ⟨_,0,e.1⟩
    · rw [if_neg c,if_neg (by omega : (k+j)%2≠0)]
      exact ⟨_,0,e.2⟩
  · rw [if_neg a,Prod.mk.injEq] at e
    by_cases c : k%2=0
    · rw [if_pos c,if_neg (by omega : (k+j)%2≠0)]
      exact ⟨_,0,e.2⟩
    · rw [if_neg c,if_pos (by omega : (k+j)%2=0)]
      exact ⟨_,0,e.1⟩

/-- The histories have no common clock requirement. This list is
not filtered by any conjectural or historical success criterion. -/
def offers (w k depth : ℕ) : List ℕ :=
  (List.range (depth+1)).flatMap fun j =>
    (SixReturns.back j w).map fun e => priceAt (k+j) e.1

def read (w k depth : ℕ) :=
  (offers w k depth).foldr min (priceAt k w)

theorem options (w k depth x : ℕ) :
    x ∈ offers w k depth ↔
    ∃ j≤depth, ∃ q b h, Path q j b h w ∧ priceAt (k+j) q=x := by
  rw [offers,List.mem_flatMap]
  constructor
  · rintro ⟨j,inRange,inside⟩
    obtain ⟨⟨q,b,h⟩,row,hit⟩ := List.mem_map.mp inside
    exact ⟨j,Nat.lt_succ_iff.mp (List.mem_range.mp inRange),q,b,h,
      (SixReturns.back_iff ..).mp row,hit⟩
  · rintro ⟨j,le,q,b,h,p,rfl⟩
    exact ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le le),
      List.mem_map.mpr ⟨(q,b,h),(SixReturns.back_iff ..).mpr p,rfl⟩⟩

private theorem fold (s : List ℕ) (d : ℕ) :
    s.foldr min d ∈ d::s ∧ ∀ x ∈ d::s, s.foldr min d ≤ x := by
  induction s with
  | nil => simp
  | cons a tail ih =>
    rw [List.foldr_cons]
    rcases ih with ⟨mem,lt⟩
    constructor
    · simp only [List.mem_cons] at mem ⊢
      rcases le_total a (List.foldr min d tail) with le|le
      · rw [min_eq_left le];tauto
      · rw [min_eq_right le];tauto
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|h
      · exact (min_le_right _ _).trans (lt _ (by simp))
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (lt _ (by simp [h]))

theorem available (w k depth : ℕ) : read w k depth ∈ offers w k depth := by
  have m := (fold (offers w k depth) (priceAt k w)).1
  rcases List.mem_cons.mp m with e|h
  · unfold read
    rw [e]
    exact (options ..).mpr ⟨0,Nat.zero_le _,w,0,0,.stop _,rfl⟩
  · exact h

theorem sound (w k d : ℕ) :
    read w k d % 3≠0 ∧ Meet (side k w) (read w k d) := by
  obtain ⟨j,_,q,b,h,p,t⟩ := (options ..).mp (available w k d)
  rw [←t]
  exact ⟨(rooted _ _).1,(follows p k).symm.trans (rooted _ _).2⟩

theorem cheapest_offer {w k d x : ℕ} (mem : x ∈ offers w k d) : read w k d≤x :=
  (fold _ _).2 _ (List.mem_cons_of_mem _ mem)

theorem decreasing {a b : ℕ} (le : a≤b) (w k : ℕ) :
    read w k b ≤ read w k a := by
  obtain ⟨j,lim,q,e,h,p,t⟩ := (options ..).mp (available w k a)
  exact cheapest_offer ((options ..).mpr ⟨j,lim.trans le,q,e,h,p,t⟩)

/-- A valid source bounds the price on the affected side, even when
two histories have different lengths, directions or elapsed times. -/
theorem stable {n q r j b h w : ℕ} (src : Source q n r)
    (path : Path q j b h w) {k : ℕ} (sideOK : k%2=j%2) {d : ℕ} (depth : j≤d) :
    read w k d≤n ∧ Meet n (read w k d) := by
  have even : (k+j)%2=0 := by omega
  have cost : priceAt (k+j) q=n := by rw [priceAt,if_pos even,recovered src]
  have lo : read w k d≤n :=
    cheapest_offer ((options ..).mpr ⟨j,depth,q,b,h,path,cost⟩)
  have initial := (rooted (k+j) q).2
  rw [cost] at initial
  exact ⟨lo,initial.symm.trans ((follows path k).trans (sound w k d).2)⟩

theorem drop_or_equal {n q r j b h w : ℕ} (src : Source q n r)
    (path : Path q j b h w) {k : ℕ} (sideOK : k%2=j%2) {d : ℕ} (depth : j≤d) :
    RunPair.Settled n ∨ read w k d=n := by
  obtain ⟨lo,m⟩ := stable src path sideOK depth
  exact lo.lt_or_eq.imp_left fun lt => .inr ⟨_,lt,(sound ..).1,m⟩

def sender (w k depth : ℕ) := (jump (read w k depth)-20)/27

theorem recover {n q r j b h w : ℕ} (fail : LeastUnitFailure n) (src : Source q n r)
    (path : Path q j b h w) {k : ℕ} (sideOK : k%2=j%2) {d : ℕ} (depth : j≤d) :
    read w k d=n ∧ sender w k d=q := by
  obtain ⟨lo,m⟩ := stable src path sideOK depth
  have eq := lo.eq_or_lt.resolve_right fun lt => fail.no_meeting lt (sound ..).1 m
  refine ⟨eq,?_⟩
  rw [sender,eq,(Cluster.price src).1]
  omega

end CollatzMarks.Receiver
