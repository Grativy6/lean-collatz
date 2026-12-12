import CollatzMarks.IntervalMap.Rate

/-! One offset with a known visit to 1 is sufficient to constrain
the scale. No convergence hypothesis about the other offsets is used. -/
namespace CollatzMarks.IntervalMap
open PairMap Reverse

variable {F : Finset ℕ} {A B h i j x y d : ℕ}

/-- Each visit gives the same charge. We use the default only to
make the function total, then restrict it to the convergent subset. -/
private noncomputable def score (x : ℕ) : ℤ := by
  classical
  exact if ok : ReachesOne x then charge x (Classical.choose ok) else 0

private theorem score_at (yes : (collatzStep^[i]) x=1) : score x=charge x i := by
  have ok : ReachesOne x := ⟨i,yes⟩
  rw [score,dif_pos ok]
  exact charge_unique (Classical.choose_spec ok) yes

private theorem shift {i j x y : ℕ} (live : ReachesOne y)
    (same : (collatzStep^[i]) x=(collatzStep^[j]) y) :
    score x-score y=(i:ℤ)-j-3*((oddMoves x i:ℤ)-oddMoves y j) := by
  obtain ⟨s,last⟩ := (reachesOne_iterate_iff y j).mpr live
  have l : (collatzStep^[i+s]) x=1 := by rw [Nat.add_comm,Function.iterate_add_apply,same,last]
  have r : (collatzStep^[j+s]) y=1 := by rw [Nat.add_comm,Function.iterate_add_apply,last]
  rw [score_at l,score_at r,charge,charge,oddMoves_add,oddMoves_add,same]
  omega

/-- A common translation of a nonempty finite set of charges cannot
shift all of them up or all of them down. Repeated senders are allowed. -/
theorem Cover.ratio (ok : Cover F A B h) (strict : B<A) (anchor : ∃ y ∈ F, ReachesOne y) :
    ∃ d>0, Ratio A B d := by
  classical
  let S := F.filter ReachesOne
  have live : S.Nonempty := by
    obtain ⟨a,b,c⟩ := anchor
    exact ⟨a,Finset.mem_filter.mpr ⟨b,c⟩⟩
  obtain ⟨y,hy,low⟩ := Finset.exists_min_image S score live
  obtain ⟨w,hw,high⟩ := Finset.exists_max_image S score live
  obtain ⟨my,ly⟩ := Finset.mem_filter.mp hy
  obtain ⟨mw,lw⟩ := Finset.mem_filter.mp hw
  obtain ⟨x,mx,ex⟩ := ok y my
  obtain ⟨v,mv,ev⟩ := ok w mw
  have lo := low x (Finset.mem_filter.mpr ⟨mx,ex.meet.reachesOne_iff.mpr ly⟩)
  have hi := high v (Finset.mem_filter.mpr ⟨mv,ev.meet.reachesOne_iff.mpr lw⟩)
  obtain ⟨i,li,j,lj,same,eq⟩ := ex
  obtain ⟨k,lk,l,ll,other,rel⟩ := ev
  obtain ⟨time,moves⟩ := eq.diff rel (by omega) li lj lk ll
  have := shift ly same
  have := shift lw other
  exact eq.ratio li lj strict (by omega)

theorem Loop.laps (ok : Loop x) (d : ℕ) :
    (collatzStep^[3*d]) x=x ∧ oddMoves x (3*d)=d := by
  have one : (collatzStep^[3]) x=x ∧ oddMoves x 3=1 := by
    rcases ok with rfl|rfl|rfl <;> decide
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    rw [Nat.mul_succ,oddMoves_add,ih.1,ih.2,one.2,Function.iterate_add_apply,one.1,ih.1]
    exact ⟨rfl,rfl⟩

/-- Extend the meeting until the longer clock reads h. -/
theorem Edge.last (edge : Edge A B h x y) (pos : 0<A) (scale : Ratio A B d) :
    3*d≤h ∧ (collatzStep^[h]) x=(collatzStep^[h-3*d]) y ∧
      oddMoves x h=oddMoves y (h-3*d)+d := by
  obtain ⟨i,li,j,lj,same,eq⟩ := edge
  obtain ⟨time,moves⟩ := eq.timing pos li lj scale
  let r := h-i
  have l : h=i+r := by unfold r;omega
  have m : h-3*d=j+r := by unfold r;omega
  refine ⟨by omega,?_,?_⟩
  · rw [m,l,Nat.add_comm i,Nat.add_comm j,Function.iterate_add_apply,
      Function.iterate_add_apply collatzStep r j,same]
  rw [m,l,oddMoves_add,oddMoves_add,moves,same];omega

/-- Choose the largest remaining weight. Its sender would have to be
strictly heavier, even if a different sender was used for every target. -/
theorem Cover.stopped (ok : Cover F A B h) (pos : 0<A) (natural : ∀ x ∈ F, 0<x)
    (jump : 0<d) (scale : Ratio A B d) :
    ∀ y ∈ F, 3*d≤h ∧ Loop ((collatzStep^[h-3*d]) y) := by
  intro y hy
  let b := h-3*d
  obtain ⟨v,hv,largest⟩ := Finset.exists_max_image F (weight b) ⟨y,hy⟩
  obtain ⟨x,hx,edge⟩ := ok v hv
  obtain ⟨bound,same,cnt⟩ := edge.last pos scale
  refine ⟨bound,?_⟩
  by_contra outside
  have lt := (weight_pos (natural y hy)).mpr outside
  have bad := (weight_pos (natural v hv)).mp (lt.trans_le (largest y hy))
  have len : h=b+3*d := by unfold b;omega
  change (collatzStep^[h]) x=(collatzStep^[b]) v at same
  change oddMoves x h=oddMoves v b+d at cnt
  have hm : (collatzStep^[b+3*d]) x=(collatzStep^[b]) v := by rw [←len,same]
  have hc : oddMoves x (b+3*d)=oddMoves v b+d := by rw [←len,cnt]
  exact (decreases (natural x hx) jump hm hc bad).not_ge (largest x hx)

end CollatzMarks.IntervalMap
