import CollatzMarks.HistoryPrice.Reader

/-! Different amounts of information answer "is there a cheaper
offer?" and "what is the winning minimum?". The latter can even
identify the original source on the yes domain. -/
namespace CollatzMarks.Receiver
open Origin Wide Cluster Roll

private theorem single {i j : Fin 6} {a b : ℕ} (e : (shape i).start a=(shape j).start b) :
    i=j ∧ a=b := by
  fin_cases i <;> fin_cases j <;> norm_num [shape,Shape.start] at e ⊢ <;> omega

private theorem maximal {c : Shape} {a s w : ℕ} (h : c.Lands a s w) :
    2^s ∣ c.value a+1 ∧ ¬2^(s+1) ∣ c.value a+1 := by
  unfold Shape.Lands at h
  have co : Nat.Coprime (2^s) (3^s) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  refine ⟨co.dvd_of_dvd_mul_left (show 2^s ∣ 3^s*(c.value a+1) from ⟨_,h⟩),?_⟩
  intro more
  have big : 2^(s+1) ∣ 3^s*(c.value a+1) := dvd_mul_of_dvd_right more _
  rw [h,pow_succ] at big
  have low := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) big
  omega

private theorem edge_unique {q b h w b' h' w' : ℕ} (l : Edge q b h w) (r : Edge q b' h' w') :
    w=w' := by
  obtain ⟨i,a,s,qx,_,_,one⟩ := l
  obtain ⟨j,c,t,qy,_,_,two⟩ := r
  obtain ⟨rfl,rfl⟩ := single (qx.trans qy.symm)
  obtain ⟨lo,hi⟩ := maximal one
  obtain ⟨lo',hi'⟩ := maximal two
  have same : s=t := by
    rcases lt_trichotomy s t with lt|e|gt
    · exact (hi ((pow_dvd_pow 2 lt).trans lo')).elim
    · exact e
    · exact (hi' ((pow_dvd_pow 2 gt).trans lo)).elim
  subst t
  have pair := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (one.symm.trans two)
  omega

theorem path_end {q k w b h b' h' w' : ℕ}
    (l : Path q k b h w) (r : Path q k b' h' w') : w=w' := by
  induction l generalizing b' h' w' with
  | stop => cases r;rfl
  | step a _ ih =>
    cases r with
    | step c tail =>
      obtain rfl := edge_unique a c
      exact ih tail

theorem from_gain {q d : ℕ} (ok : Cluster.retained d q) (hit : Gain q) :
    ∃ p b h, Path p 2 b h q ∧ jump (read q 0 2)=27*p+20 := by
  obtain ⟨j,le,p,b,h,path,offer⟩ := (options ..).mp (available q 0 2)
  by_cases few : j≤1
  · have old : read q 0 2 ∈ offers q 0 1 := (options ..).mpr ⟨j,few,p,b,h,path,offer⟩
    have lower := cheapest_offer old
    rw [unchanged (Cluster.both ok).2.1.1] at lower
    exact (not_lt_of_ge lower hit).elim
  have eq : j=2 := by omega
  subst j
  refine ⟨_,_,_,path,?_⟩
  rw [←offer]
  exact best_jump _

/-- On the improvement domain a reported price uniquely specifies
the exit. This does not say that an arbitrary smaller witness suffices. -/
theorem winner_injective {q p d e : ℕ} (a : Cluster.retained d q) (b : Cluster.retained e p)
    (l : Gain q) (r : Gain p) (same : read q 0 2=read p 0 2) : q=p := by
  obtain ⟨x,_,_,s,hx⟩ := from_gain a l
  obtain ⟨y,_,_,t,hy⟩ := from_gain b r
  rw [same,hy] at hx
  have eq : x=y := by omega
  subst y
  exact path_end s t

theorem joint_injective {q p d e : ℕ} (a : Cluster.retained d q) (b : Cluster.retained e p)
    (common : Gain q ↔ Gain p) (same : read q 0 2=read p 0 2) : q=p := by
  by_cases yes : Gain q
  · exact winner_injective a b yes (common.mp yes) same
  have no : ¬Gain p := mt common.mpr yes
  have stops {x z : ℕ} (ok : Cluster.retained z x) (neg : ¬Gain x) :
      jump (read x 0 2)=27*x+20 := by
    have live := (Cluster.both ok).2.1.1
    rw [(screened_iff live).mpr (mt (decision ok).mpr neg)]
    exact (Cluster.price ((exact_source ..).mp (Exit.read_source live.1))).1
  have one := stops a yes
  rw [same,stops b no] at one
  omega

end CollatzMarks.Receiver
