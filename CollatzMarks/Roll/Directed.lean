import CollatzMarks.Roll.PairReturn
import CollatzMarks.RunPair

/-! A directed reduction for the pair left by the first single even.
Use the time left on a convergent trajectory, even if q increases. -/
namespace CollatzMarks.Roll

/-- A parameter with neither entry into the offset calculation. -/
def Outside (q : ℕ) := q%16≠4 ∧ q%32≠19

/-- The two exact return formulas from the ordinary-clock calculation.
Parameter r counts odd inputs on the offset, not ordinary steps. -/
inductive Return : ℕ → ℕ → ℕ → Prop where
  | a (a r u w : ℕ) (start : 27*a+9 = 2^r*u) (exit : 3^r*u=12*w+9) :
      Return (16*a+4) (8+2*r) w
  | b (b r u w : ℕ) (start : 81*b+51 = 2^r*u) (exit : 3^r*u=12*w+9) :
      Return (32*b+19) (10+2*r) w

theorem Return.cost {q d w : ℕ} (edge : Return q d w) : 8≤d := by
  cases edge <;> omega

private theorem from_offset {q d v r u w : ℕ} (offset : Offset q d v)
    (start : v+1=2^r*u) (exit : 3^r*u=12*w+9) : Swap q (d+2*r+2) w := by
  obtain ⟨z,next,h⟩ := offset.rising start
  obtain ⟨p,eq,swap⟩ := next.restart (by omega)
  rwa [show w=p by omega]

theorem Return.swap {q d w : ℕ} (edge : Return q d w) : Swap q d w := by
  cases edge with
  | a a r u w start exit =>
    rw [show 8+2*r=6+2*r+2 by omega]
    exact from_offset (first_entry a) start exit
  | b b r u w start exit =>
    rw [show 10+2*r=8+2*r+2 by omega]
    exact from_offset (second_entry b) start exit

theorem outcome {q : ℕ} (inside : ¬Outside q) :
    Meet (left q) (right q) ∨ ∃ d w, Return q d w := by
  by_cases first : q%16=4
  · obtain ⟨a,rfl⟩ : ∃ a, q=16*a+4 := ⟨q/16,by omega⟩
    obtain ⟨r,u,fac,_,hit|restart⟩ := (first_entry a).exit
    · exact Or.inl hit.2.meet
    · obtain ⟨w,h,_⟩ := restart
      exact Or.inr ⟨_,_,Return.a a r u w fac h⟩
  · unfold Outside at inside
    obtain ⟨b,rfl⟩ : ∃ b, q=32*b+19 := ⟨q/32,by omega⟩
    obtain ⟨r,u,fac,_,hit|restart⟩ := (second_entry b).exit
    · exact Or.inl hit.2.meet
    · obtain ⟨w,h,_⟩ := restart
      exact Or.inr ⟨_,_,Return.b b r u w fac h⟩

/-- Exactly the possible new parameters, before any test of convergence. -/
def Landing (w : ℕ) : Prop :=
  w%27=17 ∨ ∃ r h : ℕ, 4*w+3=3^(r+1)*h ∧ (2^r*h)%3=1

theorem Return.landing {q d w : ℕ} (edge : Return q d w) : Landing w := by
  cases edge with
  | a a r u w start exit =>
    have div : 9 ∣ u := by
      apply ((by decide : Nat.Coprime 9 2).pow_right r).dvd_of_dvd_mul_left
      rw [←start]
      omega
    obtain ⟨h,rfl⟩ := div
    rw [Nat.mul_left_comm (2^r)] at start
    rw [Nat.mul_left_comm (3^r)] at exit
    exact Or.inr ⟨r,h,by rw [pow_succ',mul_assoc];omega,by omega⟩
  | b b r u w start exit =>
    cases r with
    | zero =>
      simp only [pow_zero,one_mul] at start exit
      exact Or.inl (by omega)
    | succ r =>
      have div : 3 ∣ u := by
        apply ((by decide : Nat.Coprime 3 2).pow_right (r+1)).dvd_of_dvd_mul_left
        rw [←start]
        omega
      obtain ⟨h,rfl⟩ := div
      rw [Nat.mul_left_comm (2^(r+1)),pow_succ' 2 r,mul_assoc 2] at start
      rw [Nat.mul_left_comm (3^(r+1))] at exit
      exact Or.inr ⟨r,h,by omega,by omega⟩

theorem landing_iff (w : ℕ) : Landing w ↔ ∃ q d, Return q d w := by
  constructor
  · rintro (rem|⟨r,h,eq,mod⟩)
    · refine ⟨_,_,Return.b (4*(w/27)+2) 0 (12*w+9) w ?_ (by simp)⟩
      simp only [pow_zero,one_mul]
      omega
    · refine ⟨_,_,Return.a ((2^r*h)/3) r (9*h) w ?_ ?_⟩
      · rw [Nat.mul_left_comm (2^r)]
        omega
      · rw [Nat.mul_left_comm (3^r)]
        rw [pow_succ' 3 r,mul_assoc] at eq
        omega
  · rintro ⟨_,_,edge⟩
    exact edge.landing

theorem landing_mod {w : ℕ} (h : Landing w) :
    w%27=0 ∨ w%27=6 ∨ w%27=9 ∨ w%27=17 ∨ w%27=18 ∨ w%27=24 := by
  rcases h with he | ⟨r,x,eq,mod⟩
  · omega
  rcases r with _|(_|r)
  · norm_num at eq mod
    omega
  · norm_num at eq mod
    omega
  · rw [show r.succ.succ+1=3+r by omega,pow_add,Nat.mul_assoc] at eq
    norm_num at eq
    omega

/-- The time t witnesses only the side that actually reaches one.
A reverse discrepancy may be inherited after one return. -/
def SplitAt (q t : ℕ) : Prop :=
  (atRight q t=1 ∧ ¬ReachesOne (left q)) ∨
  (Landing q ∧ atLeft q t=1 ∧ ¬ReachesOne (right q))

theorem SplitAt.positive {q t : ℕ} (h : SplitAt q t) : 0<t := by
  by_contra! ne
  rw [show t=0 by omega] at h
  change (right q=1 ∧ _) ∨ (_ ∧ left q=1 ∧ _) at h
  unfold left right at h
  omega

theorem SplitAt.apart {q t : ℕ} (h : SplitAt q t) : ¬Meet (left q) (right q) := by
  intro meet
  rcases h with ⟨yes,no⟩|⟨_,yes,no⟩
  · exact no (meet.reachesOne_iff.mpr ⟨t,yes⟩)
  · exact no (meet.reachesOne_iff.mp ⟨t,yes⟩)

private theorem before {x y t d : ℕ} (hit : (collatzStep^[t]) x=1)
    (later : (collatzStep^[d]) x=y) (big : 4<y) : d<t := by
  by_contra! le
  have h : (collatzStep^[d-t]) 1=y := by
    rw [←hit,←Function.iterate_add_apply,Nat.sub_add_cancel le,later]
  exact Reverse.loop_avoids big _ h

private theorem after {x y t d : ℕ} (hit : (collatzStep^[t]) x=1)
    (step : (collatzStep^[d]) x=y) (lt : d<t) : (collatzStep^[t-d]) y=1 := by
  rw [←step,←Function.iterate_add_apply,Nat.sub_add_cancel lt.le,hit]

private theorem failed {x y d : ℕ} (no : ¬ReachesOne x)
    (step : (collatzStep^[d]) x=y) : ¬ReachesOne y := by
  rw [←step,reachesOne_iterate_iff]
  exact no

/-- A return may increase the parameter. It must strictly decrease
the time remaining on the converging trajectory in a discrepancy. -/
theorem Return.follow {q w d t : ℕ} (edge : Return q d w) (h : SplitAt q t) :
    d<t ∧ SplitAt w (t-d) := by
  obtain ⟨a,b⟩ := edge.swap
  rcases h with ⟨yes,no⟩ | ⟨_,yes,no⟩
  · have lt := before yes b (by unfold left;omega)
    exact ⟨lt,Or.inr ⟨edge.landing,after yes b lt,failed no a⟩⟩
  · have bad := failed no b
    have pos : w≠0 := by
      rintro rfl
      exact bad ⟨9,by decide +kernel⟩
    have lt := before yes a (by unfold right;omega)
    exact ⟨lt,Or.inl ⟨after yes a lt,bad⟩⟩

/-- A chain records its number of swaps and its elapsed ordinary time. -/
inductive Chain : ℕ → ℕ → ℕ → ℕ → Prop where
  | stay (q : ℕ) : Chain q 0 0 q
  | cons {q v w d k u : ℕ} : Return q d v → Chain v k u w → Chain q (k+1) (d+u) w

theorem Chain.cost {q w k d : ℕ} (h : Chain q k d w) : 8*k≤d := by
  induction h with
  | stay => simp
  | cons edge _ ih => have := edge.cost;omega

theorem Chain.budget {q w k d t : ℕ} (path : Chain q k d w) (h : SplitAt q t) :
    d<t ∧ SplitAt w (t-d) := by
  induction path generalizing t with
  | stay => exact ⟨h.positive,h⟩
  | @cons q v w d k u edge _ ih =>
    obtain ⟨lt,next⟩ := edge.follow h
    obtain ⟨short,last⟩ := ih next
    exact ⟨by omega,by rw [←Nat.sub_sub];exact last⟩

/-- A discrepancy would have to leave both offset classes in finitely
many returns, with at least one step left on the convergent side. -/
theorem escape {q t : ℕ} (h : SplitAt q t) :
    ∃ k d w, Chain q k d w ∧ Outside w ∧ 8*k≤d ∧ d<t ∧ SplitAt w (t-d) := by
  induction t using Nat.strongRecOn generalizing q with
  | ind t ih =>
    by_cases out : Outside q
    · exact ⟨0,0,q,.stay _,out,le_rfl,h.positive,h⟩
    rcases outcome out with hit|⟨d,v,edge⟩
    · exact False.elim (h.apart hit)
    obtain ⟨lt,next⟩ := edge.follow h
    have pos := edge.cost
    obtain ⟨k,u,w,tail,last,_⟩ := ih (t-d) (by omega) next
    have chain := Chain.cons edge tail
    exact ⟨_,_,w,chain,last,chain.cost,chain.budget h⟩

/-- The reverse question is needed only on actual landing parameters. -/
def Required (q : ℕ) : Prop :=
  (ReachesOne (right q) → ReachesOne (left q)) ∧
  (Landing q → ReachesOne (left q) → ReachesOne (right q))

theorem directed_iff : CollatzTarget ↔ ∀ q, Outside q → Required q := by
  constructor
  · intro all q _
    exact ⟨fun _ => all _ (by unfold left;omega),fun _ _ => all _ (by unfold right;omega)⟩
  · intro check
    apply RunPair.collatz_iff_transfer.mpr
    intro q yes
    by_contra no
    obtain ⟨t,hit⟩ := yes
    have split : SplitAt q t := Or.inl ⟨hit,no⟩
    obtain ⟨_,_,w,_,out,_,_,last⟩ := escape split
    rcases last with ⟨one,bad⟩|⟨land,one,bad⟩
    · exact bad ((check w out).1 ⟨_,one⟩)
    · exact bad ((check w out).2 land ⟨_,one⟩)

theorem outside_iff : CollatzTarget ↔ ∀ q, Outside q → Meet (left q) (right q) := by
  constructor
  · exact fun all q _ => RunPair.collatz_iff_pairs.mp all q
  · intro h
    apply directed_iff.mpr
    intro q out
    have e := (h q out).reachesOne_iff
    exact ⟨e.mpr,fun _ => e.mp⟩

instance (q : ℕ) : Decidable (Outside q) := by unfold Outside;infer_instance

theorem outside_periodic (q : ℕ) : Outside q ↔ Outside (q%32) := by
  unfold Outside
  omega

theorem outside_count : ((Finset.range 32).filter Outside).card=29 := by decide +kernel

/-- The residue check alone is weaker than Landing, even outside
both offset classes. These two numbers agree modulo 27. -/
theorem distinguishing : Outside 6 ∧ Outside 33 ∧ 6%27=33%27 ∧ Landing 6 ∧ ¬Landing 33 := by
  refine ⟨by decide,by decide,by decide,Or.inr ⟨2,1,by decide,by decide⟩,?_⟩
  rintro (h|⟨r,x,eq,mod⟩)
  · omega
  have lt : r<3 := by
    by_contra! big
    have div : 3^4 ∣ 4*33+3 := by
      rw [eq]
      exact (pow_dvd_pow 3 (by omega : 4≤r+1)).trans (dvd_mul_right _ _)
    exact (by decide : ¬ (3^4 ∣ 4*33+3)) div
  interval_cases r <;> norm_num at eq mod <;> omega

/-- Both exceptional residues in the older 512-class reduction
admit a genuine swap to a *larger* parameter at the same clock. -/
theorem increasingA (a : ℕ) : Return (2048*a+1876) 18 (2187*a+2004) := by
  rw [show 2048*a+1876=16*(128*a+117)+4 by ring]
  exact Return.a _ 5 (108*a+99) _ (by ring) (by ring)

theorem increasingB (b : ℕ) : Return (2048*b+435) 18 (2187*b+465) := by
  rw [show 2048*b+435=32*(64*b+13)+19 by ring]
  exact Return.b _ 4 (324*b+69) _ (by ring) (by ring)

end CollatzMarks.Roll
