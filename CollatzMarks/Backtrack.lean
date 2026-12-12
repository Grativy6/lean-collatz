import CollatzMarks.Roll.Directed
import CollatzMarks.PairGate

/-! Invert a trace of Room B's two offset returns. A destination
determines the source up to one parity bit. If the duration was
recorded, no other bit is needed. -/
namespace CollatzMarks.Roll
open Origin

theorem reverse_a (a s w : ℕ) :
    (∃ u, 27*a+9 = 2^s*u ∧ 3^s*u = 12*w+9) ↔
      decode w=some (24*a+7,s+1) := by
  rw [exact_source]
  constructor
  · rintro ⟨u,e,f⟩
    have dv : 9 ∣ u := by
      apply ((by decide : Nat.Coprime 9 2).pow_right s).dvd_of_dvd_mul_left
      rw [←e]
      omega
    obtain ⟨v,rfl⟩ := dv
    rw [Nat.mul_left_comm (2^s)] at e
    rw [Nat.mul_left_comm (3^s)] at f
    refine ⟨Or.inl (by omega),v,?_,?_⟩
    · rw [pow_succ',Nat.mul_assoc];omega
    · rw [show s+1+2=3+s by omega,pow_add,Nat.mul_assoc];omega
  · rintro ⟨_,v,f,e⟩
    rw [show s+1+2=3+s by omega,pow_add,Nat.mul_assoc] at e
    rw [pow_succ',Nat.mul_assoc] at f
    refine ⟨9*v,?_,?_⟩ <;> rw [Nat.mul_left_comm] <;> omega

theorem reverse_b (a s w : ℕ) :
    (∃ u, 81*a+51 = 2^s*u ∧ 3^s*u = 12*w+9) ↔
      decode w=some (108*a+67,s) := by
  rw [exact_source]
  constructor
  · rintro ⟨u,e,f⟩
    have dv : 3 ∣ u := by
      apply ((by decide : Nat.Coprime 3 2).pow_right s).dvd_of_dvd_mul_left
      rw [←e]
      omega
    obtain ⟨v,rfl⟩ := dv
    rw [Nat.mul_left_comm (2^s)] at e
    rw [Nat.mul_left_comm (3^s)] at f
    refine ⟨Or.inl (by omega),v,by omega,?_⟩
    rw [Nat.add_comm s 2,pow_add,Nat.mul_assoc];omega
  · rintro ⟨_,v,f,e⟩
    rw [Nat.add_comm s 2,pow_add,Nat.mul_assoc] at e
    refine ⟨3*v,?_,?_⟩ <;> rw [Nat.mul_left_comm] <;> omega

/-- The only two possible senders for a known destination. -/
def incoming (n r q d : ℕ) :=
  (n%24=7 ∧ 0<r ∧ 2*n=3*q+2 ∧ d=6+2*r) ∨
  (n%108=67 ∧ 8*n=27*q+23 ∧ d=10+2*r)

theorem return_iff (q d w : ℕ) :
    Return q d w ↔ ∃ n r, decode w=some (n,r) ∧ incoming n r q d := by
  constructor
  · intro edge
    cases edge with
    | a a s u w x y =>
      exact ⟨_,_,(reverse_a a s w).mp ⟨u,x,y⟩,Or.inl (by omega)⟩
    | b a s u w x y =>
      exact ⟨_,_,(reverse_b a s w).mp ⟨u,x,y⟩,Or.inr (by omega)⟩
  · rintro ⟨n,r,dec,ha|hb⟩
    · obtain ⟨a,rfl⟩ : ∃ a, n=24*a+7 := ⟨n/24,by omega⟩
      obtain ⟨s,rfl⟩ : ∃ s, r=s+1 := ⟨r-1,by omega⟩
      obtain ⟨u,e,f⟩ := (reverse_a a s w).mpr dec
      rw [show q=16*a+4 by omega,show d=8+2*s by omega]
      exact .a _ _ _ _ e f
    · obtain ⟨a,rfl⟩ : ∃ a, n=108*a+67 := ⟨n/108,by omega⟩
      obtain ⟨u,e,f⟩ := (reverse_b a r w).mpr dec
      rw [show q=32*a+19 by omega,show d=10+2*r by omega]
      exact .b _ _ _ _ e f

theorem landing_decode (w : ℕ) : Landing w ↔
    ∃ n r, decode w=some (n,r) ∧ ((n%24=7 ∧ 0<r) ∨ n%108=67) := by
  rw [landing_iff]
  constructor
  · rintro ⟨q,d,h⟩
    obtain ⟨n,r,dec,incoming⟩ := (return_iff _ _ _).mp h
    exact ⟨n,r,dec,by unfold Roll.incoming at incoming; omega⟩
  · rintro ⟨n,r,h,a|b⟩
    · exact ⟨16*(n/24)+4,6+2*r,(return_iff _ _ _).mpr ⟨n,r,h,Or.inl (by omega)⟩⟩
    · exact ⟨32*(n/108)+19,10+2*r,(return_iff _ _ _).mpr ⟨n,r,h,Or.inr (by omega)⟩⟩

theorem Return.identify {q p d t w : ℕ} (a : Return q d w) (b : Return p t w) :
    q=p ∧ d=t ∨ q%2≠p%2 ∧ (d+4=t ∨ t+4=d) := by
  obtain ⟨n,r,dec,x⟩ := (return_iff _ _ _).mp a
  obtain ⟨m,s,other,y⟩ := (return_iff _ _ _).mp b
  rw [dec] at other
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj other)
  unfold incoming at *
  omega

/-- When both formulas work, they have a common scale parameter.
The first sender is 116 modulo 144 and the other is 51 modulo 64. -/
private theorem both_sources {q p d t w : ℕ} (a : Return q d w) (b : Return p t w)
    (lt : d<t) : ∃ j, q=144*j+116 ∧ p=64*j+51 := by
  obtain ⟨n,r,dec,x⟩ := (return_iff _ _ _).mp a
  obtain ⟨m,s,other,y⟩ := (return_iff _ _ _).mp b
  rw [dec] at other
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj other)
  unfold incoming at x y
  exact ⟨n/216,by omega⟩

private theorem no_two_landings {q p d t w : ℕ} (a : Return q d w) (b : Return p t w)
    (x : Landing q) (y : Landing p) : ¬d<t := by
  intro lt
  obtain ⟨j,hq,hp⟩ := both_sources a b lt
  have r := landing_mod x
  have s := landing_mod y
  omega

theorem Return.previous {q p d t w : ℕ} (a : Return q d w) (b : Return p t w)
    (x : Landing q) (y : Landing p) : q=p ∧ d=t := by
  have h := a.identify b
  have := no_two_landings a b x y
  have := no_two_landings b a y x
  omega

theorem Return.at_time {q p d w : ℕ} (a : Return q d w) (b : Return p d w) : q=p := by
  have := a.identify b
  omega

/-- Split from the last transition instead of the first. -/
theorem Chain.last {a z k t : ℕ} (h : Chain a (k+1) t z) :
    ∃ x i j, Chain a k i x ∧ Return x j z ∧ t=i+j := by
  induction k generalizing a t with
  | zero =>
    cases h with
    | cons step later =>
      cases later
      exact ⟨_,0,_,.stay _,step,by omega⟩
  | succ k ih =>
    cases h with
    | cons step later =>
      obtain ⟨x,i,j,path,hit,clock⟩ := ih later
      exact ⟨x,_,j,.cons step path,hit,by omega⟩

theorem Chain.landed {a z k t : ℕ} (h : Chain a (k+1) t z) : Landing z := by
  obtain ⟨_,_,_,_,edge,_⟩ := h.last
  exact edge.landing

theorem Chain.snoc {a z k t w d : ℕ} (h : Chain a k t z) (last : Return z d w) :
    Chain a (k+1) (t+d) w := by
  induction h with
  | stay => simpa using Chain.cons last (.stay w)
  | cons edge _ ih => simpa only [Nat.add_assoc] using Chain.cons edge (ih last)

/-- For a fixed positive swap count, either start and time agree,
or just the first transition differs. All later turns agree. -/
theorem Chain.common {q p w k d t : ℕ}
    (left : Chain q (k+1) d w) (right : Chain p (k+1) t w) :
    ∃ x i j u, Return q i x ∧ Return p j x ∧ Chain x k u w ∧ d=i+u ∧ t=j+u := by
  induction k generalizing w d t with
  | zero =>
    obtain ⟨_,_,i,path,a,ed⟩ := left.last
    obtain ⟨_,_,j,path',b,et⟩ := right.last
    cases path;cases path'
    exact ⟨w,i,j,0,a,b,.stay _,by omega⟩
  | succ k ih =>
    obtain ⟨x,i,j,old,a,ed⟩ := left.last
    obtain ⟨y,m,n,old',b,et⟩ := right.last
    obtain ⟨rfl,rfl⟩ := a.previous b old.landed old'.landed
    obtain ⟨z,l,h,u,one,two,tail,eq,eq'⟩ := ih old old'
    refine ⟨z,l,h,u+j,one,two,?_,by omega⟩
    exact tail.snoc a

theorem Chain.identify {q p w k d t : ℕ} (x : Chain q k d w) (y : Chain p k t w) :
    q=p ∧ d=t ∨ q%2≠p%2 ∧ (d+4=t ∨ t+4=d) := by
  cases k with
  | zero => cases x;cases y;omega
  | succ k =>
    obtain ⟨_,_,_,_,a,b,e,eq,eq'⟩ := x.common y
    have := a.identify b
    omega

theorem Chain.longer {q p w k l d t : ℕ} (x : Chain q k d w) (y : Chain p l t w)
    (more : k<l) : d+4≤t := by
  induction k generalizing w l d t with
  | zero =>
    cases x
    have := y.cost
    omega
  | succ k ih =>
    obtain ⟨i,rfl⟩ : ∃ i, l=i+1 := ⟨l-1,by omega⟩
    obtain ⟨a,old,u,h,first,eq⟩ := x.last
    obtain ⟨b,earlier,v,g,second,eq'⟩ := y.last
    cases k with
    | zero =>
      cases h
      have := g.cost
      have := first.identify second
      omega
    | succ k =>
      cases i with
      | zero => omega
      | succ i =>
        obtain ⟨rfl,rfl⟩ := first.previous second h.landed g.landed
        have := ih h g (by omega)
        omega

theorem Chain.at_time {q p w k l t : ℕ} (x : Chain q k t w) (y : Chain p l t w) :
    k=l ∧ q=p := by
  have e : k=l := by
    rcases lt_trichotomy k l with lt|same|gt
    · have := x.longer y lt
      omega
    · exact same
    · have := y.longer x gt
      omega
  subst l
  have := x.identify y
  omega

theorem Chain.parity {q p w k d t : ℕ} (x : Chain q k d w) (y : Chain p k t w)
    (par : q%2=p%2) : q=p ∧ d=t := by
  have := x.identify y
  omega

/-- If both possible first senders survived the original screen,
even their parity is redundant. -/
theorem Chain.screened {q p w k d t : ℕ} (x : Chain q k d w) (y : Chain p k t w)
    (a : PairGate.active q) (b : PairGate.active p) : q=p ∧ d=t := by
  cases k with
  | zero => cases x;cases y;omega
  | succ k =>
    have notFirst (z : ℕ) (hz : PairGate.active z) : ¬∃j, z=144*j+116 := by
      rintro ⟨j,rfl⟩
      have part := hz.2
      rw [if_neg (by omega : (144*j+116)%81 ≠ 60)] at part
      omega
    obtain ⟨_,_,_,_,left,right,_,ed,et⟩ := x.common y
    rcases left.identify right with ok|⟨_,h|h⟩
    · omega
    · obtain ⟨j,eq,_⟩ := both_sources left right (by omega)
      exact (notFirst q a ⟨j,eq⟩).elim
    · obtain ⟨j,eq,_⟩ := both_sources right left (by omega)
      exact (notFirst p b ⟨j,eq⟩).elim

/-- A common destination with the two possible first senders. -/
theorem twins (j : ℕ) :
    Return (1152*j+116) 10 (243*j+24) ∧ Return (512*j+51) 14 (243*j+24) := by
  constructor
  · rw [show 1152*j+116=16*(72*j+7)+4 by ring]
    exact Return.a _ 1 (972*j+99) _ (by ring) (by ring)
  · rw [show 512*j+51=32*(16*j+1)+19 by ring]
    exact Return.b _ 2 (324*j+33) _ (by ring) (by ring)

open private shift_multiple from CollatzMarks.DeepAncestors

private theorem repeated {k q : ℕ} (h : 2^(6*k) ∣ 55*q+36) :
    ∃ w, Chain q k (8*k) w := by
  induction k generalizing q with
  | zero => exact ⟨q,Chain.stay q⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := h
    rw [show 6*(k+1)=6+6*k by omega,pow_add,mul_assoc] at hu
    norm_num only [show (2:ℕ)^6=64 by decide] at hu
    obtain ⟨j,rfl⟩ : ∃ j, q=64*j+4 := ⟨q/64,by omega⟩
    have sub : 2^(6*k) ∣ 55*(9*j)+36 := by
      refine ⟨9*u,?_⟩
      rw [Nat.mul_left_comm (2^(6*k)) 9 u]
      omega
    obtain ⟨w,chain⟩ := ih sub
    have edge : Return (64*j+4) 8 (9*j) := by
      rw [show 64*j+4=16*(4*j)+4 by ring]
      exact Return.a _ 0 (108*j+9) _ (by ring) (by ring)
    rw [show 8*(k+1)=8+8*k by omega]
    exact ⟨w,Chain.cons edge chain⟩

private theorem family (k : ℕ) :
    ∃ a, ∀ t, let j := a+2^(6*k+6)*t
      (∃ w, Chain (243*j+24) k (8*k) w) ∧ First (243*j+24) (8*(k+1)) := by
  let l := 6*k+5
  have co : Nat.Coprime (55*243) (2^(l+1)) := (by decide : Nat.Coprime (55*243) 2).pow_right _
  obtain ⟨a,ha⟩ := shift_multiple co (Nat.two_pow_pos _) (55*24+36+2^l)
  refine ⟨a,fun t => ?_⟩
  let j := a+2^(l+1)*t
  let q := 243*j+24
  have dv : 2^(l+1) ∣ 55*q+36+2^l := by
    rw [show 55*q+36+2^l=55*24+36+2^l+55*243*a+2^(l+1)*(55*243*t) by unfold q j;ring]
    exact dvd_add ha (dvd_mul_right _ _)
  obtain ⟨z,hz⟩ := dv
  rw [pow_succ 2 l,mul_assoc] at hz
  have pos : 0<z := by
    by_contra! no
    rw [show z=0 by omega,Nat.mul_zero,Nat.mul_zero] at hz
    omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le pos
  have e : 55*q+36=2^l*(2*u+1) := by
    rw [show 2^l*(2*(1+u))=2^l*(2*u+1)+2^l by ring] at hz
    omega
  have h : 2^(6*k) ∣ 55*q+36 := by
    rw [e]
    exact (pow_dvd_pow 2 (by unfold l;omega : 6*k≤l)).trans (dvd_mul_right _ _)
  exact ⟨repeated h,scheduled (u:=2*u+1) ⟨u,rfl⟩ e⟩

/-- A binary ambiguity occurs at every positive length, even on
two genuine pairs whose four trajectories all converge. -/
theorem long_twins (k B : ℕ) :
    ∃ q≥B, ∃ p≥B, ∃ w, q%2=0 ∧ p%2=1 ∧
      Chain q (k+1) (10+8*k) w ∧ Chain p (k+1) (14+8*k) w ∧
      ReachesOne (left q) ∧ ReachesOne (right q) ∧
      ReachesOne (left p) ∧ ReachesOne (right p) := by
  obtain ⟨a,all⟩ := family k
  obtain ⟨t,lo,good⟩ :=
    Progression.convergent_in_every_address (6*k+6) 6 (right (243*a+24)) B
  let j := a+2^(6*k+6)*t
  have high : B≤j := lo.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
    (Nat.le_add_left _ _))
  obtain ⟨⟨w,chain⟩,first⟩ := all t
  have yes : ReachesOne (right (243*j+24)) := by
    rw [show right (243*j+24) = right (243*a+24) + 2^(6*k+6)*3^6*t by unfold right j;ring]
    exact good
  have other := first.meet.reachesOne_iff.mpr yes
  obtain ⟨l,r⟩ := twins j
  have both {q d : ℕ} (step : Return q d (243*j+24)) :
      ReachesOne (left q) ∧ ReachesOne (right q) := by
    obtain ⟨x,y⟩ := step.swap
    unfold atLeft at x
    unfold atRight at y
    rw [←reachesOne_iterate_iff (left q) d,←reachesOne_iterate_iff (right q) d,x,y]
    exact ⟨yes,other⟩
  exact ⟨1152*j+116,by omega,512*j+51,by omega,w,by omega,by omega,.cons l chain,.cons r chain,
    (both l).1,(both l).2,both r⟩

end CollatzMarks.Roll
