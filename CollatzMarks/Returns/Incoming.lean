import CollatzMarks.Returns.SixReturns

/-! Read actual predecessors in the six-shape relation only.
Enumeration preserves the two separate counts. -/
namespace CollatzMarks.SixReturns

open Wide

abbrev Entry := ℕ × ℕ × ℕ

def one (w : ℕ) (i : Fin 6) : List Entry :=
  let c := shape i
  let orig := Origin.decode w
  let a := (orig.getD (0,0)).1 / c.stride
  let s := (orig.getD (0,0)).2 - c.shift
  if orig = some (c.old a, s+c.shift) then
    [(c.start a, c.k+s+2, c.h+s+1)]
  else []

def incoming (w : ℕ) := (List.finRange 6).flatMap (one w)

theorem incoming_iff (q b h w : ℕ) : (q,b,h) ∈ incoming w ↔ Edge q b h w := by
  rw [incoming,List.mem_flatMap]
  constructor
  · rintro ⟨i,_,mem⟩
    unfold one at mem
    dsimp only at mem
    split at mem
    · next ok =>
      obtain ⟨rfl,rfl,rfl⟩ := (show q=_ ∧ b=_ ∧ h=_ from
        (by simpa only [List.mem_singleton,Prod.mk.injEq] using mem))
      exact edge ((inverse i _ _ _).mpr ok)
    · simp at mem
  · rintro ⟨i,a,s,rfl,rfl,rfl,yes⟩
    have small : (shape i).base < (shape i).stride := by fin_cases i <;> decide
    have div : (shape i).old a / (shape i).stride = a := by
      rw [Shape.old,Nat.mul_add_div (by omega),Nat.div_eq_of_lt small,Nat.add_zero]
    refine ⟨i,List.mem_finRange i,?_⟩
    unfold one
    rw [(inverse i a s w).mp yes]
    simp only [Option.getD_some,div,Nat.add_sub_cancel,if_true,List.mem_singleton]

def back : ℕ → ℕ → List Entry
  | 0,w => [(w,0,0)]
  | k+1,w => (back k w).flatMap fun r =>
      (incoming r.1).map fun p => (p.1,p.2.1+r.2.1,p.2.2+r.2.2)

theorem back_iff (k w q b h : ℕ) : (q,b,h) ∈ back k w ↔ Path q k b h w := by
  induction k generalizing q b h with
  | zero =>
    constructor
    · intro m
      simp only [back,List.mem_singleton,Prod.mk.injEq] at m
      obtain ⟨rfl,rfl,rfl⟩ := m
      exact .stop _
    · intro p
      cases p
      exact List.mem_singleton.mpr rfl
  | succ k ih =>
    rw [back,List.mem_flatMap]
    constructor
    · rintro ⟨⟨x,u,v⟩,tail,m⟩
      obtain ⟨⟨a,i,j⟩,start,e⟩ := List.mem_map.mp m
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      exact .step ((incoming_iff _ _ _ _).mp start) ((ih _ _ _).mp tail)
    · intro p
      cases p with
      | @step _ b h x _ u v _ start rest =>
        exact ⟨(x,u,v),(ih _ _ _).mpr rest,
          List.mem_map.mpr ⟨(_,b,h),(incoming_iff _ _ _ _).mpr start,rfl⟩⟩

theorem three :
    back 6 (target 0) = [(71095025821956,43,17),(first 0,50,21),(second 0,50,21)] := by
  decide +kernel

private theorem split_edge {i : Fin 6} {a s w : ℕ} (h : (shape i).Lands a s w) :
    let c := shape i
    let b := c.k+s+2
    let g := c.h+s+1
    Edge (c.start a%2^b) b g (w%3^g) ∧ c.start a/2^b=w/3^g := by
  let c := shape i
  let b := c.k+s+2
  let g := c.h+s+1
  let t := a/2^(s+2)
  let r := a%2^(s+2)
  have low : r<2^(s+2) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have eq : r+2^(s+2)*t=a := Nat.mod_add_div _ _
  have sz : c.q₀<2^c.k ∧ c.v₀+1 ≤ 3^c.h*9 := by
    unfold c
    fin_cases i <;> decide
  have start : c.start r+2^b*t=c.start a := by
    unfold Shape.start b
    conv_rhs => rw [←eq]
    rw [Nat.add_assoc c.k s 2,pow_add 2 c.k]
    ring
  have small : c.start r<2^b := by
    unfold Shape.start b
    rw [Nat.add_assoc c.k s 2,pow_add 2 c.k]
    exact (Nat.add_lt_add_left sz.1 _).trans_le (by
      rw [←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ low)
  have facts := (Nat.div_mod_unique (Nat.two_pow_pos _)).mpr ⟨start,small⟩
  have main : 3^s*(c.value r+1)+2^s*(12*(3^g*t)) = 2^s*(12*w+9) := by
    refine Eq.trans ?_ h
    change _ = 3^s*(c.value a+1)
    conv_rhs => rw [←eq]
    unfold Shape.value g
    rw [pow_add 2 s,pow_succ 3,pow_add 3 c.h]
    ring
  have lower : 3^g*t ≤ w := by
    have le : 12*(3^g*t) ≤ 12*w+9 :=
      Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans_eq main) (Nat.two_pow_pos _)
    omega
  obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_le lower
  have lands : c.Lands r s u := by
    rw [eu,show 2^s*(12*(3^g*t+u)+9)=2^s*(12*u+9)+2^s*(12*(3^g*t)) by ring] at main
    exact Nat.add_right_cancel main
  have top : u<3^g := by
    have v : c.value r+1 ≤ 3^c.h*9*2^(s+2) := calc
      _ = 3^c.h*9*r+(c.v₀+1) := by unfold Shape.value;ring
      _ ≤ 3^c.h*9*r+3^c.h*9 := Nat.add_le_add_left sz.2 _
      _ ≤ _ := by rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ low
    have upper : 12*u+9 ≤ 12*3^g := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s)
      calc
        _ = 3^s*(c.value r+1) := lands.symm
        _ ≤ _ := Nat.mul_le_mul_left _ v
        _ = _ := by unfold g;rw [pow_succ 3,pow_add 3 c.h,pow_add 2];ring
    omega
  rw [Nat.add_comm] at eu
  have other := (Nat.div_mod_unique (Nat.pow_pos (by decide : 0<3) (n:=g))).mpr ⟨eu.symm,top⟩
  change Edge (c.start a%2^b) b g (w%3^g) ∧ c.start a/2^b=w/3^g
  rw [facts.1,facts.2,other.1,other.2]
  exact ⟨edge lands,rfl⟩

theorem edge_digits {q b h w : ℕ} (e : Edge q b h w) :
    Edge (q%2^b) b h (w%3^h) ∧ q/2^b=w/3^h := by
  obtain ⟨i,a,s,rfl,rfl,rfl,hit⟩ := e
  exact split_edge hit

private theorem edge_down {q b h w x z : ℕ} (e : Edge q b h w)
    (eq : q=x+2^b*z) : ∃ y, Edge x b h y ∧ w=y+3^h*z := by
  obtain ⟨low,high⟩ := edge_digits e
  rw [eq,Nat.add_mul_mod_self_left] at low
  rw [eq,Nat.add_mul_div_left _ _ (Nat.two_pow_pos b)] at high
  have hit := low.lift (x/2^b)
  rw [Nat.mod_add_div] at hit
  refine ⟨_,hit,?_⟩
  rw [Nat.add_assoc,←Nat.mul_add,high,Nat.mod_add_div]

private theorem path_down {q k b h w : ℕ} (p : Path q k b h w) (x z : ℕ)
    (eq : q=x+2^b*z) : ∃ y, Path x k b h y ∧ w=y+3^h*z := by
  induction p generalizing x z with
  | stop q =>
    refine ⟨x,.stop x,?_⟩
    simpa using eq
  | @step q b h w k u v endpt e tail ih =>
    rw [pow_add,Nat.mul_assoc] at eq
    obtain ⟨y,first,ey⟩ := edge_down e eq
    rw [Nat.mul_left_comm] at ey
    obtain ⟨a,rest,ea⟩ := ih y (3^h*z) ey
    refine ⟨_,.step first rest,?_⟩
    rwa [pow_add,Nat.mul_assoc,Nat.mul_left_comm (3^h)]

private theorem below_block {q k b h w : ℕ} (p : Path q k b h w)
    (z : ℕ) (low : q<2^b*z) : w<3^h*z := by
  induction p generalizing z with
  | stop => simpa using low
  | @step q b h w k u v endpt e tail ih =>
    rw [pow_add,Nat.mul_assoc] at low
    have bound : w/3^h < 2^u*z := by
      rw [←(edge_digits e).2,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.mul_comm]
      exact low
    have first : w < 2^u*(3^h*z) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<3)),Nat.mul_comm (2^u*z),
        Nat.mul_left_comm] at bound
      exact bound
    rw [pow_add,Nat.mul_assoc,Nat.mul_left_comm (3^h)]
    exact ih _ first

/-- A whole path transports the higher quotient unchanged. The entire
lower-digit relation is the very same path relation on two residues. -/
theorem digits (q k b h w : ℕ) :
    Path q k b h w ↔
      q/2^b=w/3^h ∧ Path (q%2^b) k b h (w%3^h) := by
  constructor
  · intro path
    obtain ⟨x,link,eq⟩ := path_down path (q%2^b) (q/2^b) (Nat.mod_add_div _ _).symm
    have small : x<3^h := by
      simpa only [Nat.mul_one] using below_block link 1
        (by rw [Nat.mul_one];exact Nat.mod_lt _ (Nat.two_pow_pos _))
    have result := (Nat.div_mod_unique (Nat.pow_pos (by decide : 0<3) (n:=h))).mpr ⟨eq.symm,small⟩
    exact ⟨result.1.symm,result.2.symm ▸ link⟩
  · rintro ⟨eq,low⟩
    have hit := low.lift (q/2^b)
    rwa [Nat.mod_add_div,eq,Nat.mod_add_div] at hit

private theorem principal (x : ℕ) :
    Path x 6 50 21 1043784234 ↔ x=first 0 ∨ x=second 0 := by
  rw [←back_iff,show 1043784234=target 0 by decide,three]
  simp

theorem exact_two (z q : ℕ) :
    Path q 6 50 21 (target z) ↔ q=first z ∨ q=second z := by
  constructor
  · intro hit
    have high : target z/3^21=3^8*z ∧ target z%3^21=1043784234 := by
      apply (Nat.div_mod_unique (Nat.pow_pos (by decide : 0<3))).mpr
      refine ⟨?_,by decide⟩
      unfold target
      ring
    obtain ⟨eq,rem⟩ := (digits _ _ _ _ _).mp hit
    rw [high.2,principal] at rem
    have e := Nat.mod_add_div q (2^50)
    rw [eq,high.1] at e
    rcases rem with a|a
    · left
      rw [a] at e
      exact e.symm.trans (by unfold first;ring)
    · right
      rw [a] at e
      exact e.symm.trans (by unfold second;ring)
  · rintro (rfl|rfl)
    · exact (same_path_data z).1
    · exact (same_path_data z).2

/-- Exactly the same two senders remain after both original screens. -/
theorem exact_checked (z q : ℕ) :
    Candidate (target z) q ↔ q=first z ∨ q=second z := by
  refine ⟨fun h => (exact_two z q).mp h.1,?_⟩
  rintro (rfl|rfl)
  · exact (candidates z).1
  · exact (candidates z).2.1

def tenth (q : ℕ) := decide (q%1024=547)

def recover (w : ℕ) (bit : Bool) :=
  (if bit then first 0 else second 0) + 2^50*(w/3^21)

/-- Read only the destination and the tenth bit. The domain of the
decoder is the specified family and the declared counts. -/
theorem recover_sender {z q : ℕ} (h : Path q 6 50 21 (target z)) :
    recover (target z) (tenth q)=q := by
  have div : target z/3^21=3^8*z := by
    rw [target,show 3^29*z=3^21*(3^8*z) by ring,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0<3)),
      Nat.div_eq_of_lt (by decide : 1043784234<3^21),Nat.zero_add]
  obtain ⟨_,_,a,b,_⟩ := input_bits z
  rcases (exact_two _ _).mp h with e|e
  · rw [e,recover,tenth,a,div]
    simp [first]
  · rw [e,recover,tenth,b,div]
    simp [second]

def CanRead (n : ℕ) :=
  ∃ (send : ℕ → Fin n) (decode : ℕ → Fin n → ℕ),
    ∀ z q, Candidate (target z) q → decode (target z) (send q)=q

theorem labels (n : ℕ) : CanRead n ↔ 2≤n := by
  constructor
  · rintro ⟨send,decode,correct⟩
    obtain ⟨one,two,_⟩ := candidates 0
    by_contra! few
    have e : send (first 0)=send (second 0) := Fin.ext (by
      have := (send (first 0)).isLt
      have := (send (second 0)).isLt
      omega)
    have bad := correct 0 _ one
    rw [e,correct 0 _ two] at bad
    exact (by decide : second 0 ≠ first 0) bad
  · intro enough
    let send (q : ℕ) : Fin n := ⟨if tenth q then 1 else 0,by split <;> omega⟩
    refine ⟨send,fun w bit => recover w (decide (bit.val=1)),?_⟩
    intro z q hit
    have eq : decide ((send q).val=1) = tenth q := by
      unfold send
      cases tenth q <;> simp
    exact (congrArg (recover _) eq).trans (recover_sender hit.1)


end CollatzMarks.SixReturns
