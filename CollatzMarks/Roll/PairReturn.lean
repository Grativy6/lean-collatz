import CollatzMarks.Thin

/-! A return on the unsolved pair after a single even input.
All equal-time statements below use ordinary, unshortened steps. -/
namespace CollatzMarks.Roll

def left (q : ℕ) := 18*q+13
def right (q : ℕ) := 3*q+2
abbrev atLeft (q d : ℕ) := (collatzStep^[d]) (left q)
abbrev atRight (q d : ℕ) := (collatzStep^[d]) (right q)

/-- A first agreement at equal clocks. Earlier unequal-time visits
are outside this definition. -/
def First (q d : ℕ) : Prop :=
  atLeft q d = atRight q d ∧ ∀ i<d, atLeft q i ≠ atRight q i

def Swap (q d w : ℕ) : Prop := atLeft q d = right w ∧ atRight q d = left w

/-- The clock on the right is one ordinary step ahead. -/
def Offset (q d v : ℕ) : Prop :=
  atLeft q d = v ∧ atRight q (d+1) = 3*v+2 ∧ v%3=2

theorem First.meet {q t : ℕ} (h : First q t) : Meet (left q) (right q) := ⟨t,t,h.1⟩

private theorem earlier {q d i : ℕ} (ne : atLeft q d ≠ atRight q d) (le : i≤d) :
    atLeft q i ≠ atRight q i := by
  intro e
  apply ne
  have h := congrArg (collatzStep^[d-i]) e
  unfold atLeft atRight at *
  rwa [←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.sub_add_cancel le] at h

theorem Swap.first {q d w t : ℕ} (h : Swap q d w) (later : First w t) :
    First q (t+d) := by
  have back (i : ℕ) (eq : atLeft q (i+d) = atRight q (i+d)) :
      atLeft w i = atRight w i := by
    have a := h.1
    have b := h.2
    unfold atLeft at a
    unfold atRight at b
    unfold atLeft atRight at eq
    rw [Function.iterate_add_apply,Function.iterate_add_apply,a,b] at eq
    exact eq.symm
  constructor
  · unfold atLeft atRight
    rw [Function.iterate_add_apply,Function.iterate_add_apply]
    exact (congrArg (collatzStep^[t]) h.1).trans
      (later.1.symm.trans (congrArg (collatzStep^[t]) h.2).symm)
  · intro i hi
    by_cases le : i≤d
    · apply earlier _ le
      rw [h.1,h.2,left,right]
      omega
    · obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show d ≤ i by omega)
      rw [e,Nat.add_comm d j]
      exact fun eq => later.2 j (by omega) (back _ eq)

theorem Swap.meet_iff {q d w : ℕ} (h : Swap q d w) :
    Meet (left q) (right q) ↔ Meet (left w) (right w) := by
  have a : Meet (left q) (right w) := ⟨d,0,h.1⟩
  have b : Meet (right q) (left w) := ⟨d,0,h.2⟩
  exact ⟨fun m => b.symm.trans (m.symm.trans a),fun m => a.trans (m.symm.trans b.symm)⟩

private theorem affine {x k z base u y : ℕ} (start : x=2^k*z+base)
    (profile : shortcutProfile k base=(u,y)) : (collatzStep^[k+u]) x=3^u*z+y := by
  have h := ordinary_profile k z base
  rw [profile] at h
  rw [start]
  exact h

theorem first_entry (a : ℕ) : Offset (16*a+4) 6 (27*a+8) := by
  refine ⟨?_,?_,by omega⟩
  · exact (affine (k:=5) (z:=9*a) (base:=85) (u:=1) (y:=8)
      (x:=left (16*a+4)) (by unfold left;ring) (by decide +kernel)).trans (by ring)
  · exact (affine (k:=4) (z:=3*a) (base:=14) (u:=3) (y:=26)
      (x:=right (16*a+4)) (by unfold right;ring) (by decide +kernel)).trans (by ring)

theorem second_entry (a : ℕ) : Offset (32*a+19) 8 (81*a+50) := by
  refine ⟨?_,?_,by omega⟩
  · exact (affine (k:=6) (z:=9*a) (base:=355) (u:=2) (y:=50)
      (x:=left (32*a+19)) (by unfold left;ring) (by decide +kernel)).trans (by ring)
  · exact (affine (k:=5) (z:=3*a) (base:=59) (u:=4) (y:=152)
      (x:=right (32*a+19)) (by unfold right;ring) (by decide +kernel)).trans (by ring)

private theorem twice {x : ℕ} (h : x%2=1) :
    (collatzStep^[2]) x = (3*x+1)/2 := by
  change collatzStep (collatzStep x) = _
  simp only [collatzStep,Nat.even_iff]
  split_ifs <;> omega

theorem Offset.odd {q d v : ℕ} (h : Offset q d v) (odd : v%2=1) :
    Offset q (d+2) ((3*v+1)/2) := by
  obtain ⟨a,b,_⟩ := h
  unfold atLeft at a
  unfold atRight at b
  refine ⟨?_,?_,by omega⟩
  · rw [atLeft,Nat.add_comm d 2,Function.iterate_add_apply,a,twice odd]
  · rw [atRight,show d+2+1=2+(d+1) by omega,Function.iterate_add_apply,b,
      twice (by omega : (3*v+2)%2=1)]
    omega

theorem Offset.hit {q d v : ℕ} (h : Offset q d v) (rem : v%4=2) : First q (d+2) := by
  have a : atLeft q (d+1)=v/2 := by
    rw [atLeft,Function.iterate_succ_apply']
    change collatzStep (atLeft q d)=_
    rw [h.1,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
  have b := h.2.1
  constructor
  · change atLeft q ((d+1)+1)=atRight q ((d+1)+1)
    rw [atLeft,atRight,Function.iterate_succ_apply' collatzStep (d+1) (left q),
      Function.iterate_succ_apply' collatzStep (d+1) (right q)]
    change collatzStep (atLeft q (d+1)) = collatzStep (atRight q (d+1))
    rw [a,b]
    simp only [collatzStep,Nat.even_iff]
    split_ifs <;> omega
  · intro i hi
    apply earlier (d:=d+1) _ (by omega)
    omega

theorem Offset.restart {q d v : ℕ} (h : Offset q d v) (rem : v%4=0) :
    ∃ w, v=12*w+8 ∧ Swap q (d+2) w := by
  have un := h.2.2
  have e : v=12*(v/12)+8 := by omega
  refine ⟨v/12,e,?_,?_⟩
  · have a := h.1
    unfold atLeft at *
    rw [Nat.add_comm d 2,Function.iterate_add_apply,a]
    change collatzStep (collatzStep v) = _
    simp only [right,collatzStep,Nat.even_iff]
    split_ifs <;> omega
  · have b := h.2.1
    unfold atRight at *
    rw [Function.iterate_succ_apply',b]
    simp only [left,collatzStep,Nat.even_iff]
    split_ifs <;> omega

/-- An arbitrarily long sequence of odd inputs preserves the offset. -/
theorem Offset.rising {q d v r u : ℕ} (h : Offset q d v) (start : v+1=2^r*u) :
    ∃ z, Offset q (d+2*r) z ∧ z+1=3^r*u := by
  induction r generalizing d v u with
  | zero =>
    refine ⟨v,h,?_⟩
    simpa using start
  | succ r ih =>
    rw [pow_succ',mul_assoc] at start
    have odd : v%2=1 := by omega
    have step : (3*v+1)/2+1=2^r*(3*u) := by
      rw [Nat.mul_left_comm]
      omega
    obtain ⟨z,off,eq⟩ := ih (h.odd odd) step
    rw [show d+2*(r+1)=d+2+2*r by omega,pow_succ,mul_assoc]
    exact ⟨z,off,eq⟩

/-- The first even v either gives the first synchronous agreement
or returns the pair in opposite order, with a new parameter. -/
theorem Offset.exit {q d v : ℕ} (h : Offset q d v) :
    ∃ r u, v+1=2^r*u ∧ Odd u ∧
      ((3^r*u%4=3 ∧ First q (d+2*r+2)) ∨
       (∃ w, 3^r*u=12*w+9 ∧ Swap q (d+2*r+2) w)) := by
  obtain ⟨r,u,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : v+1 ≠ 0)
  obtain ⟨z,off,eq⟩ := h.rising e
  have mod := Nat.odd_iff.mp ((show Odd ((3:ℕ)^r) from (by decide : Odd (3:ℕ)).pow).mul odd)
  refine ⟨r,u,e,odd,?_⟩
  by_cases last : z%4=2
  · exact Or.inl ⟨by omega,off.hit last⟩
  · obtain ⟨w,form,swap⟩ := off.restart (by omega)
    exact Or.inr ⟨w,by omega,swap⟩

theorem hit_eight (z : ℕ) : First (64*z+36) 8 := by
  have h := first_entry (4*z+2)
  rw [show 16*(4*z+2)+4=64*z+36 by ring] at h
  exact h.hit (by omega)

theorem hit_ten (z : ℕ) : First (128*z+19) 10 := by
  have h := second_entry (4*z)
  rw [show 32*(4*z)+19=128*z+19 by ring] at h
  exact h.hit (by omega)

theorem swap_eight (z : ℕ) : Swap (64*z+4) 8 (9*z) := by
  have h := first_entry (4*z)
  rw [show 16*(4*z)+4=64*z+4 by ring] at h
  obtain ⟨w,eq,swap⟩ := h.restart (by omega)
  rwa [show 9*z=w by omega]

theorem swap_ten (z : ℕ) : Swap (128*z+83) 10 (27*z+17) := by
  have h := second_entry (4*z+2)
  rw [show 32*(4*z+2)+19=128*z+83 by ring] at h
  obtain ⟨w,eq,swap⟩ := h.restart (by omega)
  rwa [show 27*z+17=w by omega]

/-- Each application of q = 64*z+4 sends 55*q+36 to 9/64 of its old
value. The last five powers of two select the meeting class. -/
theorem scheduled {q r u : ℕ} (odd : Odd u) (exactPower : 55*q+36=2^(6*r+5)*u) :
    First q (8*(r+1)) := by
  induction r generalizing q u with
  | zero =>
    obtain ⟨v,hv⟩ := odd
    norm_num at exactPower
    rw [show q=64*(q/64)+36 by omega]
    exact hit_eight _
  | succ r ih =>
    rw [show 6*(r+1)+5=6+(6*r+5) by omega,pow_add,mul_assoc] at exactPower
    norm_num only [show (2:ℕ)^6=64 by decide] at exactPower
    let z := q/64
    have eq : q=64*z+4 := by dsimp [z];omega
    have new : 55*(9*z)+36=2^(6*r+5)*(9*u) := by
      rw [Nat.mul_left_comm (2^(6*r+5)) 9 u]
      omega
    have reached := ih ((by decide : Odd (9:ℕ)).mul odd) new
    rw [eq,show 8*(r+1+1)=8*(r+1)+8 by omega]
    exact (swap_eight z).first reached

open private shift_multiple from CollatzMarks.DeepAncestors

/-- Every scheduled time is attained on an entire congruence class.
The lower bound on q is free. -/
theorem progression (r bound : ℕ) :
    ∃ a ≥ bound, ∀ z : ℕ, First (a+2^(6*r+6)*z) (8*(r+1)) := by
  let l := 6*r+5
  let m := 2^(l+1)
  have pos : 0<m := Nat.two_pow_pos _
  have cop : Nat.Coprime 55 m := (by decide : Nat.Coprime 55 2).pow_right _
  obtain ⟨w,hw⟩ := shift_multiple cop pos (36+2^l)
  have res : 55*w+36 ≡ 2^l [MOD m] := by
    apply Nat.ModEq.add_right_cancel' (2^l)
    rw [Nat.add_assoc,Nat.add_comm (55*w),←Nat.mul_two,←pow_succ]
    exact (Nat.modEq_zero_iff_dvd.mpr hw).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
  refine ⟨w+m*bound,(Nat.le_mul_of_pos_left _ pos).trans (Nat.le_add_left _ _),fun z => ?_⟩
  let q := w+m*bound+m*z
  have same : q ≡ w [MOD m] :=
    (show q ≡ w+m*bound [MOD m] from Nat.add_mul_mod_self_left _ _ _).trans
      (show w+m*bound ≡ w [MOD m] from Nat.add_mul_mod_self_left _ _ _)
  have rem : (55*q+36)%m=2^l :=
    Eq.trans (show (55*q+36)%m=2^l%m from ((same.mul_left 55).add_right 36).trans res)
      (Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide : 1<2) (Nat.lt_succ_self l)))
  have eq := Nat.mod_add_div (55*q+36) m
  rw [rem] at eq
  change First q (8*(r+1))
  apply scheduled (u:=2*((55*q+36)/m)+1) ⟨_,rfl⟩
  change 55*q+36=2^l*(2*((55*q+36)/m)+1)
  conv_lhs => rw [←eq]
  rw [show m=2^l*2 by unfold m;rw [pow_succ]]
  ring

/-- An ordinary clock i has slope 6^a / 2^i and a bounded remainder. -/
private theorem ordinary_line (x i : ℕ) :
    ∃ a c : ℕ, a ≤ i ∧ c+2^i ≤ 6^i ∧
      2^i*((collatzStep^[i]) x)=6^a*x+c := by
  induction i with
  | zero => exact ⟨0,0,le_rfl,by decide,by simp⟩
  | succ i ih =>
    obtain ⟨a,c,le,small,eq⟩ := ih
    let y := (collatzStep^[i]) x
    change 2^i*y=6^a*x+c at eq
    rw [Function.iterate_succ_apply']
    by_cases even : y%2=0
    · refine ⟨a,c,by omega,by rw [pow_succ,pow_succ];omega,?_⟩
      change 2^(i+1)*collatzStep y=_
      rw [pow_succ,mul_assoc,show 2*collatzStep y=y by
        rw [collatzStep,if_pos (Nat.even_iff.mpr even)];omega,eq]
    · refine ⟨a+1,6*c+2^(i+1),by omega,by simp only [pow_succ];omega,?_⟩
      change 2^(i+1)*collatzStep y=_
      rw [collatzStep,if_neg (by rwa [Nat.even_iff]),pow_succ 6]
      calc
        _ = 6*(2^i*y)+2^(i+1) := by rw [pow_succ];ring
        _ = _ := by rw [eq];ring

private theorem no_extra {a b i j : ℕ} (lt : a<b) (eq : 6^a*2^j=6^b*2^i) : False := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le lt
  rw [e,show a.succ+d=a+(d+1) by omega,pow_add,mul_assoc] at eq
  have h := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<6)) eq
  have div : 3∣2^j := by
    rw [h,pow_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : (3:ℕ)∣6) _) _
  have cop : Nat.Coprime 3 (2^j) := (by decide : Nat.Coprime 3 2).pow_right _
  have := cop.dvd_of_dvd_mul_left (show 3∣2^j*1 by rwa [mul_one])
  omega

private theorem unique_time {a b i j : ℕ} (eq : 6^a*2^j=6^b*2^i) : i=j := by
  have same : a=b := le_antisymm (le_of_not_gt fun lt => no_extra lt eq.symm)
    (le_of_not_gt fun lt => no_extra lt eq)
  rw [same] at eq
  exact (Nat.pow_right_injective (by decide : 2≤2))
    (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<6)) eq.symm)

/-- When both clocks are short compared to the parameter, an affine
intersection cannot be accidental. Equal slopes force equal ordinary
clocks for this pair. -/
theorem clocks_equal {q i j D : ℕ} (large : 2*12^D ≤ right q) (hi : i≤D) (hj : j≤D)
    (meet : atLeft q i = atRight q j) : i=j := by
  let x := right q
  have pos : 0<x := by unfold x right;omega
  obtain ⟨a,c,ha,ca,eqA⟩ := ordinary_line (left q) i
  obtain ⟨b,d,_,db,eqB⟩ := ordinary_line (right q) j
  have powA : 6^i*2^j ≤ 12^D := by
    rw [show (12:ℕ)=6*2 by decide,mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
      (Nat.pow_le_pow_right (by decide) hj)
  have powB : 6^j*2^i ≤ 12^D := by
    rw [show (12:ℕ)=6*2 by decide,mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hj)
      (Nat.pow_le_pow_right (by decide) hi)
  have smallA : (6^a+c)*2^j < x := by
    have := Nat.pow_le_pow_right (by decide : 0<6) ha
    have posI := Nat.two_pow_pos i
    calc
      _ < (2*6^i)*2^j := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos j)
      _ = 2*(6^i*2^j) := Nat.mul_assoc _ _ _
      _ ≤ _ := (Nat.mul_le_mul_left _ powA).trans large
  have smallB : d*2^i < x := by
    have posJ := Nat.two_pow_pos j
    have := (Nat.mul_lt_mul_of_pos_right (show d<6^j by omega) (Nat.two_pow_pos i)).trans_le powB
    exact this.trans_le ((Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans large)
  let value := 2^i*2^j*atLeft q i
  have leftSide : (6^a+c)*2^j+x*(6^(a+1)*2^j)=value := by
    have form : left q=6*x+1 := by unfold left x right;ring
    have ea : 2^i*atLeft q i = 6^a*(6*x+1)+c := eqA.trans (by rw [form])
    calc
      _ = (6^a*(6*x+1)+c)*2^j := by rw [pow_succ];ring
      _ = _ := by rw [←ea]; unfold value;ring
  have rightSide : d*2^i + x*(6^b*2^i)=value := by
    change 2^j*atRight q j = 6^b*x+d at eqB
    calc
      _ = (6^b*x+d)*2^i := by ring
      _ = _ := by rw [←eqB,←meet];unfold value;ring
  have f := (Nat.div_mod_unique pos).mpr ⟨leftSide,smallA⟩
  have g := (Nat.div_mod_unique pos).mpr ⟨rightSide,smallB⟩
  exact unique_time (f.1.symm.trans g.1)

/-- In this subprogression the first simultaneous time is also the
first possible maximum of the two clocks. -/
theorem exact_deadline (r : ℕ) :
    let D := 8*(r+1)
    ∃ a, ∀ z : ℕ, let q := a+2^(6*r+6)*z
      ∀ i ≤ D, ∀ j ≤ D, atLeft q i = atRight q j ↔ i=D ∧ j=D := by
  let D := 8*(r+1)
  obtain ⟨a,lo,all⟩ := progression r (2*12^D)
  refine ⟨a,fun z => ?_⟩
  let q := a+2^(6*r+6)*z
  have high : 2*12^D ≤ right q := by unfold right q;omega
  have first : First q D := all z
  change ∀ i ≤ D, ∀ j ≤ D, atLeft q i=atRight q j ↔ i=D ∧ j=D
  intro i hi j hj
  constructor
  · intro eq
    have same := clocks_equal high hi hj eq
    subst j
    exact ⟨le_antisymm hi (le_of_not_gt fun lt => first.2 i lt eq),
      le_antisymm hi (le_of_not_gt fun lt => first.2 i lt eq)⟩
  · rintro ⟨rfl,rfl⟩
    exact first.1

theorem examples : First 36 8 ∧ First 260 16 ∧
    atLeft 260 8=right 36 ∧ atRight 260 8=left 36 ∧ atLeft 260 16=94 := by
  exact ⟨hit_eight 0,(swap_eight 4).first (hit_eight 0),by decide +kernel,
    by decide +kernel,by decide +kernel⟩

/-- The two residue families may return to a larger parameter only
after sufficiently many odd steps. Keep the two long-run exceptions. -/
def Keep (q : ℕ) : Prop :=
  (q%16=4 → q%512=340) ∧ (q%32=19 → q%512=435)

instance (q : ℕ) : Decidable (Keep q) := by unfold Keep;infer_instance

def Reduces (q : ℕ) : Prop :=
  Meet (left q) (right q) ∨ ∃ w<q, ∃ d, Swap q d w

theorem reduce_first (a : ℕ) (short : (16*a+4)%512 ≠ 340) : Reduces (16*a+4) := by
  obtain ⟨r,u,fac,_,last⟩ := (first_entry a).exit
  have bound : r<5 := by
    by_contra! high
    have factor : 32 ∣ 27*a+8+1 := by
      rw [fac]
      exact (show 2^5 ∣ 2^r from pow_dvd_pow _ high).trans (dvd_mul_right _ _)
    omega
  rcases last with ⟨_,hit⟩ | ⟨w,step,swap⟩
  · exact Or.inl hit.meet
  · refine Or.inr ⟨w,?_,_,swap⟩
    interval_cases r <;> norm_num at fac step <;> omega

theorem reduce_second (a : ℕ) (short : (32*a+19)%512 ≠ 435) : Reduces (32*a+19) := by
  obtain ⟨r,u,fac,_,last⟩ := (second_entry a).exit
  have bound : r<4 := by
    by_contra! high
    have factor : 16 ∣ 81*a+50+1 := by
      rw [fac]
      exact (show 2^4 ∣ 2^r from pow_dvd_pow _ high).trans (dvd_mul_right _ _)
    omega
  rcases last with ⟨_,hit⟩ | ⟨w,step,swap⟩
  · exact Or.inl hit.meet
  · refine Or.inr ⟨w,?_,_,swap⟩
    interval_cases r <;> norm_num at fac step <;> omega

theorem reduce (q : ℕ) (remove : ¬Keep q) : Reduces q := by
  unfold Keep at remove
  by_cases a : q%16=4
  · have short : q%512≠340 := by omega
    obtain ⟨u,rfl⟩ : ∃ u, q=16*u+4 := ⟨q/16,by omega⟩
    exact reduce_first u short
  · have short : q%512≠435 := by omega
    obtain ⟨u,rfl⟩ : ∃ u, q=32*u+19 := ⟨q/32,by omega⟩
    exact reduce_second u short

/-- All pair meetings follow by strong induction from the retained
residues. A return reverses the two sides, so symmetry is essential. -/
theorem pairs_iff :
    (∀ q, Meet (left q) (right q)) ↔ ∀ q, Keep q → Meet (left q) (right q) := by
  refine ⟨fun all q _ => all q,fun kept q => ?_⟩
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases ok : Keep q
    · exact kept q ok
    rcases reduce q ok with hit | ⟨w,small,d,swap⟩
    · exact hit
    · exact swap.meet_iff.mpr (ih w small)

theorem periodic (q : ℕ) : Keep q ↔ Keep (q%512) := by
  unfold Keep
  omega

theorem count : ((Finset.range 512).filter Keep).card = 466 := by decide +kernel

end CollatzMarks.Roll
