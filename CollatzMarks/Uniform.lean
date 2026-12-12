import CollatzMarks.Exit

/-! Uniform thinning in the exit parameter q, on arbitrary intervals.
For short initial runs one recovered residue identifies q. For long
runs a ternary divisor separates the inputs in the interval. -/
namespace CollatzMarks.Exit
open Origin Finset

def depth (b : ℕ) := 20*(2*b+5)
def span (b : ℕ) := 39*b+96
def half (b : ℕ) := 38*b+95

def survivors (A b : ℕ) :=
  (Ico A (A+2^(span b))).filter (Pass (depth b))

theorem same_run {q t d : ℕ} (a : Pass d q) (b : Pass d t)
    (short : excess q + 2 < d) (same : start q ≡ start t [MOD 2^d]) :
    excess q=excess t := by
  obtain ⟨_,first,stop,_⟩ := Origin.replay (read_source a)
  obtain ⟨_,second,last,_⟩ := Origin.replay (read_source b)
  have hh := (Carry.same_iff _ _ _).mpr same
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · have e := hh _ short
    rw [stop,second _ (by omega)] at e
    omega
  · have e := hh (excess t+2) (by omega)
    rw [last,first _ (by omega)] at e
    omega

private theorem address {q n r : ℕ} (h : Source q n r) :
    3^r*(n+1)=2^(r+4)*q+2^(r+2)*3 := by
  obtain ⟨_,u,fac,eq⟩ := h
  calc
    _ = 2^(r+2)*(4*q+3) := by rw [eq,fac];ring
    _ = _ := by rw [pow_add,pow_add];ring

theorem lift {q t d s : ℕ} (a : Pass d q) (b : Pass d t)
    (short : excess q + 4 + s ≤ d) (same : start q ≡ start t [MOD 2^d]) :
    q ≡ t [MOD 2^s] := by
  have run := same_run a b (by omega) same
  have eq := (same.add_right 1).mul_left (3^(excess q))
  have h := address ((exact_source _ _ _).mp (read_source b))
  rw [←run] at h
  rw [address ((exact_source _ _ _).mp (read_source a)),h] at eq
  have cancel := Nat.ModEq.add_right_cancel' _ eq
  have dv : 2^(excess q+4)*2^s ∣ 2^d := by rw [←pow_add];exact pow_dvd_pow _ short
  exact Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos _).ne' (cancel.of_dvd dv)

private theorem separated {q t d b : ℕ} (a : Pass d q) (g : Pass d t)
    (l : b<excess q) (m : b<excess t) : q ≡ t [MOD 3^(b+1)] := by
  have eq {j : ℕ} (p : Pass d j) (long : b<excess j) :
      4*j+3 ≡ 0 [MOD 3^(b+1)] := by
    obtain ⟨_,v,h,_⟩ := (exact_source _ _ _).mp (read_source p)
    rw [h]
    exact Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow _ long).trans (dvd_mul_right _ _))
  have side := Nat.ModEq.add_right_cancel' _ ((eq a l).trans (eq g m).symm)
  exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 4).pow_left (b+1)) side

private theorem short_total (A b : ℕ) :
    ((survivors A b).filter (fun q => excess q≤b)).card < 2^(half b) := by
  let good := Guards.accepted 8 (depth b)
  have h : good.card<2^(half b) := by
    have room := Guards.fraction 8 (show 0<2*b+5 by omega)
    rw [show 20*(2*b+5)=depth b by rfl] at room
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(2*b+5))
    rw [←pow_add,show 2*b+5+half b=depth b by unfold half depth;omega]
    exact room
  refine lt_of_le_of_lt (card_le_card_of_injOn (fun q => start q%2^(depth b)) ?_ ?_) h
  · intro q hq
    exact accepted (mem_filter.mp (mem_filter.mp hq).1).2
  · intro q hq t ht same
    obtain ⟨sq,small⟩ := mem_filter.mp hq
    obtain ⟨iq,pq⟩ := mem_filter.mp sq
    obtain ⟨it,pt⟩ := mem_filter.mp (mem_filter.mp ht).1
    obtain ⟨lq,uq⟩ := mem_Ico.mp iq
    obtain ⟨lt,ut⟩ := mem_Ico.mp it
    have side := lift (s:=span b) pq pt (by unfold span depth;omega) same
    have low := Nat.ModEq.sub_right lq lt side
    have := low.eq_of_lt_of_lt (by omega) (by omega)
    omega

private theorem long_total (A b : ℕ) :
    ((survivors A b).filter (fun q => ¬excess q≤b)).card ≤ 2^(half b) := by
  let w := 2^(b+1)
  have pos : 0<w := Nat.two_pow_pos _
  have width : 2^(span b)=2^(half b)*w := by
    unfold w
    rw [←pow_add,show half b+(b+1)=span b by unfold span half;omega]
  rw [←card_range (2^(half b))]
  apply card_le_card_of_injOn fun q => (q-A)/w
  · intro q hq
    obtain ⟨_,hi⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp hq).1).1
    rw [width] at hi
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul pos]
    omega
  · intro q hq t ht same
    obtain ⟨sq,lq⟩ := mem_filter.mp hq
    obtain ⟨st,lt⟩ := mem_filter.mp ht
    obtain ⟨iq,pq⟩ := mem_filter.mp sq
    obtain ⟨it,pt⟩ := mem_filter.mp st
    have loq := (mem_Ico.mp iq).1
    have lot := (mem_Ico.mp it).1
    have eq := separated pq pt (lt_of_not_ge lq) (lt_of_not_ge lt)
    have side := Nat.ModEq.sub_right loq lot eq
    dsimp only at same
    let z := w*((t-A)/w)
    have x : z+(q-A)%w=q-A := by
      unfold z
      rw [←same,Nat.div_add_mod]
    have y : z+(t-A)%w=t-A := Nat.div_add_mod _ _
    rw [←x,←y] at side
    have gap : w≤3^(b+1) := Nat.pow_le_pow_left (by decide) _
    have e := (Nat.ModEq.add_left_cancel' _ side).eq_of_lt_of_lt
      ((Nat.mod_lt _ pos).trans_le gap) ((Nat.mod_lt _ pos).trans_le gap)
    omega

theorem uniform (A b : ℕ) : 2^b * (survivors A b).card < 2^(span b) := by
  have count : (survivors A b).card < 2^(half b)+2^(half b) := by
    rw [←card_filter_add_card_filter_not (s:=survivors A b) (p:=fun q => excess q≤b)]
    exact Nat.add_lt_add_of_lt_of_le (short_total A b) (long_total A b)
  have result := Nat.mul_lt_mul_of_pos_left count (Nat.two_pow_pos b)
  rw [←Nat.mul_two,←pow_succ,←pow_add,show b+(half b+1)=span b by unfold half span;omega] at result
  exact result

end CollatzMarks.Exit
