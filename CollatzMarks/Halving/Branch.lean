import CollatzMarks.Halving.Split

/-! The parallel path starts at a multiple of three. Its first
entrance from below n must use the spare edge at a rising odd
operation. Both the edge and its halving are accounted for. -/
namespace CollatzMarks.Halving
open Entrance IntervalMap PairArrival Second ExitBudget Reverse
open private raised from CollatzMarks.ExitBudget.Carry
variable {n r s w i p j d : ℕ}

def Hit (n r i d : ℕ) := Sender n (4*endValue (base n r) i) (r+i+d)

theorem no_start (div : 3∣w) (high : n≤w) (small : p<n)
    (eq : (collatzStep^[j]) p=w) : False := by
  induction j generalizing w with
  | zero => rw [Function.iterate_zero_apply] at eq;omega
  | succ j ih =>
    rw [Function.iterate_succ_apply',collatzStep] at eq
    split at eq
    · rename_i even
      rw [Nat.even_iff] at even
      exact ih (dvd_mul_of_dvd_right div 2) (by omega) (by omega)
    omega

theorem inspect_rise (high : n≤w) (div : 3∣w) (run : 2^i∣w+1) (small : p<n) :
    Seen p w d (2*i) ↔ ∃ k, 0<k ∧ k ≤ i ∧ AtCost p (4*endValue w k) (k+d) := by
  induction i with
  | zero =>
    constructor
    · rw [at_last]
      rintro ⟨t,e,_⟩
      exact (no_start div high small e).elim
    rintro ⟨_,a,b,_⟩;omega
  | succ i ih =>
    have prev := (pow_dvd_pow 2 (Nat.le_succ i)).trans run
    have large := high.trans (raised prev)
    obtain ⟨odd,rel,step,_⟩ := Mirror.branch run
    rw [last_even (small.trans_le high) run]
    have cost : oddMoves w (2*i+1)=i+1 := by
      rw [oddMoves,rise_count prev,oddUpdate,if_neg (by omega)]
    constructor
    · intro visit
      by_cases before : Seen p w d (2*i)
      · obtain ⟨k,pos,le,h⟩ := (ih prev).mp before
        exact ⟨k,pos,by omega,h⟩
      refine ⟨i+1,by omega,le_rfl,?_⟩
      rw [at_last,rise_count prev] at before
      rw [at_last,cost,step] at visit
      by_contra no
      unfold endValue at no
      have avoid := ((blocks small).mpr before).join (by
        rw [rel,show 2*(2*(collatzStep^[2*(i+1)]) w)=4*(collatzStep^[2*(i+1)]) w by ring,
          show i+d+1=i+1+d by omega]
        exact (blocks small).mpr no) large
      rw [rel,show i+d+1=i+1+d by omega] at avoid
      exact (blocks small).mp avoid visit
    rintro ⟨k,pos,le,hit⟩
    by_cases done : k ≤ i
    · exact ((ih prev).mpr ⟨k,pos,done,hit⟩).extend (by omega)
    obtain rfl : k=i+1 := by omega
    rw [at_last,cost,step]
    unfold endValue at hit
    rw [show 4*(collatzStep^[2*(i+1)]) w=2*(2*(collatzStep^[2*(i+1)]) w) by ring] at hit
    exact halve hit

theorem Stage.assess (h : Stage n r s) (big : 4≤r) :
    Sender n (branch n r s) (r+(s-1)+d) ↔ ∃ i, 0 < i ∧ i < s ∧ Hit n r i d := by
  have high := le_of_not_gt (mt h.base_lt.mp (by omega))
  obtain ⟨_,v,_,_,_,_,_,b,_⟩ := h.param
  have run : 2^(s-1)∣base n r+1 := ⟨v,b⟩
  have convert (p : ℕ) (low : p<n) :
      AtCost p (branch n r s) (r+(s-1)+d) ↔
        ∃ k, 0<k ∧ k≤s-1 ∧ AtCost p (4*endValue (base n r) k) (k+(r+d)) := by
    rw [←inspect_rise high h.three run low,at_last,rise_count run,branch]
    rw [show r+(s-1)+d=s-1+(r+d) by omega]
    rfl
  constructor
  · rintro ⟨p,pos,lt,hit⟩
    obtain ⟨k,yes,le,atK⟩ := (convert p lt).mp hit
    rw [show k+(r+d)=r+k+d by omega] at atK
    exact ⟨k,yes,by omega,p,pos,lt,atK⟩
  rintro ⟨k,yes,le,p,pos,lt,atK⟩
  rw [show r+k+d=k+(r+d) by omega] at atK
  exact ⟨p,pos,lt,(convert p lt).mpr ⟨k,yes,by omega,atK⟩⟩

end CollatzMarks.Halving
