import CollatzMarks.LongReturn.Line
import CollatzMarks.Mirror.Screen

/-! The old step-51 screen might in principle already catch every new
example on a later visit. Control the price at every such visit. -/
namespace CollatzMarks.LongReturn
open Mirror ClockCheck
open private stays stays_ok initial from CollatzMarks.Cluster.Early
open private shift_multiple from CollatzMarks.DeepAncestors
open private silent from CollatzMarks.Mirror.Screen
open private admission from CollatzMarks.Mirror.Survive

private theorem tall {v e i : ℕ} (rise : 2^e∣raised v+1) (pos : 0 < i) (cap : i≤18+2*e) :
    5*start v≤4*(collatzStep^[i]) (start v) := by
  by_cases small : i≤18
  · obtain _|j := i
    · omega
    have first : collatzStep (start v)=12288*v+9526 := by
      rw [collatzStep,if_neg (by rw [Nat.even_iff];unfold start;omega)]
      unfold start;omega
    rw [Function.iterate_succ_apply,first]
    have ge := stays_ok (c:=5120) (d:=3970) (a:=12288) (b:=9526) (t:=17)
      (by decide +kernel) v j (by omega)
    have min : 5*start v≤4*(5120*v+3970) := by clear * - v;unfold start;omega
    exact min.trans (Nat.mul_le_mul_left 4 ge)
  obtain ⟨u,eq⟩ := rise
  rw [←Nat.sub_add_cancel (by omega : 18 ≤ i),Function.iterate_add_apply,(at_eighteen v).1]
  exact le_trans (by unfold start raised;omega) (Nat.mul_le_mul_left 4 (initial eq _ (by omega)))

private theorem expensive (t : ℕ) :
    4*(Mirror.original .kept).eval t ≤ 5*(marked .kept).eval t := by
  let x := Mirror.original .kept
  let y := marked .kept
  have one : 4*x.b≤5*y.b := by unfold x y;decide +kernel
  have slope : 4*x.a≤5*y.a := by unfold x y;decide +kernel
  change 4*(x.a*t+x.b)≤5*(y.a*t+y.b)
  rw [Nat.mul_add,Nat.mul_add 5,←Nat.mul_assoc,←Nat.mul_assoc 5]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ slope) one

theorem outside {v e w : ℕ} (addr : start v%19683=6193)
    (rise : 2^e∣raised v+1) (cutoff : w≤18+2*e) : ¬Mirror.found (start v) w := by
  rintro ⟨i,le,eq,cheap⟩
  by_cases zero : i=0
  · rw [zero,Function.iterate_zero_apply] at eq
    have hi := (show start v ≡ (Mirror.original .kept).b [MOD (Mirror.original .kept).a] from
      eq.trans (by decide +kernel)).of_dvd (by decide +kernel : 19683∣(Mirror.original .kept).a)
    have low : start v%19683=19315 := Eq.trans hi (by decide +kernel)
    omega
  let y := (collatzStep^[i]) (start v)
  let j := y/(Mirror.original .kept).a
  have recovers : y=(Mirror.original .kept).eval j := by
    rw [ClockCheck.Line.eval,Nat.add_comm,←eq]
    exact (Nat.mod_add_div y _).symm
  have h := (tall rise (show 0 < i by omega) (le.trans cutoff))
  change 5*start v ≤ 4*y at h
  rw [recovers] at h
  have bad := h.trans (expensive j)
  exact cheap.not_ge (Nat.le_of_mul_le_mul_left bad (by decide))

/-- Exactly the domain left over by Mirror.remaining, with the
search depth and the observation window fixed. -/
def Survives (depth window n : ℕ) :=
  ∃ q, Exit.start q=n ∧ Cluster.retained depth q ∧ ¬APath.Ever q ∧
    ShortReturn.quiet n window ∧ ¬Mirror.found n window

private theorem untouched {v e depth window : ℕ}
    (big : 4478976<start v) (addr : start v%19683=6193)
    (rise : 2^e∣raised v+1) (hi : 17+depth+window≤e) :
    Survives depth window (start v) := by
  have low : start v%6561=6193 := by omega
  obtain ⟨q,eq,ok,_,_,end'⟩ := admission big low ((pow_dvd_pow 2 (by omega : depth≤e)).trans rise)
  have silence := silent (v:=v) (d:=window) (by omega) ((pow_dvd_pow 2 (by omega)).trans rise)
  exact ⟨q,eq,ok,end',fun i le => silence i (by omega),outside addr rise (by omega)⟩

end CollatzMarks.LongReturn
