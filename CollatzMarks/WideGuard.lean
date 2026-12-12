import CollatzMarks.WideCollision

/-! An offset gives a uniform smaller companion before a long
initial run is possible. The new filter concerns the same directed
question on the original sender, not an intersection of clock counts. -/
namespace CollatzMarks.Wide
open Origin RunPair Roll Finset
open private finish from CollatzMarks.Rewind

def entered (q : ℕ) : Prop :=
  q%16=4 ∨ q%32=19 ∨ q%64=60 ∨ q%128=64 ∨ q%128=35 ∨ q%128=103
instance (q : ℕ) : Decidable (entered q) := by unfold entered;infer_instance

theorem families (q : ℕ) : entered q ↔ ∃ i a, q=(shape i).start a := by
  constructor
  · rintro (h|h|h|h|h|h)
    · exact ⟨0,q/16,by norm_num [shape,Shape.start];omega⟩
    · exact ⟨1,q/32,by norm_num [shape,Shape.start];omega⟩
    · exact ⟨2,q/64,by norm_num [shape,Shape.start];omega⟩
    · exact ⟨3,q/128,by norm_num [shape,Shape.start];omega⟩
    · exact ⟨4,q/128,by norm_num [shape,Shape.start];omega⟩
    · exact ⟨5,q/128,by norm_num [shape,Shape.start];omega⟩
  · rintro ⟨i,a,rfl⟩
    fin_cases i <;> norm_num [entered,shape,Shape.start]

private theorem entry_size (i : Fin 6) (a : ℕ) :
    let c := shape i
    let x := (c.value a-2)/3
    c.value a+1=3*(x+1) ∧ x%3≠0 ∧ 2187*(x+1)<512*(4*c.start a+3) := by
  fin_cases i <;> norm_num [shape,Shape.start,Shape.value] <;> omega

theorem discharge {n r q : ℕ} (src : Source q n r) (small : r≤7)
    (inside : entered q) : Settled n := by
  obtain ⟨i,a,rfl⟩ := (families q).mp inside
  let c := shape i
  let x := (c.value a-2)/3
  obtain ⟨eq,unit,price⟩ := entry_size i a
  have less : x<n := by
    obtain ⟨_,u,fac,orig⟩ := src
    change 2187*(x+1)<512*(4*c.start a+3) at price
    have h : 3^r*(n+1)=2^(r+2)*(4*c.start a+3) := by
      rw [orig,fac];ring
    interval_cases r <;> norm_num at h <;> omega
  obtain ⟨s,u,fac,_,hit|⟨w,exit,sw⟩⟩ := (entry i a).exit
  · obtain ⟨ph,_,_,l,k⟩ := Origin.replay (unique src)
    exact after_single (by unfold phase at ph;omega) l k hit.2
  · apply Rewind.recover src sw less unit (t:=2*s+3)
    apply finish
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
    change c.value a+1=2^s*u at fac
    change c.value a+1=3*(x+1) at eq
    calc
      _ = 2^s*(12*w+9) := by ring
      _ = 3^s*(c.value a+1) := by rw [←exit,fac];ring
      _ = _ := by rw [eq];ring

theorem requires_eight {n q r : ℕ} (fail : LeastUnitFailure n) (src : Source q n r)
    (inside : entered q) : 8≤r ∧ q%6561=4920 := by
  have hi : 8≤r := by
    by_contra! bad
    rcases discharge src (by omega) inside with good|⟨_,lt,unit,meet⟩
    · exact fail.bad good
    · exact fail.no_meeting lt unit meet
  obtain ⟨_,u,h,_⟩ := src
  have div : 6561∣4*q+3 := by
    rw [h]
    exact (show 3^8 ∣ 3^r from pow_dvd_pow _ hi).trans (dvd_mul_right _ _)
  omega

def guard (q : ℕ) := PairGate.active q ∧ (entered q → q%6561=4920)
instance (q : ℕ) : Decidable (guard q) := by unfold guard;infer_instance

theorem necessary {n q r : ℕ} (fail : LeastUnitFailure n) (src : Source q n r) :
    guard q := ⟨PairGate.picked fail src,fun yes => (requires_eight fail src yes).2⟩

def retained (d q : ℕ) := Front.retained d q ∧ guard q

theorem obstruction (bad : ¬CollatzTarget) :
    ∃ q, (∀ d, retained d q) ∧ ReachesOne (right q) ∧ ¬ReachesOne (left q) := by
  obtain ⟨n,fail⟩ : ∃ n, LeastUnitFailure n := by
    by_contra! all
    exact bad (LeastUnitFailure.iff_none.mpr all)
  obtain ⟨q,same,pass,yes,no⟩ := Exit.obstruction fail
  have full := Front.necessary fail same pass yes no
  have dec := Exit.read_source (pass 0)
  rw [same] at dec
  exact ⟨q,fun d => ⟨full d,necessary fail ((exact_source ..).mp dec)⟩,yes,no⟩

theorem transfer (depth : ℕ → ℕ) :
    CollatzTarget ↔ ∀ q, retained (depth q) q → ReachesOne (right q) → ReachesOne (left q) := by
  constructor
  · intro all q _ _
    exact all _ (by unfold left;omega)
  · intro check
    by_contra bad
    obtain ⟨q,all,yes,no⟩ := obstruction bad
    exact no (check _ (all _) yes)

theorem finite (q : ℕ) : guard q ↔ guard (q%839808) := by
  have same : PairGate.active (q%839808) ↔ PairGate.active q := by
    rw [PairGate.active_period (q%839808),Nat.mod_mod_of_dvd _ (by decide : 10368∣839808),
      ←PairGate.active_period q]
  unfold guard entered
  simp only [same,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 839808),
    Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 839808),
    Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 839808),
    Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 839808),
    Nat.mod_mod_of_dvd _ (by decide : 6561 ∣ 839808)]

theorem prior_twins_removed (t : ℕ) :
    Front.retained 6 (first t) ∧ Front.retained 6 (second t) ∧
    ¬guard (first t) ∧ ¬guard (second t) ∧
    Settled (low t) ∧ Settled (high t) := by
  obtain ⟨a,b⟩ := admitted t
  obtain ⟨one,two,_⟩ := originals t
  have x : entered (first t) := by unfold entered first;norm_num;omega
  have y : entered (second t) := by unfold entered second;norm_num;omega
  refine ⟨a,b,fun h => ?_,fun h => ?_,discharge one (by decide) x,discharge two (by decide) y⟩
  · have := h.2 x
    unfold first at this
    norm_num at this
    omega
  · have := h.2 y
    unfold second at this
    norm_num at this
    omega

end CollatzMarks.Wide
