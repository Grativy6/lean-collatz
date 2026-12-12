import CollatzMarks.LongReturn.Beyond

/-! A line with its path proof can be used by one subtraction and
one divisibility test. A miss has no force on other possible lines. -/
namespace CollatzMarks.LongReturn
open Cluster Cluster.Repeated Mirror

namespace Line
variable {r R : ℕ} (l : Line r R)

def stride := 2^(l.a+12)*3^l.b
def accepts (n : ℕ) := start l.v≤n ∧ l.stride∣n-start l.v
def indexOf (n : ℕ) := (n-start l.v)/l.stride

instance (n : ℕ) : Decidable (l.accepts n) := by unfold accepts;infer_instance

theorem read (n : ℕ) : l.accepts n ↔ l.original (l.indexOf n)=n := by
  rw [formula]
  change _ ↔ start l.v+l.stride*((n-start l.v)/l.stride)=n
  constructor
  · rintro ⟨lo,h⟩
    rw [Nat.mul_div_cancel' h,Nat.add_sub_of_le lo]
  · intro he
    refine ⟨by omega,⟨(n-start l.v)/l.stride,by omega⟩⟩

theorem detected (i : ℕ) : l.accepts (l.original i) := by
  rw [formula]
  exact ⟨Nat.le_add_right ..,by rw [Nat.add_sub_cancel_left];exact dvd_mul_right _ _⟩

theorem result {n : ℕ} (hit : l.accepts n) :
    let p := l.partner (l.indexOf n)
    p<n ∧ p%12=5 ∧ fresh n p (17+2*r) l.time ∧
      Reverse.oddMoves p l.time=cost R ∧ (ReachesOne n ↔ ReachesOne p) := by
  let i := l.indexOf n
  have eq : l.original i=n := (l.read n).mp hit
  have t := l.ticket i
  change l.partner i<n ∧ l.partner i%12=5 ∧ fresh n (l.partner i) (17+2*r) l.time ∧
    Reverse.oddMoves (l.partner i) l.time=cost R ∧ (ReachesOne n ↔ ReachesOne (l.partner i))
  rw [←eq]
  exact ⟨t.less,t.mark,t.fresh,t.price,l.same_tail i⟩

theorem excludes {n : ℕ} (bad : LeastUnitFailure n) : ¬l.accepts n := by
  intro hit
  have same := (l.read n).mp hit
  exact (l.ticket (l.indexOf n)).excludes (by rw [←same] at bad;exact bad)

end Line

/-- Any proved collection of such lines can be removed from the
old residual obligation. Different original starts may need different lines. -/
theorem remaining (depth window : ℕ → ℕ) {ι : Type} {r R : ι → ℕ}
    (lines : ∀ i, Line (r i) (R i)) :
    CollatzTarget ↔ ∀ n, Survives (depth n) (window n) n →
      (∀ i, ¬(lines i).accepts n) →
      ∃ k, pick (Cluster.Repeated.arrival (k+1) n)<n := by
  constructor
  · rintro all n ⟨q,same,ok,no,silent,out⟩ _
    have win := (Mirror.remaining (fun _ => depth n) (fun _ => window n)).mp all q ok no
      (by rw [same];exact silent) (by rw [same];exact out)
    rwa [same] at win
  intro after
  apply LeastUnitFailure.iff_none.mpr
  intro n fail
  obtain ⟨q,same,pass,yes,no⟩ := Exit.obstruction fail
  have stuck : ¬APath.Ever q := by
    rintro ⟨d,less⟩
    rw [(TwoEarlier.keeps fail same pass yes no 0 d).2] at less
    omega
  have old : Survives (depth n) (window n) n :=
    ⟨q,same,picked fail same pass yes no _,stuck,
      fun i _ => ShortReturn.forbidden (i:=i) fail rfl,Mirror.excludes fail⟩
  obtain ⟨k,lt⟩ := after n old (fun i => (lines i).excludes fail)
  obtain ⟨_,unit,_,_,hit⟩ := compare fail.unit (k+1)
  exact fail.no_meeting lt unit ⟨_,_,hit⟩

end CollatzMarks.LongReturn
