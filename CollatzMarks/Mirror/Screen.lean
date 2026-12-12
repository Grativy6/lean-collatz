import CollatzMarks.Mirror.Survive

/-! A usable exit screen. An occurrence of the congruence at a
later step must still beat the original floor. -/
namespace CollatzMarks.Mirror
open Cluster Cluster.Repeated RunPair ClockCheck
open private initial_part seed high from CollatzMarks.ShortReturn.Control
open private far from CollatzMarks.ShortReturn.Silence
open private initial from CollatzMarks.Cluster.Early

/-- An eligible original state may occur anywhere in the window.
Only the recovered sender is compared with the original floor. -/
def found (n window : ℕ) :=
  ∃ i≤window, let y := (collatzStep^[i]) n
              y%(original .kept).a=(original .kept).b ∧
              (marked .kept).eval (y/(original .kept).a)<n

theorem direct (z window : ℕ) : found ((original .kept).eval z) window := by
  refine ⟨0,Nat.zero_le _,?_⟩
  rw [Function.iterate_zero_apply]
  let a := (original .kept).a
  let b := (original .kept).b
  have h : b<a := by unfold a b;decide +kernel
  have pos : 0<a := by omega
  have modEq : (a*z+b)%a=b := by rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  have div : (a*z+b)/a=z := by rw [Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt h,zero_add]
  change (a*z+b)%a=b ∧ (marked .kept).eval ((a*z+b)/a)<_
  rw [div]
  exact ⟨modEq,(sharp .kept z).2.1⟩

theorem return_to_checkpoint {n window : ℕ} (hit : found n window) :
    ∃ p<n, p%12=5 ∧ ∃ i≤window, (collatzStep^[51+i]) n=(collatzStep^[180]) p := by
  obtain ⟨i,cap,match',small⟩ := hit
  let y := (collatzStep^[i]) n
  let z := y/(original .kept).a
  have recovers : y=(original .kept).eval z := by
    rw [Line.eval,Nat.add_comm,←match']
    exact (Nat.mod_add_div y _).symm
  have h := (sharp .kept z).2
  refine ⟨_,small,h.2.1,i,cap,?_⟩
  rw [Function.iterate_add_apply]
  exact (congrArg (collatzStep^[51]) recovers).trans h.2.2.1.1

theorem excludes {n window : ℕ} (failure : LeastUnitFailure n) : ¬found n window := by
  intro hit
  obtain ⟨p,small,m,i,_,eq⟩ := return_to_checkpoint hit
  exact failure.no_meeting small (by omega) ⟨_,_,eq⟩

private theorem silent {v d : ℕ} (lane : start v%2187=1819) (rise : 2^(17+d)∣raised v+1) :
    ShortReturn.quiet (start v) (52+2*d) := by
  have h := (initial_part v lane).1
  intro i le
  by_cases before : i<18
  · exact h i before
  obtain ⟨b,eq⟩ := rise
  rw [←Nat.sub_add_cancel (by omega : 18 ≤ i),Function.iterate_add_apply,(at_eighteen v).1]
  apply far
  exact le_trans (by unfold start raised;omega)
    (Nat.mul_le_mul_left _ (initial eq _ (by omega)))

/-- At every fixed depth and window the new screen removes
arbitrarily large converging examples that survived the earlier ones. -/
theorem useful (depth window B : ℕ) :
    ∃ q, let n := Exit.start q
         B<n ∧ retained depth q ∧ ¬APath.Ever q ∧ ReachesOne n ∧
           ShortReturn.quiet n window ∧ found n window := by
  obtain ⟨z,q,hi,same,ok,_,_,no,done,rise⟩ := survivors (depth+window) B
  have keep : retained depth q := ⟨ShiftPrice.kept_earlier ok.1 (by omega),ok.2⟩
  refine ⟨q,hi.trans_eq same.symm,keep,no,done,?_,by rw [same];exact direct z window⟩
  rw [same,coord]
  have qr := silent (v:=param .kept z) (by have := residue z;omega) rise
  exact fun i le => qr i (by omega)

theorem remaining (depth window : ℕ → ℕ) :
    CollatzTarget ↔ ∀ q, retained (depth q) q → ¬APath.Ever q →
      ShortReturn.quiet (Exit.start q) (window q) → ¬found (Exit.start q) (window q) →
      ∃ k, pick (arrival (k+1) (Exit.start q)) < Exit.start q := by
  constructor
  · intro all q ok no silent' _
    exact (ShortReturn.reduced depth window).mp all q ok no silent'
  intro test
  apply LeastUnitFailure.iff_none.mpr
  intro n fail
  obtain ⟨q,same,pass,yes,no⟩ := Exit.obstruction fail
  have none : ¬APath.Ever q := by
    rintro ⟨d,less⟩
    rw [(TwoEarlier.keeps fail same pass yes no 0 d).2] at less
    omega
  have silent' : ShortReturn.quiet (Exit.start q) (window q) := by
    rw [same]
    exact fun i _ => ShortReturn.forbidden (i:=i) fail rfl
  obtain ⟨k,lt⟩ := test _ (picked fail same pass yes no _) none silent' (by rw [same];exact excludes fail)
  rw [same] at lt
  obtain ⟨_,unit,i,_,hit⟩ := compare fail.unit (k+1)
  exact fail.no_meeting lt unit ⟨_,_,hit⟩

end CollatzMarks.Mirror
