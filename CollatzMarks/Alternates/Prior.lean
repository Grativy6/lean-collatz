import CollatzMarks.Alternates.Unit
import CollatzMarks.LongReturn.Screen

/-! Compare the extra unit return with the existing screen on
the same input, including later visits in the observation window. -/
namespace CollatzMarks.Alternates
open Cluster Cluster.Repeated LongReturn ClockCheck
open private tall expensive from CollatzMarks.LongReturn.OldScreen
open private silent from CollatzMarks.Mirror.Screen
open private admission from CollatzMarks.Mirror.Survive

theorem missed {q e w : ℕ} (rise : 2^e∣Mirror.raised (base q)+1)
    (cap : w≤18+2*e) (no : ¬fits true q) : ¬Mirror.found (original q) w := by
  obtain ⟨n,_,_,_⟩ := given q
  rintro ⟨i,le,match',low⟩
  let y := (collatzStep^[i]) (original q)
  let j := y/(Mirror.original .kept).a
  have recovers : y=(Mirror.original .kept).eval j := by
    rw [ClockCheck.Line.eval,Nat.add_comm,←match']
    exact (Nat.mod_add_div y _).symm
  by_cases start : i=0
  · have eq : original q=(Mirror.original .kept).eval j := by
      unfold y at recovers
      rw [start,Function.iterate_zero_apply] at recovers
      exact recovers
    have h := (Mirror.sharp .kept j).2
    apply no
    apply (decision q).2.mp
    refine ⟨(Mirror.marked .kept).eval j,180,?_⟩
    unfold Marked reaches
    rw [eq]
    exact ⟨⟨h.1,h.2.2.1⟩,h.2.1,h.2.2.2.1.le⟩
  have a := tall rise (show 0 < i by omega) (le.trans cap)
  rw [←n] at a
  change 5*original q≤4*y at a
  rw [recovers] at a
  exact low.not_ge (Nat.le_of_mul_le_mul_left (a.trans (expensive j)) (by decide))

theorem prior {q d w : ℕ} (lane : original q%6561=6193)
    (rise : 2^(17+(d+w))∣Mirror.raised (base q)+1) (no : ¬fits true q) :
    Survives d w (original q) := by
  obtain ⟨n,_,coarse,_⟩ := given q
  have big : 4478976<original q := by unfold original;omega
  rw [n] at big lane coarse
  obtain ⟨u,h,ok,_,_,ended⟩ :=
    admission big lane ((pow_dvd_pow 2 (by omega : d≤17+(d+w))).trans rise)
  have quiet := silent coarse rise
  exact ⟨u,h.trans n.symm,ok,ended,by rw [n];exact fun i le => quiet i (by omega),
    missed rise (by omega) no⟩

def sub (d t : ℕ) := indexAt .one (d+27*t)

theorem profile {d : ℕ} (lt : d<27) (t : ℕ) :
    let q := sub d t
    original q%6561=6193 ∧ fits false q ∧
      (saves q ↔ d%3≠0) ∧ (fits true q ↔ d=25) := by
  dsimp only [sub]
  obtain ⟨plain,safe,mark⟩ := classify .one (d+27*t)
  refine ⟨?_,plain,safe.trans ?_,mark.trans ?_⟩
  · have m : indexAt .one (d+27*t) ≡ code .one [MOD 3] := by
      have fine : indexAt .one (d+27*t) ≡ code .one [MOD 3^41] :=
        Nat.add_mul_mod_self_left ..
      exact fine.of_dvd (by decide : 3∣3^41)
    have e : indexAt .one (d+27*t)%3=1 := m
    generalize indexAt .one (d+27*t)=q at e ⊢
    unfold original
    omega
  · rw [usable,Nat.add_mod,Nat.mul_mod 2,show ordinaryBase .one%3=0 by decide +kernel]
    omega
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt];rfl

theorem scale (d t : ℕ) :
    original (sub d t)=original (sub d 0)+(2^27*3^51)*t ∧
    Mirror.raised (base (sub d t))+1 =
      2^17*((13472610+14348907*sub d 0)+3^59*t) := by
  unfold original sub indexAt Mirror.raised base
  constructor <;> ring

end CollatzMarks.Alternates
