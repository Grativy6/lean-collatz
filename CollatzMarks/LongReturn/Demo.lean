import CollatzMarks.LongReturn.Twins

/-! A concrete pair whose low readings agree all the way to
the small start's first visit to one. -/
namespace CollatzMarks.LongReturn.Demo
open Reverse Mirror

def n : ℕ :=
  456759229922778668663097029190057546731940799500393702766877473601335821106813542676777556687217675104109837942997662812103180909341164809345393087586940054671169113082322616148737092445277287
def p : ℕ :=
  42156699792037693693851161667678780026553928440192385100768941273507822529980393474956913866571553167418119718630203000133635873248327105906438125765635921157368500169334777944508494640753321
def modulus : ℕ := 1679616

private def avoids (target : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | t+1,x => !(x==target) && avoids target t (if x%2=0 then x/2 else 3*x+1)

private theorem misses {x y t : ℕ} (pass : avoids y t x=true) :
    ∀ i<t, (collatzStep^[i]) x≠y := by
  induction t generalizing x with
  | zero => intro i h;omega
  | succ t ih =>
    simp only [avoids,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at pass
    rintro (_|i) hi
    · exact pass.1
    rw [Function.iterate_succ_apply]
    exact ih (by simpa only [collatzStep,Nat.even_iff] using pass.2) i (by omega)

set_option maxRecDepth 25000
set_option maxHeartbeats 2000000

theorem data : p<n ∧ p%12=5 ∧ oddMoves p 193=79 ∧
    n ≡ 3175 [MOD 2^198*modulus] ∧ (collatzStep^[198]) n≠1 := by
  decide +kernel

theorem meeting : fresh n p 31 193 := by
  let y := (collatzStep^[31]) n
  have hit : (collatzStep^[193]) p=y := by unfold y;decide +kernel
  have small : avoids y 31 n=true := by unfold y;decide +kernel
  have large : avoids y 193 p=true := by unfold y;decide +kernel
  have h := ClockGap.corner (f:=collatzStep) (i:=30) (j:=192)
    (show (collatzStep^[31]) n=y from rfl) hit
    (fun a le => misses small a (by omega)) (fun b le => misses large b (by omega))
    (by decide +kernel)
  exact ⟨hit.symm,fun a lt b le eq => lt.ne ((h a lt.le b le).mp eq).1⟩

theorem first_visits :
    ((collatzStep^[198]) 3175=1 ∧ ∀ i<198, (collatzStep^[i]) 3175≠1) ∧
    ((collatzStep^[5202]) n=1 ∧ ∀ i<5202, (collatzStep^[i]) n≠1) := by
  refine ⟨⟨by decide +kernel,misses (by decide +kernel)⟩,
          ⟨by decide +kernel,misses (by decide +kernel)⟩⟩

end CollatzMarks.LongReturn.Demo
