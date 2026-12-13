import CollatzMarks.FiveExit.Buffer

/-! The other cases have short witnesses. At fourteen repeats
the direct odd predecessor is too large. Its own two-step
predecessor fits below the original start. -/
namespace CollatzMarks.FiveExit.Fork
open Beyond Reverse Entrance
variable {n k m d a z j p : ℕ}

def First (n k d j : ℕ) := ∀ i, Clear n d i ↔ i<12*k+j

theorem Point.first (pt : Point n k (j+1) z a)
    (prior : Clear n d (12*k+j)) (small : 0<p) (low : p<n)
    {h : ℕ} (hit : (collatzStep^[h]) p=z) (fee : h≤5*k+a+d) :
    First n k d (j+1) := by
  have no : ¬Clear n d (12*k+(j+1)) := by
    rw [clear_iff,pt.atStep,pt.paid,not_not]
    exact ⟨p,small,low,h,hit,(Mirror.moves_le ..).trans fee⟩
  intro i
  constructor
  · intro ok;by_contra! late;exact no (ok.earlier late)
  intro early
  exact prior.earlier (by omega)

theorem even_arrival (c : Track n k m) (hi : 10≤k) (early : k≤11) (r : m%4=2)
    (b : Band n n d 8 12) : First n k d 14 := by
  have short : 9*m+2<6*n :=
    start_lt c hi (by clear * - hi early;interval_cases k <;> decide +kernel)
  let p := 6*(m/4)+3
  have prior := ten c hi (by omega) (b.narrow (by decide : 8≤12))
  apply ((start c).half (by omega)).first (h:=1) (p:=p) prior
    (by unfold p;omega) (by unfold p;omega) _ (by omega)
  rw [Function.iterate_one,collatzStep,if_neg (by rw [Nat.even_iff];unfold p;omega)]
  unfold p;omega

theorem odd_arrival (c : Track n 10 m) (r : m%8=3)
    (b : Band n n d 8 12) : First n 10 d 16 := by
  have short : 9*m+2<4*n := start_lt c le_rfl (by decide +kernel)
  let p := 18*(m/8)+7
  have prior := stay_odd c le_rfl (by omega) b
  apply (((start c).pair (by omega)).half (by omega)).first (h:=1) (p:=p)
    prior (by unfold p;omega) (by unfold p;omega) _ (by omega)
  rw [Function.iterate_one,collatzStep,if_neg (by rw [Nat.even_iff];unfold p;omega)]
  unfold p;omega

theorem third_path (c : Track n k m) (r : m%16=14) :
    (collatzStep^[12*k+16]) n=18*(m/16)+16 ∧
      (collatzStep^[3]) (4*(m/16)+3)=18*(m/16)+16 := by
  have pt := (((start c).half (by omega)).half (by omega)).half (by omega)
  have h : (collatzStep^[12*k+16]) n=(9*m+2)/2/2/2 := pt.atStep
  refine ⟨h.trans (by omega),?_⟩
  let p := 4*(m/16)+3
  change (collatzStep^[3]) p=_
  have path := path (s:=1) (x:=1) (y:=2) (a:=1) (by decide +kernel) (2*(m/16)+1)
  rw [show 2^1*(2*(m/16)+1)+1=p by unfold p;omega] at path
  rw [show 3=2+1 by decide,Function.iterate_succ_apply',path.1,collatzStep,
    if_neg (by rw [Nat.even_iff];omega)]
  omega

theorem third_arrival (c : Track n k m) (hi : 12≤k) (early : k≤14)
    (r : m%16=14) (b : Band n n d 8 12) : First n k d 16 := by
  have short : 9*m+2<36*n :=
    start_lt c (by omega) (by clear * - hi early;interval_cases k <;> decide +kernel)
  let p := 4*(m/16)+3
  have prior := stay_even c hi (by omega) b
  have pt := ((start c).half (by omega)).half (by omega)
  apply (pt.half (by omega)).first (h:=3) (p:=p)
    prior (by unfold p;omega) (by unfold p;omega) _ (by omega)
  have h : (collatzStep^[3]) p=18*(m/16)+16 := (third_path c r).2
  rw [h];omega

end CollatzMarks.FiveExit.Fork
