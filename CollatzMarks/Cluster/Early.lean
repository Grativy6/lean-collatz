import CollatzMarks.Cluster.Descent
import CollatzMarks.Returns.Screening

/-! An earlier smaller companion from the grouped inverse. The
ordinary path has not yet dropped when the companion meets it. -/
namespace CollatzMarks.Cluster
open RunPair Origin Roll

private theorem initial {n e u : ℕ} (eq : n+1=2^e*u) :
    ∀ i≤2*e, n ≤ (collatzStep^[i]) n := by
  induction e generalizing n u with
  | zero => intro i hi;rw [show i=0 by omega];exact le_rfl
  | succ e ih =>
    rw [pow_succ',Nat.mul_assoc] at eq
    have a : collatzStep n=3*n+1 := by
      rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
    have b : (collatzStep^[2]) n=(3*n+1)/2 := by
      change collatzStep (collatzStep n)=_
      rw [a,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
    have f : (collatzStep^[2]) n+1=2^e*(3*u) := by rw [b,Nat.mul_left_comm];omega
    rintro (_|_|i) hi
    · exact le_rfl
    · rw [Function.iterate_one,a];omega
    rw [Function.iterate_add_apply collatzStep i 2]
    exact le_trans (by omega) (ih f _ (by omega))

/-- A line with even stride has a common first step at all indices.
The test compares the entire starting line with one common lower bound. -/
private def stays (c d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (c≤a ∧ d≤b)
  | t+1, a, b => decide (c≤a ∧ d≤b ∧ a%2=0) &&
      if b%2=0 then stays c d t (a/2) (b/2) else stays c d t (3*a) (3*b+1)

private theorem stays_ok {c d t a b : ℕ} (ok : stays c d t a b=true) (z : ℕ) :
    ∀ i≤t, c*z+d≤(collatzStep^[i]) (a*z+b) := by
  induction t generalizing a b with
  | zero =>
    simp only [stays,decide_eq_true_eq] at ok
    rintro i hi
    rw [show i=0 by omega,Function.iterate_zero_apply]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ok.1) ok.2
  | succ t ih =>
    simp only [stays,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨ca,db,even⟩,next⟩ := ok
    rintro (_|i) hi
    · exact Nat.add_le_add (Nat.mul_le_mul_right _ ca) db
    rw [Function.iterate_succ_apply]
    have e : a*z=2*(a/2*z) := by rw [←Nat.mul_assoc,show 2*(a/2)=a by omega]
    split at next
    · rw [show collatzStep (a*z+b)=a/2*z+b/2 by
        rw [collatzStep,if_pos (by rw [Nat.even_iff];omega)];omega]
      exact ih next i (by omega)
    · rw [show collatzStep (a*z+b)=3*a*z+(3*b+1) by
        rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)];ring]
      exact ih next i (by omega)


/-- On q = 103 mod 1024 at excess 8, there is no earlier
ordinary dip, including at step 36 itself. -/
theorem no_dip {n a : ℕ} (src : Source (1024*a+103) n 8) :
    ∀ i≤36, n≤(collatzStep^[i]) n := by
  obtain ⟨_,u,h,f⟩ := src
  have riseAt : (collatzStep^[20]) n=36864*a+3734 := by
    apply Rewind.through_odds (t:=10)
    norm_num at h f ⊢
    omega
  have step : (collatzStep^[21]) n=18432*a+1867 := by
    rw [Function.iterate_succ_apply',riseAt,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
    omega
  intro i le
  by_cases early : i≤20
  · exact initial f i early
  have tail := stays_ok (c:=729) (d:=74) (a:=18432) (b:=1867) (t:=15) (by decide +kernel) a
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 21 ≤ i)
  rw [Function.iterate_add_apply,step]
  norm_num at h f
  exact le_trans (by omega) (tail _ (by omega))

private theorem run (a : ℕ) :
    (jump^[4]) (27*(1024*a+103)+20)=729*a+74 := by
  have a1 : jump (27*(1024*a+103)+20)=31104*a+3152 :=
    ((ticket _ _ 3).mpr ⟨13824*a+1401,by norm_num;omega,by norm_num;omega⟩).1
  have a2 : jump (31104*a+3152)=7776*a+788 :=
    ((ticket _ _ 0).mpr ⟨31104*a+3153,by norm_num;omega,by norm_num⟩).1
  have a3 : jump (7776*a+788)=1944*a+197 :=
    ((ticket _ _ 0).mpr ⟨7776*a+789,by norm_num;omega,by norm_num⟩).1
  have a4 : jump (1944*a+197)=729*a+74 :=
    ((ticket _ _ 2).mpr ⟨972*a+99,by norm_num;omega,by norm_num;omega⟩).1
  change jump (jump (jump (jump _)))=_
  rw [a1,a2,a3,a4]

open private peel_pow from CollatzMarks.Origin

theorem fifth {n a : ℕ} (src : Source (1024*a+103) n 8) :
    (jump^[5]) n=729*a+74 ∧ best (729*a+74)=432*a+43 ∧
    432*a+43<n ∧ (432*a+43)%3≠0 ∧
    (collatzStep^[36]) n=(collatzStep^[7]) (432*a+43) := by
  have init := (price src).1
  have last : (jump^[5]) n=729*a+74 := by
    rw [show 5=4+1 by decide,Function.iterate_succ_apply,init,run]
  have r : rank (729*a+74)=3 := by
    rw [rank,show 4*(729*a+74)+1=3^3*(108*a+11) by ring,peel_pow (by omega)]
  have eq := (ticket (432*a+43) (729*a+74) 5).mpr
    ⟨108*a+11,by norm_num;omega,by norm_num;omega⟩
  have choose : best (729*a+74)=432*a+43 := by
    have l := (minimum_iff eq.1).mpr (by rw [eq.2,r])
    rw [best,←l,if_pos (by omega)]
  have d := clock (432*a+43)
  rw [eq.2,eq.1] at d
  have first := clock n
  have h0 : index n=21 := by
    obtain ⟨_,u,h,f⟩ := src
    exact ((ticket _ (27*(1024*a+103)+20) 21).mpr
      ⟨u,by norm_num at h ⊢;omega,f⟩).2
  rw [h0,init] at first
  have go : (collatzStep^[36]) n = 729*a+74 := by
    rw [show 36=13+(21+2) by decide,Function.iterate_add_apply,first]
    have h := ordinary_profile 10 (27*a) 2801
    have p : shortcutProfile 10 2801=(3,74) := by decide +kernel
    rw [p] at h
    change (collatzStep^[13]) (2^10*(27*a)+2801)=3^3*(27*a)+74 at h
    rw [show 27*(1024*a+103)+20=2^10*(27*a)+2801 by ring,h];ring
  obtain ⟨_,u,h,f⟩ := src
  norm_num at h f
  exact ⟨last,choose,by omega,by omega,go.trans d.symm⟩

end CollatzMarks.Cluster
