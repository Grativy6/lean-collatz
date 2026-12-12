import CollatzMarks.Wide
import CollatzMarks.Front

/-! Two histories through the enlarged six-family return relation.
A common destination, count and exact elapsed time do not determine
the sender, even after the original static screen. -/
namespace CollatzMarks.Wide
open Roll Origin
open private odds_next from CollatzMarks.Thin
open private score_rise from CollatzMarks.RunGate
open private profile_end from CollatzMarks.Window
open private shift_multiple from CollatzMarks.DeepAncestors
open private repeated from CollatzMarks.Backtrack

/-- E, A, B, A. -/
theorem first_path : Path 50307747 4 31 14 112047 := by
  have e := edge (i:=4) (a:=393029) (s:=2) (w:=17907396) (by unfold Shape.Lands;decide +kernel)
  have a := edge (i:=0) (a:=1119212) (s:=0) (w:=2518227) (by unfold Shape.Lands;decide +kernel)
  have b := edge (i:=1) (a:=78694) (s:=0) (w:=531188) (by unfold Shape.Lands;decide +kernel)
  have z := edge (i:=0) (a:=33199) (s:=1) (w:=112047) (by unfold Shape.Lands;decide +kernel)
  exact Path.step e (.step a (.step b (.step z (.stop _))))

/-- D, A, A, F. -/
theorem second_path : Path 301846464 4 32 13 112047 := by
  have d := edge (i:=3) (a:=2358175) (s:=0) (w:=15917684) (by unfold Shape.Lands;decide +kernel)
  have a := edge (i:=0) (a:=994855) (s:=1) (w:=3357636) (by unfold Shape.Lands;decide +kernel)
  have b := edge (i:=0) (a:=209852) (s:=0) (w:=472167) (by unfold Shape.Lands;decide +kernel)
  have z := edge (i:=5) (a:=3688) (s:=1) (w:=112047) (by unfold Shape.Lands;decide +kernel)
  exact Path.step d (.step a (.step b (.step z (.stop _))))

def first (t : ℕ) := 50307747+2^31*(3^10*t)
def second (t : ℕ) := 301846464+2^32*(3^11*t)
def endAt (t : ℕ) := 112047+3^24*t

theorem twins (t : ℕ) : Route (first t) 4 45 (endAt t) ∧ Route (second t) 4 45 (endAt t) := by
  constructor
  · refine ⟨31,14,?_,rfl⟩
    have h := first_path.lift (3^10*t)
    rw [←Nat.mul_assoc (3^14),←pow_add] at h
    exact h
  · refine ⟨32,13,?_,rfl⟩
    have h := second_path.lift (3^11*t)
    rw [←Nat.mul_assoc (3^13),←pow_add] at h
    exact h

def low (t : ℕ) := 357743983+2^37*3^8*t
def high (t : ℕ) := 3219695623+2^37*3^10*t

theorem originals (t : ℕ) :
    Source (first t) (low t) 2 ∧ Source (second t) (high t) 1 ∧
    low t < high t ∧ low t%3 ≠ 0 := by
  constructor
  · refine ⟨Or.inl (by unfold low;norm_num;omega),22358999+2^33*3^8*t,?_,?_⟩
    · unfold first;ring
    · unfold low;ring
  · refine ⟨⟨Or.inl (by unfold high;norm_num;omega),402461953+2^34*3^10*t,?_,?_⟩,?_⟩
    · unfold second;ring
    · unfold high;ring
    · unfold low high;norm_num;omega

theorem screened (t : ℕ) :
    PairGate.active (first t) ∧ PairGate.active (second t) ∧ first t ≠ second t := by
  have a : first t%10368=2211 := by unfold first;norm_num;omega
  have b : second t%10368=2880 := by unfold second;norm_num;omega
  rw [PairGate.active_period (first t),PairGate.active_period (second t),a,b]
  exact ⟨by decide,by decide,by omega⟩

theorem common (t : ℕ) :
    atLeft (first t) 45=left (endAt t) ∧ atLeft (second t) 45=left (endAt t) ∧
    atRight (first t) 45=right (endAt t) ∧ atRight (second t) 45=right (endAt t) := by
  obtain ⟨a,b⟩ := twins t
  have x := a.output
  have y := b.output
  simp only [show 4%2=0 by decide, if_true,Prod.mk.injEq] at x y
  exact ⟨x.1,y.1,x.2,y.2⟩

private theorem clock {n q r : ℕ} (h : Source q n r) :
    (collatzStep^[2*r+5]) n=left q := by
  obtain ⟨_,rise,atEnd,eq,_⟩ := Origin.replay (unique h)
  have early : Thin.odds (r+2) n=r+2 := score_rise rise
  have steps := odds_next (r+2) n
  rw [early,atEnd,oddUpdate,if_pos (by omega)] at steps
  have profile := ordinary_profile (r+3) 0 n
  change (collatzStep^[r+3+Thin.odds (r+3) n]) _ = _ at profile
  rw [show Thin.odds (r+3) n = r+2 from steps,show r+3+(r+2)=2*r+5 by omega,
    Nat.mul_zero,Nat.zero_add,Nat.mul_zero,Nat.zero_add] at profile
  rw [profile_end] at profile
  exact profile.trans eq

theorem handoff (t : ℕ) :
    (collatzStep^[54]) (low t)=(collatzStep^[52]) (high t) ∧ RunPair.Settled (high t) := by
  obtain ⟨a,b,lt,unit⟩ := originals t
  obtain ⟨x,y,_⟩ := common t
  have hit : (collatzStep^[54]) (low t)=(collatzStep^[52]) (high t) := by
    rw [show 54=45+(2*2+5) by decide,show 52=45+(2*1+5) by decide,
      Function.iterate_add_apply collatzStep 45 (2*2+5),
      Function.iterate_add_apply collatzStep 45 (2*1+5),clock a,clock b]
    exact x.trans y.symm
  exact ⟨hit,.inr ⟨_,lt,unit,52,54,hit.symm⟩⟩

private theorem retain {q n r : ℕ} (src : Source q n r) (test : PairGate.active q)
    (big : 4478976<n) (low : r≤2) (res : q%128=35 ∨ q%128=64)
    (digits : n%6561=5458 ∨ n%6561=2971)
    (ready : Guards.read 8 n 6 ≠ Guards.Mode.out) : Front.retained 6 q := by
  have d := unique src
  have x : Exit.start q=n := by simp [Exit.start,d]
  have a : Exit.excess q=r := by simp [Exit.excess,d]
  unfold Front.retained TernaryPrice.Ray.retain Exit.Pass
  rw [x,a]
  refine ⟨⟨⟨test,big,?_,?_,ready⟩,?_⟩,?_,?_,?_⟩
  · exact ⟨fun h => False.elim (by omega), fun h => False.elim (by omega)⟩
  · rw [←Nat.mod_mod_of_dvd _ (by decide : 27∣6561)]
    rcases digits with h|h <;> rw [h] <;> decide
  · rw [←TernaryPrice.extra_mod n]
    rcases digits with h|h <;>
      rw [h,TernaryPrice.extra,TernaryPrice.at4,TernaryPrice.at6,TernaryPrice.at7] <;> decide
  · unfold Rewind.unresolved;omega
  · exact ⟨fun h => False.elim (by omega),fun h => False.elim (by omega)⟩
  · rintro ⟨k,u,_,eq⟩
    have div : 32 ∣ 55*q+36 := by
      rw [eq]
      exact (show 2^5 ∣ 2^(6*k+5) from pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)
    omega

theorem admitted (t : ℕ) :
    Front.retained 6 (first t) ∧ Front.retained 6 (second t) := by
  obtain ⟨a,b,_⟩ := originals t
  obtain ⟨ac,bc,_⟩ := screened t
  constructor
  · refine retain a ac (by unfold low;omega) (by decide)
      (by unfold first;norm_num;omega) (by unfold low;norm_num;omega) ?_
    have he : low t ≡ low 0 [MOD 2^6] := by unfold low Nat.ModEq;norm_num;omega
    rw [Guards.read_equal 8 he];decide +kernel
  · refine retain b bc (by unfold high;omega) (by decide)
      (by unfold second;norm_num;omega) (by unfold high;norm_num;omega) ?_
    have he : high t ≡ high 0 [MOD 2^6] := by unfold high Nat.ModEq;norm_num;omega
    rw [Guards.read_equal 8 he];decide +kernel

/-- Pick a shared tail with any prescribed number k of additional
eight-step swaps. The next block is a meeting. -/
private theorem prolong (k B : ℕ) :
    ∃ t≥B, ∃ w, Chain (endAt t) k (8*k) w ∧
      ReachesOne (left (endAt t)) ∧ ReachesOne (right (endAt t)) := by
  let l := 6*k+5
  have cop : Nat.Coprime (55*3^24) (2^(l+1)) :=
    ((by decide : Nat.Coprime 55 2).mul_left
      ((by decide : Nat.Coprime 3 2).pow_left 24)).pow_right _
  obtain ⟨a,ha⟩ := shift_multiple cop (Nat.two_pow_pos _) (55*112047+36+2^l)
  obtain ⟨m,lo,finish⟩ := Progression.convergent_in_every_address (l+1) 25 (right (endAt a)) B
  let t := a+2^(l+1)*m
  have done : ReachesOne (right (endAt t)) := by
    rw [show right (endAt t)=right (endAt a)+2^(l+1)*3^25*m by unfold right t endAt;ring]
    exact finish
  have fit : 2^(l+1) ∣ 55*endAt t+36+2^l := by
    rw [show 55*endAt t+36+2^l=55*112047+36+2^l+55*3^24*a+2^(l+1)*(55*3^24*m)
        by unfold endAt t;ring]
    exact dvd_add ha (dvd_mul_right _ _)
  obtain ⟨z,hz⟩ := fit
  rw [pow_succ 2 l,mul_assoc] at hz
  have pos : 0<z := by
    by_contra! no
    rw [show z=0 by omega,Nat.mul_zero,Nat.mul_zero] at hz
    omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le pos
  have e : 55*endAt t+36=2^l*(2*u+1) := by
    rw [show 2^l*(2*(1+u))=2^l*(2*u+1)+2^l by ring] at hz
    omega
  have div : 2^(6*k) ∣ 55*endAt t+36 := by
    rw [e]
    exact (pow_dvd_pow 2 (by unfold l;omega : 6*k≤l)).trans (dvd_mul_right _ _)
  obtain ⟨w,path⟩ := repeated div
  have meet : First (endAt t) (8*(k+1)) := scheduled (u:=2*u+1) ⟨u,rfl⟩ e
  exact ⟨t,lo.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
    (Nat.le_add_left _ _)),w,path,meet.meet.reachesOne_iff.mpr done,done⟩

/-- The same count, elapsed ordinary time, exact destination, static
eligibility and depth-six test can leave two different senders.
The four starts in the two pairs all reach one. -/
theorem persistent (k B : ℕ) :
    ∃ q≥B, ∃ p≥B, ∃ w, q≠p ∧ Front.retained 6 q ∧ Front.retained 6 p ∧
      Route q (4+k) (45+8*k) w ∧ Route p (4+k) (45+8*k) w ∧
      ReachesOne (left q) ∧ ReachesOne (right q) ∧
      ReachesOne (left p) ∧ ReachesOne (right p) := by
  obtain ⟨t,hi,w,path,a,b⟩ := prolong k B
  obtain ⟨u,v⟩ := twins t
  obtain ⟨xl,yl,xr,yr⟩ := common t
  unfold atLeft at xl yl
  unfold atRight at xr yr
  have bound : B≤first t ∧ B≤second t := by unfold first second;norm_num;omega
  refine ⟨_,bound.1,_,bound.2,w,(screened t).2.2,(admitted t).1,(admitted t).2,
    compose u (of_chain path),compose v (of_chain path),?_,?_,?_,?_⟩
  · rw [←reachesOne_iterate_iff _ 45,xl];exact a
  · rw [←reachesOne_iterate_iff _ 45,xr];exact b
  · rw [←reachesOne_iterate_iff _ 45,yl];exact a
  · rw [←reachesOne_iterate_iff _ 45,yr];exact b

/-- With just arrival and duration, even the parity of the swap
count can become ambiguous. The first history uses only family A. -/
theorem at_402 :
    Chain 96516 3 26 402 ∧ Route 16083 2 26 402 ∧
    (atLeft 96516 26, atRight 96516 26)=(1208,7249) ∧
    (atLeft 16083 26, atRight 16083 26)=(7249,1208) := by
  have x : Return 96516 8 13572 :=
    .a 6032 0 162873 _ (by decide) (by decide)
  have y : Return 13572 8 1908 :=
    .a 848 0 22905 _ (by decide) (by decide)
  have z : Return 1908 10 402 :=
    .a 119 1 1611 _ (by decide) (by decide)
  have b : Return 16083 10 3392 :=
    .b 502 0 40713 _ (by decide) (by decide)
  have d := edge (i:=3) (a:=26) (s:=2) (w:=402) (by unfold Shape.Lands;decide +kernel)
  have step : Route 3392 1 16 402 := ⟨_,_,Path.step d (.stop _),rfl⟩
  exact ⟨.cons x (.cons y (.cons z (.stay _))),compose (of_return b) step,
    by decide +kernel,by decide +kernel⟩

theorem worked :
    (collatzStep^[145]) 357743983=1 ∧ (collatzStep^[143]) 3219695623=1 ∧
    (collatzStep^[136]) (left 50307747)=1 ∧ (collatzStep^[167]) (right 50307747)=1 ∧
    (collatzStep^[136]) (left 301846464)=1 ∧ (collatzStep^[167]) (right 301846464)=1 := by
  decide +kernel

end CollatzMarks.Wide
