import CollatzMarks.Prices

/-!
Room A, 11 December 2026. The two clocks on the initial rise at address
236201. A mark counts the halvings that follow an odd update. We check
a short suffix modulo powers of three, then remove forced final one-cuts.
-/
namespace CollatzMarks.Reverse.SharpRise

abbrev Rise (k r y : ℕ) := History 3 (4+81*(2187+41472*k)) (List.replicate r 1) y

/-- List possible final words in forward order. Each reverse step chooses
a cut 1+e and spends e of the available extra halvings. Only a necessary
condition is used, so a listed candidate still needs a positive witness. -/
def candidates : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | d+1, b, z =>
    (List.range (b+1)).flatMap fun e =>
      let v := 2^(e+1)*z
      if v%3=1 then (candidates d (b-e) (v/3)).map (· ++ [e+1]) else []

private theorem back {x y a z d : ℕ} (step : 3*x+1=2^a*y)
    (same : y ≡ z [MOD 3^(d+1)]) :
    (2^a*z)%3=1 ∧ x ≡ 2^a*z/3 [MOD 3^d] := by
  have prev := same.mul_left (2^a)
  rw [← step,pow_succ'] at prev
  have low := prev.of_dvd (dvd_mul_right _ _)
  change (3*x+1)%3=(2^a*z)%3 at low
  refine ⟨by omega,?_⟩
  have eq : 2^a*z=3*(2^a*z/3)+1 := by omega
  rw [eq] at prev
  exact Nat.ModEq.mul_left_cancel' (by decide : 3≠0) (Nat.ModEq.add_right_cancel' 1 prev)

theorem candidate_of_history {p y d b z : ℕ} {w : List ℕ} (h : History 3 p w y)
    (len : w.length=d) (cap : w.sum≤d+b) (same : y ≡ z [MOD 3^d]) :
    w ∈ candidates d b z := by
  induction d generalizing b z w y with
  | zero =>
    rw [List.length_eq_zero_iff.mp len]
    simp [candidates]
  | succ d ih =>
    induction w using List.reverseRecOn with
    | nil => simp at len
    | append_singleton u a _ =>
      obtain ⟨x,lead,last⟩ := history_append_iff.mp h
      have cut : 3*x+1=2^a*y := by cases last with | cons _ _ e t => cases t; exact e
      obtain ⟨unit,rest⟩ := back cut same
      have minSum := List.length_le_sum_of_one_le _ lead.cuts_positive
      have pos := last.cuts_positive a (by simp)
      simp only [List.length_append,List.sum_append,List.sum_cons,List.sum_nil,
        List.length_cons,List.length_nil,Nat.add_zero] at len cap
      rw [candidates,List.mem_flatMap]
      refine ⟨a-1,List.mem_range.mpr (by omega),?_⟩
      dsimp only
      rw [Nat.sub_add_cancel pos,if_pos unit]
      exact List.mem_map.mpr ⟨u,ih lead (by omega) (by omega) rest,rfl⟩

/-- From the second one-cut onward a short word with eight spare halvings
must finish with a one-cut itself. Six endpoint digits suffice. -/
private theorem last_one {k s p y : ℕ} {w : List ℕ} (run : Rise k s y) (long : 2≤s)
    (h : History 3 p w y) (len : 6≤w.length) (cap : w.sum≤w.length+8) :
    w.getLast?=some 1 := by
  let a := w.take (w.length-6)
  let b := w.drop (w.length-6)
  have la : a.length+6=w.length := by unfold a; rw [List.length_take];omega
  have lb : b.length=6 := by unfold b; rw [List.length_drop];omega
  have split : a++b=w := List.take_append_drop _ _
  obtain ⟨m,left,right⟩ := history_append_iff.mp (show History 3 p (a++b) y from split.symm ▸ h)
  have small : b.sum≤6+8 := by
    have base := List.length_le_sum_of_one_le _ left.cuts_positive
    have tot := List.sum_append (l₁:=a) (l₂:=b)
    rw [split] at tot
    omega
  have endings : y%729 ∈ [557,107,161,242,728] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    by_cases hs : 6≤s
    · have dvd : 3^6 ∣ y+1 :=
        (pow_dvd_pow 3 (show 6≤s+0 by omega)).trans ((run.ones_three_dvd 0).mpr (by simp))
      omega
    have bal := run.ones_balance
    interval_cases s <;> norm_num at bal <;> omega
  have table : ∀ z ∈ [557,107,161,242,728],
      (candidates 6 8 z).all (fun v => v.getLast? == some 1) = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro z hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have hb := candidate_of_history right lb small (show y ≡ y%729 [MOD 3^6] from
    (Nat.mod_mod y 729).symm)
  have : b.getLast?=some 1 := by simpa using (List.all_eq_true.mp (table _ endings)) b hb
  rw [←split,List.getLast?_append,this]
  rfl

/-- All the dependence on the length of the rise drops out here.
Eight extra halvings force one of two possible starts of the suffix. -/
private theorem suffix {k s x y : ℕ} {w : List ℕ} (run : Rise k s y)
    (h : History 3 x w y) (len : w.length=s+8) (cap : w.sum≤w.length+8) :
    w.sum=w.length+8 ∧
    (x=1769505+33554432*k ∨ 1≤s ∧ x=1769511+33554432*k) := by
  induction s generalizing y w with
  | zero =>
    have bal := run.ones_balance
    norm_num at bal
    have mem := candidate_of_history h len (b:=8) (by omega)
      (show y ≡ 4 [MOD 3^(0+8)] by unfold Nat.ModEq;omega)
    rw [show candidates 8 8 4=[[2,2,1,3,1,2,3,2]] by decide +kernel] at mem
    rw [List.mem_singleton] at mem
    subst w
    have affine := h.affine
    norm_num [numerator,offset] at affine
    exact ⟨by decide,.inl (by omega)⟩
  | succ s ih =>
    by_cases base : s=0
    · subst s
      have bal := run.ones_balance
      norm_num at bal
      have mem := candidate_of_history h len (b:=8) (by omega)
        (show y ≡ 9848 [MOD 3^(0+1+8)] by unfold Nat.ModEq;omega)
      rw [show candidates 9 8 9848=[[2,2,1,3,1,2,3,2,1],[1,1,2,1,4,1,3,1,3]]
            by decide +kernel,List.mem_cons,List.mem_singleton] at mem
      rcases mem with rfl|rfl
      · have affine := h.affine
        norm_num [numerator,offset] at affine
        exact ⟨by decide,.inl (by omega)⟩
      · have affine := h.affine
        norm_num [numerator,offset] at affine
        exact ⟨by decide,.inr ⟨le_rfl,by omega⟩⟩
    have forced := last_one run (by omega) h (by omega) cap
    induction w using List.reverseRecOn with
    | nil => simp at len
    | append_singleton u a _ =>
      rw [List.getLast?_concat,Option.some.injEq] at forced
      subst a
      obtain ⟨z,lead,last⟩ := history_append_iff.mp h
      obtain ⟨v,prior,finish⟩ := history_append_iff.mp
        (show History 3 (4+81*(2187+41472*k)) (List.replicate s 1 ++ [1]) y by
          rw [← List.replicate_one,← List.replicate_add];exact run)
      have vz : v=z := by
        have first := last.affine
        have second := finish.affine
        norm_num [numerator,offset] at first second
        omega
      subst v
      simp only [List.length_append,List.sum_append,List.sum_cons,List.sum_nil,
        List.length_cons,List.length_nil,Nat.add_zero] at len cap ⊢
      obtain ⟨size,options⟩ := ih prior lead (by omega) (by omega)
      omega

open private starts_with_extra extra_height from CollatzMarks.Excess
open private leading_block from CollatzMarks.ReverseMinimum

def directParent (k : ℕ) := 12411818153+25769803776*(k/6561)
def fourthParent (k : ℕ) := 2961711785+25769803776*(k/6561)

private theorem solve_index {p k u r b a D : ℕ} (mark : p%12=5)
    (eq : a*p=u+D*k) (root : a*b=u+D*r)
    (hb : b%12=5) (hr : r<(a*3)) (pos : 0<a) (co : Nat.Coprime (a*3) D) :
    k%(a*3)=r ∧ p=b+(3*D)*(k/(a*3)) := by
  have same : p ≡ b [MOD 3] := (show p ≡ b [MOD 12] from mark.trans hb.symm).of_dvd (by decide)
  have mul : u+D*k ≡ u+D*r [MOD (a*3)] := by
    rw [← eq,← root]
    exact same.mul_left' a
  have rem : k ≡ r [MOD (a*3)] := Nat.ModEq.cancel_left_of_coprime
    co (Nat.ModEq.add_left_cancel' u mul)
  have actual : k%(a*3)=r := by
    unfold Nat.ModEq at rem
    rwa [Nat.mod_eq_of_lt hr] at rem
  refine ⟨actual,?_⟩
  have split := Nat.mod_add_div k (a*3)
  rw [actual] at split
  rw [←split,Nat.mul_add,←Nat.add_assoc,←root] at eq
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [eq]
  ring

private theorem initial {x p k v t : ℕ} (eq : 256*x=2187*p+3389)
    (src : x=v+33554432*k) (base : 256*v=t+3389) : 2187*p=t+8589934592*k := by
  rw [src,Nat.mul_add,base] at eq
  omega

/-- A leading checkpoint pays at least one extra halving before the
suffix. At equality seven initial marks have only one possible pattern. -/
private theorem excess {k s p y : ℕ} {w : List ℕ} (run : Rise k s y)
    (h : History 3 p w y) (mark : p%12=5) (len : s+10≤w.length) :
    w.length+9 ≤ w.sum ∧
    (w.length = s+15 → w.sum ≤ w.length+9 →
      (k%6561=3160 ∧ p=directParent k) ∨ (1≤s ∧ k%6561=754 ∧ p=fourthParent k)) := by
  by_cases too : w.length+9 < w.sum
  · exact ⟨too.le, fun _ le ↦ (too.not_ge le).elim⟩
  let a := w.take (w.length-(s+8))
  let b := w.drop (w.length-(s+8))
  have la : a.length+(s+8)=w.length := by unfold a; rw [List.length_take];omega
  have lb : b.length=s+8 := by unfold b; rw [List.length_drop];omega
  have split : a++b=w := List.take_append_drop _ _
  obtain ⟨x,left,right⟩ := history_append_iff.mp (show History 3 p (a++b) y from split.symm ▸ h)
  have extra := starts_with_extra left mark (by intro e; simp [e] at la;omega)
  have sum := List.sum_append (l₁:=a) (l₂:=b)
  rw [split] at sum
  obtain ⟨size,options⟩ := suffix run right lb (by omega)
  refine ⟨by omega,?_⟩
  intro cost _
  have first := (leading_block left mark (by omega) (by omega)).affine
  norm_num [numerator,offset,List.replicate_succ] at first
  unfold directParent fourthParent
  rcases options with hA|⟨hs,hB⟩
  · exact .inl (solve_index (u:=452989891) (a:=2187) (D:=8589934592) mark
      (initial first hA (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact .inr ⟨hs,solve_index (u:=452991427) (a:=2187) (D:=8589934592) mark
      (initial first hB (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Relative height with any number e of extra halvings. -/
private theorem height {p y e : ℕ} {w : List ℕ} (h : History 3 p w y)
    (extra : w.length+e ≤ w.sum) :
    2^w.length * (2^e * (y+1)) ≤ 3^w.length * (p+2^e) := by
  have scale : 2^e*2^w.length ≤ 2^w.sum := by
    rw [Nat.mul_comm,← pow_add]
    exact Nat.pow_le_pow_right (by decide) extra
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos w.sum)
  calc
    _ = 2^e*(2^w.length*(2^w.sum*(y+1))) := by ring
    _ ≤ 2^e*(3^w.length*(2^w.length*p+2^w.sum)) := Nat.mul_le_mul_left _ (extra_height h)
    _ = 3^w.length*(2^e*2^w.length*p+2^w.sum*2^e) := by ring
    _ ≤ 3^w.length*(2^w.sum*p+2^w.sum*2^e) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right p scale) _)
    _ = _ := by ring

/-- Cancel the common rise before the integer comparison. -/
theorem height_at_rise {k s y p e r : ℕ} {w : List ℕ} (run : Rise k s y)
    (h : History 3 p w y) (extra : w.length+e ≤ w.sum) (len : w.length≤s+r) :
    2^r*(2^e*(4+81*(2187+41472*k)+1)) ≤ 3^r*(p+2^e) := by
  have atMost : 2^(s+r)*(2^e*(y+1)) ≤ 3^(s+r)*(p+2^e) := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le len
    rw [hd,pow_add,pow_add,Nat.mul_right_comm,Nat.mul_right_comm (3^w.length)]
    exact Nat.mul_le_mul (height h extra) (Nat.pow_le_pow_left (by decide : 2≤3) d)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<3) (n:=s))
  calc
    _ = 2^r*(2^e*(3^s*(4+81*(2187+41472*k)+1))) := by ring
    _ = 2^(s+r)*(2^e*(y+1)) := by rw [← run.ones_balance,pow_add];ring
    _ ≤ _ := atMost
    _ = _ := by rw [pow_add];ring

/-- At an odd endpoint the forward path has spent s+1 odd updates.
Every smaller checkpoint spends at least fourteen more. At the minimum
both its ordinary time and its starting value are forced. -/
theorem odd_endpoint {k s p y j : ℕ} (run : Rise k s y)
    (small : p<home k) (mark : p%12=5) (hit : (collatzStep^[j]) p=y) :
    s+15 ≤ oddMoves p j ∧ 2*oddMoves p j+9 ≤ j ∧
    (oddMoves p j=s+15 → j=2*s+39 ∧
      ((k%6561=3160 ∧ p=directParent k) ∨ (1≤s ∧ k%6561=754 ∧ p=fourthParent k))) := by
  obtain ⟨w,h,cost,clock⟩ := history_of_visit (by omega) run.end_odd hit
  have base : home k=5+108*(2187+41472*k) := by unfold home;ring
  have floor := rise_price (d:=4) ⟨27+512*k,by ring⟩ run (small.trans_eq base) mark hit
  obtain ⟨extra,limit⟩ := excess run h mark (by omega)
  have lo : s+15≤w.length := by
    by_contra! low
    have := height_at_rise (r:=14) run h extra (by omega)
    unfold home at small
    norm_num at this
    omega
  refine ⟨by omega,by omega,?_⟩
  intro minCost
  have hi : w.sum≤w.length+9 := by
    by_contra! high
    have := height_at_rise (e:=10) (r:=15) run h (by omega) (by omega)
    unfold home at small
    norm_num at this
    omega
  exact ⟨by omega,limit (by omega) hi⟩

open private rise_at_odd first_three from CollatzMarks.RisingPrice

private theorem next_odd {k r z s : ℕ} (run : Rise k r z) (le : s≤r) :
    Rise k s ((collatzStep^[3+2*s]) (home k)) ∧ oddMoves (home k) (3+2*s)=s+1 := by
  have lead := rise_at_odd le run
  have cost := history_cost lead
  simp only [List.length_replicate,List.sum_replicate_nat,Nat.mul_one,← Nat.two_mul] at cost
  have base : home k=5+108*(2187+41472*k) := by unfold home;ring
  have pay := (first_three (show home k%12=5 by unfold home;omega)).2.1
  rw [oddMoves_add,pay,base,Handoff.three_after_seven]
  exact ⟨lead,by omega⟩

/-- At the first four observations there is only the direct parent.
From observation four the second route is available too. -/
def AtMinimum (k i p : ℕ) : Prop :=
  (k%6561=3160 ∧ p=directParent k) ∨
  (4 ≤ i ∧ k%6561=754 ∧ p=fourthParent k)

/-- Compare at an arbitrary ordinary observation, even before a forced
halving. Forwarding a tie adds the very same cost to both clocks. -/
theorem both_lower {k r z p i j : ℕ} (run : Rise k r z) (atTime : i≤3+2*r)
    (small : p<home k) (mark : p%12=5)
    (meet : (collatzStep^[i]) (home k)=(collatzStep^[j]) p) :
    oddMoves (home k) i+14 ≤ oddMoves p j ∧
    i+36+2*(oddMoves p j-(oddMoves (home k) i+14)) ≤ j ∧
    (oddMoves p j=oddMoves (home k) i+14 → j=i+36 ∧ AtMinimum k i p) := by
  let s := (i-2)/2
  let d := 3+2*s-i
  have endpt : i+d=3+2*s := by unfold d s;omega
  obtain ⟨reached,price⟩ := next_odd (s:=s) run (by unfold s;omega)
  have tie : (collatzStep^[j+d]) p=(collatzStep^[3+2*s]) (home k) := by
    rw [Nat.add_comm j,Function.iterate_add_apply,←meet,←Function.iterate_add_apply,
      Nat.add_comm d,endpt]
  obtain ⟨low,time,eq⟩ := odd_endpoint reached small mark tie
  rw [← endpt,oddMoves_add,meet] at price
  rw [oddMoves_add] at low time eq
  refine ⟨by omega,by omega,?_⟩
  intro best
  obtain ⟨when,options⟩ := eq (by omega)
  refine ⟨by omega,?_⟩
  rcases options with ha|⟨s1,hb⟩
  · exact .inl ha
  · exact .inr ⟨by unfold s at s1;omega,hb⟩


end CollatzMarks.Reverse.SharpRise
