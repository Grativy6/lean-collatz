import CollatzMarks.IntervalMap.Family
import CollatzMarks.Returns.SixReturns

/-! A delay against *every* smaller positive partner, with no residue
condition on that partner. Adapted from the rise comparison in Window. -/
namespace DelayedMinimum
open CollatzMarks CollatzMarks.IntervalMap CollatzMarks.PairMap
open private growth profile_end profile_shift envelope intercept_lt count_le short_meeting
  synchronize settled from CollatzMarks.Window

private theorem compare {n a p C G L v r c : ℕ} (pos : 0<C)
    (lower : C*n≤a) (upper : a+1≤C*(n+1))
    (start : p=L*v+r) (endpt : a=G*v+c) (small : c<G)
    (scale : G*(p+1)≤L*(a+1)) (div : G∣n) : n≤p := by
  obtain ⟨z,hz⟩ : G∣C*n := dvd_mul_of_dvd_right div _
  have low : C*n≤G*v := by
    rw [hz] at lower ⊢
    by_contra! no
    have lt := lt_of_mul_lt_mul_left' no
    have h := Nat.mul_le_mul_left G (show v+1≤z by omega)
    rw [Nat.mul_succ] at h;omega
  have cmp : G≤L*C := by
    have h := scale.trans (Nat.mul_le_mul_left L
      (upper.trans (show C*(n+1)≤G*v+C by rw [Nat.mul_succ];omega)))
    rw [start,Nat.mul_add L,Nat.mul_left_comm L G,Nat.mul_add G,Nat.mul_add G] at h
    rw [Nat.mul_one] at h
    omega
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    C*n ≤ G*v := low
    _ ≤ L*C*v := Nat.mul_le_mul_right v cmp
    _ = C*(L*v) := by ring
    _ ≤ C*p := Nat.mul_le_mul_left C (by omega)

theorem no_short {i j n p : ℕ} (rise : 2^i∣n+1) (trits : 3^(j-i)∣n)
    (meet : (shortcut^[i]) n=(shortcut^[j]) p) : n≤p := by
  rcases le_total j i with le|le
  · exact short_meeting rise le meet
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' le
  let a := (shortcut^[d]) p
  let s := (shortcutProfile i a).1
  let C := 3^(i-s)
  let L := 2^d
  let r := p%L
  let v := p/L
  let u := (shortcutProfile d r).1
  let G := 3^u
  let c := (shortcutProfile d r).2
  have eq : L*v+r=p := Nat.div_add_mod p L
  have step := profile_shift d v r
  change shortcutProfile d (L*v+r)=_ at step
  rw [eq] at step
  have finish : a=G*v+c := by unfold a;rw [←profile_end,step]
  have paid : G*(p+1)≤L*(a+1) := by
    have h := (envelope d p).1
    rw [step] at h;exact h
  have div : G∣n := (pow_dvd_pow 3
    (show u≤d+i-i by simpa [u] using count_le d r)).trans trits
  have endhit : (shortcut^[i]) n=(shortcut^[i]) a := by
    rw [Nat.add_comm d i,Function.iterate_add_apply] at meet;exact meet
  have high := growth rise
  rw [endhit] at high
  have factor : 3^i=3^s*C := by unfold C;rw [←pow_add,Nat.add_sub_of_le (count_le i a)]
  obtain ⟨left,right⟩ := envelope i a
  change 3^s*(a+1)≤_ at left
  change _≤3^s*a+3^i at right
  rw [high,factor,Nat.mul_assoc] at left
  rw [high,factor,Nat.mul_assoc,←Nat.mul_add] at right
  have low := Nat.le_of_mul_le_mul_left right (by positivity : 0<3^s)
  rw [Nat.mul_succ] at low
  exact compare (by unfold C;positivity : 0<C) (by omega)
    (Nat.le_of_mul_le_mul_left left (by positivity : 0<3^s)) eq.symm finish
    (intercept_lt d r (Nat.mod_lt _ (Nat.two_pow_pos d))) paid div

theorem no_box {n p H : ℕ} (rise : 2^(H+1)∣n+1) (trits : 3^(H+1)∣n)
    (small : p<n) : ¬Box n p H := by
  rintro ⟨i,hi,j,hj,hit⟩
  obtain ⟨a,la,x⟩ := synchronize i n
  obtain ⟨b,lb,y⟩ := synchronize j p
  exact small.not_ge (no_short ((pow_dvd_pow _ (by omega : a≤H+1)).trans rise)
    ((pow_dvd_pow _ (by omega : b-a≤H+1)).trans trits)
    (x.trans ((congrArg settled hit).trans y.symm)))

theorem in_every_component {z : ℕ} (pos : 0<z) (H floor : ℕ) :
    ∃ k>floor, Meet k z ∧ (∀ p<k, ¬Box k p H) ∧
      ∀ h, Box (2*k) (2*k+1) h ↔ 2*H+7≤h := by
  obtain ⟨k,big,tri,turn,hit⟩ := every_component pos (H+2) (H+1) 0 floor
  refine ⟨k,big,hit,?_,fun h => by rw [turn.clocks (by omega)];omega⟩
  obtain ⟨u,run,_⟩ := turn
  have bin := (pow_dvd_pow 2 (by omega : H+1≤H+2)).trans (show 2^(H+2)∣k+1 from ⟨_,run⟩)
  exact fun _ small => no_box bin (Nat.modEq_zero_iff_dvd.mp tri) small

private theorem last_bits {k r : ℕ} (bin : 2^r∣k+1) : k%2^r∈bits r := by
  induction r with
  | zero => simp [bits,Nat.mod_one]
  | succ n ih =>
    have small := ih ((pow_dvd_pow 2 (by omega : n≤n+1)).trans bin)
    have rem (d : ℕ) (le : d≤n+1) : k%2^d+1=2^d := by
      have eq := Nat.mod_add_mod k (2^d) 1
      have div := (pow_dvd_pow 2 le).trans bin
      have low := Nat.mod_lt k (Nat.two_pow_pos d)
      rw [Nat.mod_eq_zero_of_dvd div] at eq
      exact le_antisymm (by omega) (by
        by_contra! h
        rw [Nat.mod_eq_of_lt h] at eq
        omega)
    rw [bits,List.mem_filter]
    refine ⟨List.mem_flatMap.mpr ⟨_,small,?_⟩,?_⟩
    · have a := rem n (by omega)
      have b := rem (n+1) le_rfl
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rw [pow_succ] at b ⊢
      omega
    have count (m z : ℕ) (long : 2^m∣z+1) : (shortcutProfile m z).1=m := by
      induction m generalizing z with
      | zero => rfl
      | succ a step =>
        obtain ⟨u,hu⟩ := long
        rw [pow_succ',Nat.mul_assoc] at hu
        have side : z%2≠0 := by omega
        simp only [shortcutProfile,oddUpdate,if_neg side]
        rw [step _ ⟨3*u,by rw [shortcut,if_neg side,Nat.mul_left_comm];omega⟩]
    have highOK : high (n+1) (k%2^(n+1))=true := by
      rw [high,decide_eq_true_eq]
      exact .inl (by rw [count _ _ (dvd_of_eq (rem _ le_rfl).symm)];exact Nat.pow_le_pow_left (by decide) _)
    rw [Bool.and_eq_true]
    refine ⟨highOK,?_⟩
    simp only [turnOK,rem _ le_rfl,decide_eq_true_eq]
    by_cases short : n+1<4
    · exact .inl short
    have e : 2^(n+1)/2^(n+1-2)=4 := by
      have l : 2^(n+1)=2^(n+1-2)*4 := by
        rw [show 4=(2:ℕ)^2 by decide,←pow_add,Nat.sub_add_cancel (by omega)]
      conv_lhs => lhs;rw [l]
      exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)
    exact .inr (.inr (.inl (by rw [e])))

private theorem zero_trits (d h : ℕ) : 0 ∈ trits d h := by
  have none (a t c : ℕ) (nz : 0<c) : smaller 0 a c 1 t=false := by
    induction t generalizing c with
    | zero => simp [smaller,nz.ne']
    | succ t ih =>
      have := ih (2*c) (by omega)
      simp [smaller,this,nz.ne']
  rw [trits,List.mem_filter,List.mem_range]
  exact ⟨by positivity,by rw [none _ _ _ (by decide)];rfl⟩

theorem persists {z : ℕ} (pos : 0<z) (b d fuel H floor : ℕ) :
    ∃ k>floor, Meet k z ∧ 2^b∣k+1 ∧ 3^d∣k ∧ Allowed b d fuel (2*k) ∧ (∀ p<k, ¬Box k p H) ∧
      Turn k (H+b+2) := by
  obtain ⟨k,big,tri,turn,hit⟩ := every_component pos (H+b+2) (H+d+1) 0 floor
  have full : 2^(H+b+2)∣k+1 := by obtain ⟨u,eq,_⟩ := turn;exact ⟨u,eq⟩
  have all := Nat.modEq_zero_iff_dvd.mp tri
  have bin := (pow_dvd_pow 2 (by omega : b≤H+b+2)).trans full
  have t := (pow_dvd_pow 3 (by omega : d≤H+d+1)).trans all
  have permit : Allowed b d fuel (2*k) := by
    rw [Allowed,Nat.mul_div_cancel_left _ (by decide : 0<2),Nat.mod_eq_zero_of_dvd t]
    exact ⟨by omega,last_bits bin,zero_trits d fuel⟩
  exact ⟨k,big,hit,bin,t,permit,fun _ sm => no_box
    ((pow_dvd_pow 2 (by omega : H+1≤H+b+2)).trans full)
    ((pow_dvd_pow 3 (by omega : H+1≤H+d+1)).trans all) sm,turn⟩

/-- A single retained address, with any finite meeting search exhausted,
still carries the entire convergence question. -/
theorem one_address (b d fuel H floor : ℕ) : CollatzTarget ↔
    ∀ k>floor, 2^b∣k+1 → 3^d∣k → Allowed b d fuel (2*k) →
      (∀ p<k, ¬Box k p H) → Turn k (H+b+2) → Good (2*k) := by
  constructor
  · intro all k big _ _ _ _ _
    exact .inl (all _ (by omega))
  intro rule z pos
  obtain ⟨k,big,hit,bin,tri,live,miss,turn⟩ := persists pos b d fuel H floor
  exact hit.reachesOne_iff.mp ((turn.equivalent (by omega)).mp (rule k big bin tri live miss turn))

#print axioms one_address
#print axioms persists
#print axioms no_short
#print axioms no_box
#print axioms in_every_component
end DelayedMinimum

/-! One retained, actually convergent example with no smaller partner
at any pair of clocks from zero through 17. -/
namespace KeptExample
open CollatzMarks CollatzMarks.IntervalMap CollatzMarks.PairMap CollatzMarks.SixReturns
open private time_sound from CollatzMarks.Returns.SixReturns
open DelayedMinimum

def k : ℕ := 122908086084743301431295

theorem kept : Allowed 18 7 11 (2*k) := by
  rw [Allowed,Nat.mul_div_cancel_left _ (by decide : 0<2),show k%3^7=0 by decide +kernel]
  exact ⟨by simp,last_bits (by decide +kernel),zero_trits 7 11⟩

theorem none_early (p : ℕ) (lt : p<k) : ¬Box k p 17 :=
  DelayedMinimum.no_box (by decide +kernel) (by decide +kernel) lt

theorem contact (h : ℕ) : Box (2*k) (2*k+1) h ↔ 77≤h := by
  have ok : Turn k 37 := ⟨894274024793,by decide +kernel,by decide,by decide +kernel⟩
  exact ok.clocks (by decide) h

set_option maxRecDepth 12000 in
theorem arrives : FirstOne k 550 ∧ FirstOne (2*k) 551 ∧ FirstOne (2*k+1) 551 := by
  exact ⟨time_sound (by decide +kernel),time_sound (by decide +kernel),time_sound (by decide +kernel)⟩

#print axioms kept
#print axioms none_early
#print axioms contact
#print axioms arrives
end KeptExample
