import CollatzMarks.ShortReturn.Rescue

/-! No finite constant for the signal window suffices. Preserve a
convergent control even with the previous all-depth search exhausted. -/
namespace CollatzMarks.ShortReturn
open Cluster ClockCheck
open private test test_ok far from CollatzMarks.ShortReturn.Silence
open private turns stands turn_eq stands_le from CollatzMarks.ShortReturn.Before
open private profile_end profile_shift from CollatzMarks.Window
open private shift_multiple from CollatzMarks.DeepAncestors
open private odd_segment extend from CollatzMarks.HistoryPrice.EarlierDepth
open private initial stays stays_ok from CollatzMarks.Cluster.Early

private def seed (v : ℕ) := 4096*v+3175
private def high (v : ℕ) := 26244*v+20351

private theorem kept {d v : ℕ} (div : 2^d ∣ high v+1) :
    Guards.read 8 (seed v) d≠Guards.Mode.out := by
  have ok : Guards.read 8 (seed v) 10≠Guards.Mode.out := by
    rw [Guards.read_equal 8 (show seed v ≡ 3175 [MOD 2^10] by norm_num [seed,Nat.ModEq];omega)]
    decide +kernel
  have eq : (shortcut^[10]) (seed v)=high v := by
    rw [←profile_end,show seed v=2^10*(4*v)+3175 by unfold seed;ring,profile_shift,
        show shortcutProfile 10 3175=(8,20351) by decide +kernel]
    norm_num [high];ring
  rw [←eq] at div
  exact Guards.previous_live (Nat.le_add_right d 10)
    (extend (by decide) ok (odd_segment div))

open Cluster.Repeated

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

private theorem initial_part (v : ℕ) (ternary : seed v%2187=1819) :
    (∀ i<18, ¬signals (seed v) ((collatzStep^[i]) (seed v))) ∧
    (∀ j, 1≤j → j≤2 → seed v≤pick (arrival j (seed v))) ∧
    2*2+delay 2 (seed v)=18 ∧ arrival 2 (seed v)=high v := by
  let x : ℕ := 7498855
  let y : ℕ := 16456807
  have e : seed v ≡ x [MOD 4096*2187] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4096 2187)).mp
      ⟨by unfold seed x Nat.ModEq;omega,by norm_num [Nat.ModEq,x];exact ternary⟩
  let t := seed v/(4096*2187)
  have eq : seed v=line x y t := by
    have a := Nat.mod_add_div (seed v) (4096*2187)
    unfold Nat.ModEq at e
    rw [e] at a
    unfold line t x y
    unfold x at a
    norm_num at a ⊢
    exact a.symm
  refine ⟨?_,?_,?_⟩
  · let r : Line := ⟨8957952,x⟩
    have h : test r 18 r=true := by unfold r x;decide +kernel
    rw [eq,show line x y t=r.eval t by norm_num [line,x,y,r,Line.eval,Nat.add_comm]]
    exact test_ok h t
  · intro j pos cap
    let u := arrival j x
    let w := arrival j y
    have bench : x≤y ∧ Cluster.Repeated.aligned j x y=true ∧ stands x y u w ∧
        turns u w ∧ stands x y (gate u) (gate w) := by
      unfold u w x y
      interval_cases j <;> decide +kernel
    obtain ⟨low,align,first,go,last⟩ := bench
    obtain ⟨le,a,_⟩ := path low align t
    rw [eq,a,pick,turn_eq go]
    exact le_min (stands_le le first _) (stands_le go.1 last _)
  · have e' := path (x:=7498855) (y:=16456807) (k:=2) (by decide) (by decide +kernel) t
    rw [eq,e'.2.1,e'.2.2]
    refine ⟨by decide +kernel,?_⟩
    have val : line (arrival 2 7498855) (arrival 2 16456807) t=
        line 48046871 105442499 t := by
      rw [show arrival 2 7498855=48046871 by decide +kernel,
          show arrival 2 16456807=105442499 by decide +kernel]
    rw [val]
    unfold x y line seed at eq
    unfold high line;omega

/-- Even after exhausting the six-family price search, every fixed
ordinary window can miss both the short test and all one-or-two-group
savings. The starts can be chosen as large as desired and reach one. -/
theorem outlast (depth window B : ℕ) :
    ∃ q, let n := Exit.start q
         B<n ∧ retained depth q ∧ ¬Wide.entered q ∧ ¬APath.Ever q ∧ ReachesOne n ∧
         quiet n window ∧ (∀ i≤window, n≤(collatzStep^[i]) n) ∧
         ∀ j, 1≤j → 2*j+delay j n≤window → n≤pick (arrival j n) := by
  let d := depth+window
  obtain ⟨a,h⟩ := shift_multiple (((by decide : Nat.Coprime 3 2).pow_left 8).pow_right d)
    (Nat.two_pow_pos d) 5088
  have stay : 2^d∣high a+1 := by
    rw [show high a+1=4*(5088+3^8*a) by unfold high;ring]
    exact dvd_mul_of_dvd_right h _
  have ok := Guards.previous_live (Nat.le_add_right depth window) (kept stay)
  obtain ⟨q,hi,keep,out,done,old,low,div,_⟩ :=
    APath.no_hit (b:=seed a) (by unfold seed;omega) ok (12+d) 3 (B+seed a) (by decide)
  obtain ⟨u,e⟩ := (Nat.modEq_iff_dvd' (by omega : seed a≤Exit.start q)).mp low.symm
  let v := a+2^d*u
  have eq : Exit.start q=seed v := by
    have plus := Nat.sub_add_cancel (by omega : seed a≤Exit.start q)
    rw [e,pow_add] at plus
    rw [←plus];unfold seed v;ring
  have live : 2^d∣high v+1 := by
    rw [show high v+1=(high a+1)+2^d*(26244*u) by unfold high v;ring]
    exact dvd_add stay (dvd_mul_right _ _)
  have tr : 2187∣APath.key (Exit.start q) := (by decide : 2187∣3^(3*3+1)).trans div
  unfold APath.key at tr
  obtain ⟨small,before',elapsed,dest⟩ := initial_part v (by omega)
  have no : ¬APath.Ever q := by
    rintro ⟨j,lt⟩
    rw [old] at lt
    omega
  refine ⟨q,by omega,keep,out,no,done,?_⟩
  rw [eq]
  have wait : window≤d := Nat.le_add_left _ _
  have later (i : ℕ) (lo : 18 ≤ i) (cap : i≤window) :
      high v≤(collatzStep^[i]) (seed v) := by
    have step := ordinary 2 (seed v)
    rw [elapsed,dest] at step
    rw [←Nat.sub_add_cancel lo,Function.iterate_add_apply,step]
    obtain ⟨b,fac⟩ := live
    exact initial fac _ (by omega)
  refine ⟨?_,?_,?_⟩
  · intro i le
    by_cases lt : i<18
    · exact small i lt
    have large := later i (by omega) le
    apply far
    exact le_trans (by unfold seed high;omega) (Nat.mul_le_mul_left 16 large)
  · intro i le
    by_cases lt : i≤18
    · exact stays_ok (c:=4096) (d:=3175) (a:=4096) (b:=3175) (t:=18)
        (by decide +kernel) v i lt
    exact le_trans (by unfold seed high;omega) (later i (by omega) le)
  · intro j lo lim
    apply before' j lo
    by_contra! gt
    have monotone : Monotone (fun k => delay k (seed v)) := by
      apply monotone_nat_of_le_succ
      intro k
      simp only [delay_next,Nat.le_add_right]
    have early := monotone (show 2+1≤j by omega)
    change delay (2+1) (seed v)≤delay j (seed v) at early
    rw [delay_next,dest] at early
    have bound := index_bound live
    omega

end CollatzMarks.ShortReturn
