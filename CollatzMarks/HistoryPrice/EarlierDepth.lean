import CollatzMarks.HistoryPrice.TwoEarlier

/-! Earlier returns settle members of a family even if every test
up to a chosen finite observation depth has passed. -/
namespace CollatzMarks.TwoEarlier
open Thin Guards
open private odds_next from CollatzMarks.Thin
open private profile_end profile_shift from CollatzMarks.Window
open private shift_multiple from CollatzMarks.DeepAncestors

private theorem odd_segment {x d : ℕ} (h : 2^d∣x+1) :
    RunPair.Rising x d := by
  obtain ⟨u,eq⟩ := h
  induction d generalizing x u with
  | zero => intro j hj;omega
  | succ d ih =>
    rw [pow_succ',Nat.mul_assoc] at eq
    have b : x%2=1 := by omega
    have next : shortcut x+1=2^d*(3*u) := by
      rw [shortcut,if_neg (by omega),Nat.mul_left_comm]
      omega
    rintro (_|j) hj
    · exact b
    · rw [Function.iterate_succ_apply]
      exact ih _ next _ (by omega)

private theorem extend {n k d : ℕ} (hi : 0<k) (ok : read 8 n k≠Mode.out)
    (rise : RunPair.Rising ((shortcut^[k]) n) d) : read 8 n (d+k)≠Mode.out := by
  induction d with
  | zero => simpa using ok
  | succ d ih =>
    have old := ih (fun i le => rise i (by omega))
    have stepAt : oddUpdate ((shortcut^[d+k]) n)=1 := by
      rw [Function.iterate_add_apply]
      simp [oddUpdate,rise d (by omega)]
    have hs := high_score (by omega : 0<d+k) old
    have high : enough (d+k+1) (odds (d+k) n+1) := by unfold enough at hs ⊢;omega
    rw [Nat.succ_add,Guards.read,stepAt,Guards.step.eq_def,
      if_neg (not_or_intro old (not_not.mpr high)),if_pos rfl]
    unfold onOdd
    split_ifs <;> decide

private theorem stride (t : ℕ) :
    (shortcut^[12]) (start t)+1=686706642939261384 + 3^34*t := by
  rw [←profile_end,show start t=2^12*(3^24*t)+47634175167728743 by unfold start;ring,
    profile_shift,show shortcutProfile 12 47634175167728743=(10,686706642939261383)
      by decide +kernel]
  ring

theorem admits {d t : ℕ} (h : 2^d ∣ 686706642939261384 + 3^34*t) :
    Cluster.retained d (exitQ t) := by
  have base : read 8 (start t) 12≠Mode.out := by
    rw [read_equal 8 (show start t ≡ 3175 [MOD 2^12] by norm_num [start,Nat.ModEq];omega)]
    decide +kernel
  rw [←stride] at h
  exact (previous t d (previous_live (Nat.le_add_right d 12) (extend (by decide) base (odd_segment h)))).1

theorem every_depth (d B : ℕ) :
    ∃ t, B ≤ start t ∧ ReachesOne (start t) ∧
      Cluster.retained d (exitQ t) ∧ ¬Wide.entered (exitQ t) ∧
      Receiver.read (exitQ t) 0 2 < start t ∧
      small t < start t ∧ small t%3≠0 ∧ (collatzStep^[54]) (small t)=start t := by
  have cop : Nat.Coprime (3^34) (2^d) := ((by decide : Nat.Coprime 3 2).pow_left 34).pow_right d
  obtain ⟨v,h⟩ := shift_multiple cop (Nat.two_pow_pos d) 686706642939261384
  obtain ⟨u,b,good⟩ := Progression.convergent_in_every_address (12+d) 24 (start v) B
  let t := v+2^d*u
  have step : start t=start v+2^(12+d)*3^24*u := by unfold start t;rw [pow_add];ring
  have bound := b.trans ((Nat.le_mul_of_pos_left u (Nat.mul_pos (Nat.two_pow_pos (12+d))
      (by decide : 0<3^24))).trans (Nat.le_add_left _ (start v)))
  have ok : 2^d ∣ 686706642939261384 + 3^34*t := by
    rw [show 686706642939261384 + 3^34*t =
      (686706642939261384 + 3^34*v)+2^d*(3^34*u) by unfold t;ring]
    exact dvd_add h (dvd_mul_right _ _)
  have live := admits ok
  have static := (Cluster.both live).2
  have past := (previous t d (by
    have readOk := static.1.1.1.2.2.2.2
    simpa [Exit.start,Origin.unique (source t)] using readOk)).2
  exact ⟨t,step.symm ▸ bound,step.symm ▸ good,live,past,cheaper t,direct t⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem first_example :
    Cluster.retained 131 (exitQ 0) ∧ ¬Cluster.retained 132 (exitQ 0) := by
  have a := source 0
  have b : read 8 (start 0) 131 ≠ Mode.out := by decide +kernel
  refine ⟨(previous 0 131 b).1,?_⟩
  intro live
  have e := (Cluster.both live).2.1.1.1.2.2.2.2
  rw [Exit.start,Origin.unique a] at e
  exact e (by decide +kernel)

theorem base_prices :
    Receiver.read (exitQ 0) 0 0 = 47634175167728743 ∧
    Receiver.read (exitQ 0) 0 1 = 47634175167728743 ∧
    Receiver.read (exitQ 0) 0 2 = 1086574869610495 ∧
    Cluster.Repeated.pick (27*exitQ 0+20)=47634175167728743 := by decide +kernel

/-- Admit only starts that still minimize the receiver's left-side
price. This uses no claim that an arbitrary sender can be recovered. -/
def screened (d depth q : ℕ) := Cluster.retained d q ∧
    Receiver.read q 0 depth=Exit.start q

theorem keeps {n q : ℕ} (fail : LeastUnitFailure n) (same : Exit.start q=n)
    (pass : ∀ d, Exit.Pass d q) (yes : ReachesOne (Roll.right q))
    (no : ¬ReachesOne (Roll.left q)) (d depth : ℕ) : screened d depth q := by
  have dec := Exit.read_source (pass 0)
  rw [same] at dec
  have src := (Origin.exact_source ..).mp dec
  have start := Receiver.recover fail src (Wide.Path.stop q) (k:=0) rfl (Nat.zero_le depth)
  exact ⟨Cluster.picked fail same pass yes no d,start.1.trans same.symm⟩

/-- Either search budget may depend on the input. The remaining
drop is still an open mathematical requirement. -/
theorem revised (d depth : ℕ → ℕ) : CollatzTarget ↔
    ∀ q, screened (d q) (depth q) q →
      ∃ k, Cluster.Repeated.pick ((Cluster.jump^[k]) (27*q+20)) < Exit.start q := by
  constructor
  · intro all q screen
    exact (Cluster.Repeated.descent_two d).mp all q screen.1
  · intro h
    apply LeastUnitFailure.iff_none.mpr
    intro n fail
    obtain ⟨q,same,pass,yes,no⟩ := Exit.obstruction fail
    obtain ⟨k,lt⟩ := h q (keeps fail same pass yes no _ _)
    have dec := Exit.read_source (pass 0)
    rw [same] at lt dec
    obtain ⟨eq,u,_⟩ := Cluster.price ((Origin.exact_source ..).mp dec)
    obtain ⟨_,unit,i,_,hit⟩ := Cluster.Repeated.compare u (k+1)
    rw [Cluster.Repeated.arrival,Function.iterate_succ_apply,eq] at unit
    exact fail.no_meeting lt unit ⟨_,_,by
      rw [Cluster.Repeated.arrival,Function.iterate_succ_apply,eq] at hit
      exact hit⟩

theorem excluded (d h t : ℕ) (two : 2≤h) : ¬screened d h (exitQ t) := by
  intro maybe
  have hit := maybe.2
  rw [Exit.start,Origin.unique (source t)] at hit
  change Receiver.read (exitQ t) 0 h=start t at hit
  have prior := (Receiver.decreasing two (exitQ t) 0).trans_lt (cheaper t)
  exact prior.ne hit

end CollatzMarks.TwoEarlier
