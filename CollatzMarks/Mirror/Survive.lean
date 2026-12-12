import CollatzMarks.Mirror.Attain

/-! Retain the marked minimum on a progression where no improvement
is possible in the earlier six-family search, at any depth. -/
namespace CollatzMarks.Mirror
open ClockCheck
open private shift_multiple from CollatzMarks.DeepAncestors
open private kept initial_part from CollatzMarks.ShortReturn.Control
open private far from CollatzMarks.ShortReturn.Silence
open private initial from CollatzMarks.Cluster.Early

private theorem admission {v d : ℕ} (big : 4478976<start v)
    (hi : start v%6561=6193) (live : 2^d∣raised v+1) :
    ∃ q, Exit.start q=start v ∧ Cluster.retained d q ∧
      ¬Wide.entered q ∧ APath.Ends (Exit.start q) ∧ ¬APath.Ever q := by
  have low : start v%4096=3175 := by norm_num [start]
  have ok : Guards.read 8 (start v) d≠Guards.Mode.out := kept (v:=v) live
  obtain ⟨q,eq,ok,out,src⟩ := APath.admission_extra big low ok (.inl hi)
  have addr : APath.Aligned 2 2 7 (start v) := by
    have modEq : start v ≡ 6193 [MOD 6561] := hi
    have e := modEq.mul_left 101
    have sub : APath.key (start v) ≡ APath.key 6193 [MOD 6561] := by
      apply Nat.ModEq.add_right_cancel' 11
      rw [APath.key,Nat.sub_add_cancel (by omega : 11≤101*start v)]
      exact e
    exact (sub.mul_left (128^2)).trans (by decide)
  have done := APath.stops src (by omega) (by decide) addr
  refine ⟨q,eq,ok,out,by rw [eq];exact done,?_⟩
  rintro ⟨j,lt⟩
  rw [APath.ends src done j,eq] at lt
  omega

theorem admits {d z : ℕ} (live : 2^d∣raised (param .kept z)+1) :
    ∃ q, Exit.start q=(original .kept).eval z ∧ Cluster.retained d q ∧
      ¬Wide.entered q ∧ APath.Ends (Exit.start q) ∧ ¬APath.Ever q := by
  rw [coord]
  exact admission (by simp only [param,start];omega) (residue z) live

theorem survivors (d B : ℕ) :
    ∃ z q, B<(original .kept).eval z ∧ Exit.start q=(original .kept).eval z ∧
      Cluster.retained d q ∧ ¬Wide.entered q ∧ APath.Ends (Exit.start q) ∧ ¬APath.Ever q ∧
      ReachesOne (Exit.start q) ∧ 2^(17+d)∣raised (param .kept z)+1 := by
  obtain ⟨t,dv⟩ := shift_multiple (((by decide : Nat.Coprime 3 2).pow_left 59).pow_right d)
    (Nat.two_pow_pos d) 13286953033291110531100979067
  obtain ⟨u,le,go⟩ := Progression.convergent_in_every_address (27+d) 51
    ((original .kept).eval t) (B+1)
  let z := t+2^d*u
  have eq : (original .kept).eval z=(original .kept).eval t+(2^(27+d)*3^51)*u := by
    simp only [original,Line.eval,z,pow_add]
    ring
  have long : 2^(17+d)∣raised (param .kept z)+1 := by
    have step : raised (param .kept z)+1=2^17*
        ((13286953033291110531100979067 + 3^59*t)+2^d*(3^59*u)) := by
      simp only [raised,param,z]
      ring
    rw [step,pow_add]
    exact Nat.mul_dvd_mul (dvd_refl _) (dvd_add dv (dvd_mul_right _ _))
  obtain ⟨q,same,kept',past,done,closed⟩ := admits
    ((pow_dvd_pow 2 (Nat.le_add_left d 17)).trans long)
  have large := Nat.le_mul_of_pos_left u (by positivity : 0<2^(27+d)*3^51)
  refine ⟨z,q,?_,same,kept',past,done,closed,by rw [same,eq];exact go,long⟩
  rw [eq]
  exact le.trans (large.trans (Nat.le_add_left ..))

end CollatzMarks.Mirror
