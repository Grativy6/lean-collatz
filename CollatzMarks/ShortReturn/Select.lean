import CollatzMarks.ShortReturn.Price
import CollatzMarks.HistoryPrice.EarlierDepth

/-! The wait in ordinary steps is unbounded on convergent inputs, even
after imposing an arbitrary finite screen and an all-depth inverse obstruction. -/
namespace CollatzMarks.ShortReturn
open private profile_end profile_shift from CollatzMarks.Window
open private shift_multiple from CollatzMarks.DeepAncestors
open private odd_segment extend from CollatzMarks.HistoryPrice.EarlierDepth

theorem address {f : Family} {z : ℕ} (ternary : start f z%2187=1819) :
    ∃ t, start f z=input f t := by
  let m := 2^(power f+1)
  have eq : start f z ≡ base f [MOD m*2187] := by
    rw [←Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 2187).pow_left _)]
    constructor
    · cases f <;> norm_num [Nat.ModEq,start,power,residue,base]
    · exact ternary.trans (by cases f <;> decide : 1819=base f%2187)
  refine ⟨start f z/(m*2187),?_⟩
  have e := Nat.mod_add_div (start f z) (m*2187)
  unfold Nat.ModEq at eq
  rw [eq,show base f%(m*2187)=base f by unfold m;cases f <;> rfl] at e
  rw [input,Cluster.Repeated.line,show nextBase f-base f=m*2187 by unfold m;cases f <;> rfl]
  exact e.symm

theorem sample_eq (f : Family) (z : ℕ) :
    sample f z+1=2*(offset f + 3^(rises f)*z) := by
  cases f <;> norm_num [sample,param,offset,rises] <;> omega

set_option maxRecDepth 6000 in
theorem alive {f : Family} {z d : ℕ} (h : 2^d∣sample f z+1) :
    Guards.read 8 (start f z) d≠Guards.Mode.out := by
  have ok : Guards.read 8 (start f z) (power f)≠Guards.Mode.out := by
    rw [Guards.read_equal 8 (show start f z ≡ residue f [MOD 2^(power f)] by
      cases f <;> norm_num [start,power,residue,Nat.ModEq] <;> omega)]
    cases f <;> decide +kernel
  have eq : (shortcut^[power f]) (start f z)=sample f z := by
    rw [←profile_end,show start f z=2^(power f)*(2*z)+residue f by
      rw [start,pow_succ,Nat.mul_assoc],profile_shift,
      show shortcutProfile (power f) (residue f)=(rises f,2*offset f-1) by
        cases f <;> decide +kernel]
    cases f <;> norm_num [sample,param,rises,offset] <;> ring
  rw [←eq] at h
  exact Guards.previous_live (Nat.le_add_right d (power f))
    (extend (by cases f <;> decide) ok (odd_segment h))

theorem select (f : Family) (d k B : ℕ) (long : 3≤k) :
    ∃ q z t, B<Exit.start q ∧ Cluster.retained d q ∧ ¬Wide.entered q ∧
      ReachesOne (Exit.start q) ∧ APath.Ends (Exit.start q) ∧ ¬APath.Ever q ∧
      Exit.start q=start f z ∧ start f z=input f t ∧ 2^d∣sample f z+1 ∧
      APath.Aligned k 2 7 (Exit.start q) := by
  have cp := ((by decide : Nat.Coprime 3 2).pow_left (rises f)).pow_right d
  obtain ⟨v,h⟩ := shift_multiple cp (Nat.two_pow_pos d) (offset f)
  have stay : 2^d∣sample f v+1 := by
    rw [sample_eq]
    exact dvd_mul_of_dvd_right h _
  obtain ⟨q,hi,ok,out,done,old,low,div,lane,bits⟩ :=
    APath.no_hit (b:=start f v) (by cases f <;> norm_num [start,power,residue] <;> omega) (alive stay) (power f+1+d) k (B+start f v) long
  obtain ⟨u,e⟩ := (Nat.modEq_iff_dvd' (by omega : start f v≤Exit.start q)).mp low.symm
  let z := v+2^d*u
  have eq : Exit.start q=start f z := by
    have plus := Nat.sub_add_cancel (by omega : start f v≤Exit.start q)
    rw [e,pow_add] at plus
    rw [←plus];unfold start z;ring
  have live : 2^d∣sample f z+1 := by
    rw [show sample f z+1=(sample f v+1)+2^d*(2*3^(rises f)*u) by rw [sample_eq,sample_eq];unfold z;ring]
    exact dvd_add stay (dvd_mul_right _ _)
  have tr : 2187∣APath.key (Exit.start q) :=
    (pow_dvd_pow 3 (by omega : 7≤3*k+1)).trans div
  unfold APath.key at tr
  obtain ⟨t,align⟩ := address (by omega : start f z%2187=1819)
  have src := (Origin.exact_source ..).mp (Exit.read_source (Cluster.both ok).2.1.1.1)
  refine ⟨q,z,t,by omega,ok,out,done,APath.stops src bits (by omega) lane,?_,eq,align,live,lane⟩
  rintro ⟨j,gain⟩
  rw [old] at gain
  omega

end CollatzMarks.ShortReturn
