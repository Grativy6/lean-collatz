import CollatzMarks.Mixed.MixedModulus

/-! One ternary address distinguishes the third and fifth
ordinary steps. At the third odd input the smaller visitor itself
has a simple positive affine formula. -/
namespace CollatzMarks.Entrance
open IntervalMap ExitBudget Reverse
open private same_check from CollatzMarks.Mixed.Twelfth
variable {k r p d : ℕ}

def sideVisitor (k : ℕ) := 4194304*(k/4251528)+3645439

theorem at_five (tag : k%531441=506529) (bits : k%8=7) :
    let p := sideVisitor k
    0<p ∧ p<k ∧ (collatzStep^[36]) p=(collatzStep^[5]) k ∧
      oddMoves p 36=15 ∧ oddMoves k 5=3 := by
  have both : k ≡ 3695175 [MOD 8*531441] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 531441)).mp ⟨bits,tag⟩
  have rem : k%4251528=3695175 := both
  let q := k/4251528
  have base : k=4251528*q+3695175 := by
    have h := Nat.mod_add_div k 4251528
    rw [rem,Nat.add_comm] at h;exact h.symm
  have h := path (s:=20) (a:=15) (x:=3645439) (y:=49884872)
    (by decide +kernel) (4*q)
  rw [show 2^20*(4*q)+3645439=sideVisitor k by unfold sideVisitor q;ring] at h
  have n := path (s:=3) (a:=3) (x:=7) (y:=26) (by decide +kernel) (k/8)
  rw [show 2^3*(k/8)+7=k by omega] at n
  have a := (Mirror.branch (w:=k) (h:=2) (by norm_num;omega)).2.2.1
  change (collatzStep^[5]) k=2*(collatzStep^[6]) k at a
  have rel : 3^15*(4*q)+49884872=2*(collatzStep^[5]) k := by
    rw [a,n.1]
    clear * - base bits;norm_num;omega
  have bill : oddMoves k 5=3 := by
    have even : (collatzStep^[5]) k%2=0 := by rw [a];omega
    have ok : oddMoves k 6=3 := n.2
    rw [show 6=5+1 by rfl,oddMoves,oddUpdate,if_pos even] at ok
    exact ok
  intro p
  have eq : (collatzStep^[35]) p=2*(collatzStep^[5]) k := h.1.trans rel
  have fee : oddMoves p 35=15 := h.2
  have small : p<k := by
    change 4194304*q+3645439<k
    clear * - base;omega
  have half (x : ℕ) : collatzStep (2*x)=x ∧ oddUpdate (2*x)=0 := by simp [collatzStep,oddUpdate]
  refine ⟨by unfold p sideVisitor;omega,small,?_,?_,bill⟩
  · rw [show 36=35+1 by rfl,Function.iterate_succ_apply',eq,(half _).1]
  rw [show 36=35+1 by rfl,oddMoves,fee,eq,(half _).2]

set_option maxRecDepth 8000 in
private theorem prior : Pruned.check 2 12 1 1569411=false ∧
    Pruned.check 2 11 1 152235=false ∧ Pruned.check 2 11 2 152235=false := by
  decide +kernel

theorem no_four (tag : k%531441=506529) (side : k%4=3)
    (size : 6^12≤k) (pos : 0<p) (small : p<k) : ¬Seen p k 12 4 := by
  intro visit
  have run : 2^2∣k+1 := by norm_num;omega
  have bad := prior.1
  have eq := same_check (k:=k) (w:=1569411) (m:=2) (c:=1)
    tag (by rw [one_mul];exact run) (by decide) (by decide)
  have cheap : Sender k (endValue k 2) (2+12) := by
    rw [at_last,show 4=2*2 by rfl,rise_count run] at visit
    exact ⟨_,pos,small,visit⟩
  have ok := (arrive (by decide : 0<1) size (by decide : 0<2) (by omega) run).mp cheap
  rw [←Pruned.check_eq,eq,bad] at ok
  contradiction

theorem fee_twelve (t : Turn k r) (long : 2≤r) (size : 6^12≤k)
    (tag : k%531441=506529) (hi : d≤12) :
    Has k r d ↔ d=12 ∧ 3≤r := by
  by_cases full : d=12
  · subst d
    exact (split_twelve t long size tag).trans (by simp)
  have eq : k ≡ 506529 [MOD 177147] :=
    (show k ≡ 506529 [MOD 531441] from tag).of_dvd (by decide : 177147∣531441)
  have lowTag : k ≡ 152235 [MOD 177147] := eq.trans (by decide)
  have run : 2^2∣k+1 := (pow_dvd_pow 2 long).trans ⟨_,t.choose_spec.1⟩
  have low : 6^11≤k := (show 6^11≤6^12 by decide).trans size
  have no : ¬Has k r 11 := by
    rw [two_iff t long low le_rfl,same_column (d:=11) (w:=152235) lowTag run (by decide),
      readAt,←Pruned.check_eq,←Pruned.check_eq,prior.2.1,prior.2.2]
    decide
  exact iff_of_false (fun a => no (a.more (by omega))) (fun h => full h.1)

theorem fifth_excludes (bad : Minimum k) (bits : k%8=7) : k%531441≠506529 := by
  intro tag
  obtain ⟨pos,small,hit,_⟩ := at_five tag bits
  exact small.not_ge (bad.floor pos ⟨5,36,hit.symm⟩)

end CollatzMarks.Entrance
