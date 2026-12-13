import CollatzMarks.Mixed.Pruned

/-! At surplus twelve the first rise length matters. Its third
binary digit distinguishes r=2 from r≥3 on the stated domain. -/
namespace CollatzMarks.Entrance
open IntervalMap ExitBudget
variable {r k w m c : ℕ}

def depth (n : ℕ) := if n%8=3 then 2 else 3

theorem read_depth (t : Turn k r) (le : 2≤r) : depth k=min r 3 := by
  have tag := phase t le
  obtain ⟨u,start,odd,_⟩ := t
  unfold depth
  by_cases h : r=2
  · subst r;norm_num at start;split <;> omega
  have : 2^3∣k+1 := (pow_dvd_pow 2 (by omega : 3≤r)).trans ⟨u,start⟩
  norm_num at this;split <;> omega

def twelve (k : ℕ) := Pruned.check (depth k) 12 1 k || Pruned.check 3 12 2 k

theorem twelve_iff (turn : Turn k r) (long : 2≤r) (large : 6^12≤k) :
    Has k r 12 ↔ twelve k=true := by
  rw [all_rises turn long large (by decide : 0<3) (cutoff_four (by decide)),clipped,
    twelve,read_depth turn long,Pruned.check_eq,Pruned.check_eq,min_eq_right (by omega : 3≤r+1)]

private theorem same_check (tag : k ≡ w [MOD 531441])
    (left : 2^m∣c*(k+1)) (right : 2^m∣c*(w+1)) (p : 0<c) :
    Pruned.check m 12 c k=Pruned.check m 12 c w := by
  obtain ⟨u,a⟩ := left
  obtain ⟨v,b⟩ := right
  rw [Pruned.check,Pruned.check,column_eq (d:=12) tag u v a b p]

theorem same_twelve (tag : k ≡ w [MOD 531441]) (bits : k%8=w%8)
    (hard : k%4=3) : twelve k=twelve w := by
  have side : w%4=3 := by omega
  have second := same_check (m:=3) (c:=2) tag (by norm_num;omega) (by norm_num;omega)
    (by decide)
  unfold twelve depth
  rw [bits,second]
  split
  · rw [same_check (m:=2) (c:=1) tag (by norm_num;omega) (by norm_num;omega) (by decide)]
  rw [same_check (m:=3) (c:=1) tag (by norm_num;omega) (by norm_num;omega) (by decide)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem cases_twelve :
    twelve 1569411=false ∧ twelve 3695175=true ∧
    twelve 2277999=false ∧ twelve 860823=false := by decide +kernel

theorem split_twelve (t : Turn k r) (long : 2≤r) (size : 6^12≤k)
    (tag : k%531441=506529) : Has k r 12 ↔ 3≤r := by
  rw [twelve_iff t long size]
  have mark := phase t long
  have h := read_depth t long
  unfold depth at h
  by_cases e : k%8=3
  · rw [same_twelve (w:=1569411) tag e mark,cases_twelve.1]
    rw [if_pos e] at h
    exact iff_of_false (by decide) (by clear * - h;omega)
  have b : k%8=3695175%8 := by clear * - e mark;norm_num;omega
  rw [same_twelve (w:=3695175) tag b mark,cases_twelve.2.1]
  rw [if_neg e] at h
  exact iff_of_true rfl (by clear * - h;omega)

end CollatzMarks.Entrance
