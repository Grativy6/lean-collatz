import CollatzMarks.MovingCut.Scale

/-! A target x in this interval can be tested using the older
inverse search. The smaller bound is always compared with the
original n. -/
namespace CollatzMarks.MovingCut
open Thin Across
open private count_le profile_end from CollatzMarks.Window
variable {a b n x p i : ℕ}

def Band (n b a x : ℕ) :=
  2^b*n ≤ 3^a*(x+1) ∧ 3^a*(x+1) ≤ 2^b*(n+1)

def Entry (n a x : ℕ) :=
  ∃ p < n, p%12=5 ∧ ∃ i, (shortcut^[i]) p=x ∧ a+odds i p ≤ 12

theorem multiplier (mark : p%12=5) (size : p+12 ≤ n) (band : Band n b a x)
    (cost : a ≤ 1) (go : (shortcut^[i]) p=x) (cap : a+odds i p ≤ 12) :
    2^(b+i) < 3^(a+odds i p) := by
  by_contra! no
  by_cases small : p < 1044
  · have len := short size band.1 cost go cap
    have hi := table ⟨p/12,by omega⟩ i (List.mem_range.mpr len)
    have ok : test (p/12) i a = true := by interval_cases a; exact hi.1; exact hi.2
    have eq : shortcutProfile i p=(odds i p,x) :=
      Prod.ext rfl ((profile_end ..).trans go)
    rw [test,show 5+12*(p/12)=p by omega,eq] at ok
    have lt := (of_decide_eq_true ok).resolve_left (by omega)
    have take := Nat.clog_le_of_le_pow no
    have lower := Nat.mul_le_mul_left (2^i) ((Nat.mul_le_mul_left (2^b) size).trans band.1)
    rw [←Nat.mul_assoc,←pow_add,Nat.add_comm i b] at lower
    exact (lower.trans_lt lt).not_ge
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (max_le (Nat.le_add_left ..) take)))
  have lim : odds i p ≤ i := count_le ..
  have bound := (Side.scaled (Nat.add_sub_of_le lim)).2
  rw [go] at bound
  have pay : 2^(b+i)*(p+12) ≤ 3^(a+odds i p)*(p+2^(i-odds i p)) := calc
    _ = 2^i*(2^b*(p+12)) := by rw [pow_add]; ring
    _ ≤ 2^i*(3^a*(x+1)) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ size).trans band.1)
    _ = 3^a*(2^i*(x+1)) := by ring
    _ ≤ _ := by rw [pow_add,Nat.mul_assoc (3^a) (3^_)]; exact Nat.mul_le_mul_left _ bound
  let h := a+odds i p
  have extra : 2^h*2^(i-odds i p) ≤ 2^(b+i)*2 := by
    rw [←pow_add,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold h;omega)
  apply (amp (by omega : 1044 ≤ p) cap no).not_ge
  calc
    _ = 2^h*(2^(b+i)*(p+12)) := by unfold h; ring
    _ ≤ _ := Nat.mul_le_mul_left _ pay
    _ = 3^h*(2^h*p)+3^h*(2^h*2^(i-odds i p)) := by unfold h; ring
    _ ≤ 3^h*(2^h*p)+3^h*(2^(b+i)*2) := Nat.add_le_add_left (Nat.mul_le_mul_left _ extra) _
    _ = _ := by unfold h; ring

theorem entry_iff (mark : n%12=5) (band : Band n b a x) (cost : a ≤ 1) :
    Entry n a x ↔ Reach b a x := by
  constructor
  · rintro ⟨p,small,rem,i,go,cap⟩
    exact ⟨p,rem,i,go,cap,multiplier rem (by omega) band cost go cap⟩
  rintro ⟨p,rem,i,go,cap,gain⟩
  have pay := (Side.scaled (Nat.add_sub_of_le (show odds i p ≤ i from count_le ..))).1
  rw [go] at pay
  have below : 3^(a+odds i p)*(p+1) < 3^(a+odds i p)*(n+1) := calc
    _ = 3^a*(3^odds i p*(p+1)) := by rw [pow_add,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ pay
    _ = 2^i*(3^a*(x+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ band.2
    _ = 2^(b+i)*(n+1) := by rw [pow_add]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right gain (Nat.succ_pos _)
  have := Nat.lt_of_mul_lt_mul_left below
  exact ⟨p,by omega,rem,i,go,cap⟩

end CollatzMarks.MovingCut
