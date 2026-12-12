import CollatzMarks.WideGuard

/-! Price the two screens on identical inputs. Split 128 binary
addresses from 6561 ternary ones. All but one ternary row exclude
the six families, so an 81-row sum plus one correction suffices. -/
namespace CollatzMarks.Wide
open Finset
open private rectangle across from CollatzMarks.PairGate

private def whole (a : ℕ) : Prop := a%9=6 ∨ (a%9=0 ∧ (a%27≠9 ∨ a%81=63))
private def half (a : ℕ) : Prop := a%9=3 ∨ (a%3=2 ∧ a%27≠17 ∧ a%27≠26)
private instance (a : ℕ) : Decidable (whole a) := by unfold whole;infer_instance
private instance (a : ℕ) : Decidable (half a) := by unfold half;infer_instance

private def outside (b : ℕ) := if ¬entered b then 1 else 0
private def outsideOdd (b : ℕ) := if b%2=1 ∧ ¬entered b then 1 else 0
private def cost (a b : ℕ) : ℕ :=
  if a=4920 then across b
  else if whole a then outside b else if half a then outsideOdd b else 0

private theorem same_cost (q : ℕ) :
    (if guard q then 1 else 0) = cost (q%6561) (q%128) := by
  simp only [cost,across,outside,outsideOdd,whole,half,
    Nat.mod_mod_of_dvd q (by decide : 9 ∣ 6561),
    Nat.mod_mod_of_dvd q (by decide : 27 ∣ 6561),
    Nat.mod_mod_of_dvd q (by decide : 81 ∣ 6561),
    Nat.mod_mod_of_dvd q (by decide : 3 ∣ 6561),
    Nat.mod_mod_of_dvd q (by decide : 2 ∣ 128),
    Nat.mod_mod_of_dvd q (by decide : 64 ∣ 128),
    Nat.mod_mod_of_dvd q (by decide : 128 ∣ 128)]
  by_cases first : q%6561=4920
  · have prior : q%9=6 ∧ q%81=60 := by omega
    simp [guard,PairGate.active,PairGate.keep,first,prior]
  have simple : guard q ↔ PairGate.keep q ∧ ¬entered q := by
    constructor
    · exact fun h => ⟨h.1.1,fun hit => first (h.2 hit)⟩
    · rintro ⟨kept,no⟩
      refine ⟨⟨kept,?_⟩,fun hit => (no hit).elim⟩
      unfold entered at no
      split
      · exact ⟨fun h => no (.inl (by omega)),fun h => no (.inr (.inl (by omega)))⟩
      · exact ⟨fun h => no (.inl h),fun h => no (.inr (.inl h))⟩
  have rep : entered (q%128) ↔ entered q := by
    unfold entered
    simp only [Nat.mod_mod_of_dvd q (by decide : 16 ∣ 128),
      Nat.mod_mod_of_dvd q (by decide : 32 ∣ 128),
      Nat.mod_mod_of_dvd q (by decide : 64 ∣ 128),
      Nat.mod_mod_of_dvd q (by decide : 128 ∣ 128)]
  simp only [simple,rep,PairGate.keep,if_neg first]
  by_cases yes : entered q
  · simp [yes]
  simp only [yes,not_false_eq_true,and_true,ite_true]
  split_ifs <;> omega

private def row (a : ℕ) : ℕ := if whole a then 111 else if half a then 58 else 0

set_option maxRecDepth 8192 in
private theorem price (a : ℕ) :
    (∑ b ∈ range 128, cost a b) = row (a%81) + if a=4920 then 14 else 0 := by
  have one : (∑ b ∈ range 128, across b)=125 := by decide +kernel
  have two : (∑ b ∈ range 128, outside b)=111 := by decide +kernel
  have three : (∑ b ∈ range 128, outsideOdd b)=58 := by decide +kernel
  by_cases first : a=4920
  · subst a
    simp only [cost,if_true,one]
    decide +kernel
  have eq : row (a%81)=row a := by
    simp only [row,whole,half,Nat.mod_mod_of_dvd a (by decide : 9∣81),
      Nat.mod_mod_of_dvd a (by decide : 27∣81),Nat.mod_mod_of_dvd a (by decide : 3∣81),
      Nat.mod_mod_of_dvd a (by decide : 81∣81)]
  rw [eq]
  by_cases all : whole a
  · simp only [row,cost,if_neg first,if_pos all,two,add_zero]
  by_cases odd : half a
  · simp only [row,cost,if_neg first,if_neg all,if_pos odd,three,add_zero]
  simp only [row,cost,if_neg first,if_neg all,if_neg odd,sum_const_zero,add_zero]

private theorem blocks (f : ℕ → ℕ) (n m : ℕ) :
    (∑ q ∈ range (n*m), f (q%n)) = m * ∑ q ∈ range n, f q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,Nat.succ_mul]
    congr 1
    refine sum_congr rfl fun q hq => ?_
    rw [Nat.mul_comm n m,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (mem_range.mp hq)]

theorem count_guard : ((range 839808).filter guard).card=284810 := by
  rw [card_filter]
  calc
    _ = ∑ q ∈ range (6561*128), cost (q%6561) (q%128) := sum_congr rfl fun q _ => same_cost q
    _ = ∑ a ∈ range 6561, ∑ b ∈ range 128, cost a b :=
      rectangle 6561 128 (by decide) (by decide) (by decide) cost
    _ = ∑ a ∈ range 6561, (row (a%81) + if a=4920 then 14 else 0) :=
      sum_congr rfl fun a _ => price a
    _ = 284810 := by
      have h := blocks row 81 81
      have one : (∑ q ∈ range 81, row q)=3516 := by decide +kernel
      rw [show 81*81=6561 by decide,one] at h
      rw [sum_add_distrib,h,sum_ite_eq']
      norm_num

theorem same_grid : ((range 839808).filter PairGate.active).card=296865 := by
  have h := blocks (fun q => if PairGate.active q then 1 else 0) 10368 81
  have one := PairGate.count_active
  rw [card_filter] at one ⊢
  rw [show 10368*81=839808 by decide,one] at h
  simpa only [← PairGate.active_period] using h

private theorem restrict (s : Finset ℕ) :
    (s.filter PairGate.active).filter guard=s.filter guard := by
  ext x
  simp only [mem_filter,guard]
  tauto

theorem savings : ((range 839808).filter (fun q => PairGate.active q ∧ ¬guard q)).card=12055 := by
  have h := card_filter_add_card_filter_not (s:=(range 839808).filter PairGate.active) guard
  rw [restrict,count_guard,filter_filter,same_grid] at h
  omega

end CollatzMarks.Wide
