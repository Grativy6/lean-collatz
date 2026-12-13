import CollatzMarks.SievePath.Packed

/-! Split a surviving prefix into two children. Exactly one gains
an odd step. Trim after every split, before the next one. -/
namespace CollatzMarks.SievePath
open Finset Thin
variable {a d k j : ℕ}

def survivors (a d : ℕ) := (range (2^d)).filter (alive a d)
def parents (a d : ℕ) := (range (2^(d+1))).filter (alive a d)

theorem periodic (a d k : ℕ) : alive a d (k%2^d) ↔ alive a d k := by
  have eq (i : ℕ) (le : i≤d) : score a i (k%2^d)=score a i k := by
    rw [←score_period, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le),score_period]
  exact ⟨fun h i le => (eq i le) ▸ h i le,fun h i le => (eq i le).symm ▸ h i le⟩

theorem out (init : (start a k)%3≠0) (no : k%2^d∉survivors a d) :
    Resolved (start a k) := by
  apply resolves (d:=d) init
  exact fun h => no (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
    (periodic a d k).mpr h⟩)

theorem twin (a d k : ℕ) : alive a d (2^d+k) ↔ alive a d k := by
  rw [←periodic a d (2^d+k),Nat.add_mod_left,periodic]

theorem step_set (a d : ℕ) :
    survivors a (d+1)=(parents a d).filter (fun k => bar (d+1)≤score a (d+1) k) := by
  ext k
  simp only [survivors,parents,mem_filter]
  constructor
  · rintro ⟨le,pass⟩
    exact ⟨⟨le,fun i low => pass _ (by omega)⟩,pass _ le_rfl⟩
  rintro ⟨⟨le,pass⟩,after⟩
  refine ⟨le,?_⟩
  intro i low
  rcases low.eq_or_lt with rfl|short
  · exact after
  exact pass i (by omega)

/-- A fixed class of low bits survives at both children or neither.
The mask need not specify all the bits read by the score. -/
theorem branches (a d B : ℕ) (f : ℕ → Prop) [DecidablePred f]
    (fixed : ∀ k, f (2^d+k) ↔ f k) :
    (∑ k ∈ parents a d with f k, B^score a (d+1) k)=
      (1+B)*(∑ k ∈ survivors a d with f k, B^score a d k) := by
  rw [parents,survivors,filter_filter,filter_filter,sum_filter,sum_filter,pow_succ 2 d,
    Nat.mul_two,sum_range_add,←sum_add_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro k _
  simp only [twin,fixed]
  by_cases keep : alive a d k ∧ f k
  · simp only [if_pos keep]
    rcases Thin.split a d k with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r,pow_succ] <;> ring
  simp [keep]

def packed (B h seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | d+1 => trim B (bar (h+d+1)) ((1+B)*packed B h seed d)

theorem exact {B h seed : ℕ} (enough : 2^(h+d)<B) (a : ℕ) (f : ℕ → Prop) [DecidablePred f]
    (fixed : ∀ i≥h, ∀ k, f (2^i+k) ↔ f k)
    (base : seed=∑ k ∈ survivors a h with f k, B^score a h k) :
    packed B h seed d=∑ k ∈ survivors a (h+d) with f k, B^score a (h+d) k := by
  induction d with
  | zero => exact base
  | succ d ih =>
    rw [←Nat.add_assoc] at enough
    have lo := (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ (h+d))).trans_lt enough
    have size : ((parents a (h+d)).filter f).card<B :=
      (card_filter_le _ _).trans_lt ((card_filter_le _ _).trans_lt (by rwa [card_range]))
    rw [packed,ih lo,←branches _ _ _ _ (fixed _ (by omega)),←Nat.add_assoc,step_set,
      filter_comm,truncate _ _ size]

def width (d i : ℕ) := packed (2^(d+1)+1) 0
  (if bar 0 ≤ i then (2^(d+1)+1)^i else 0) d % 2^(d+1)

private theorem init (a B : ℕ) :
    (if bar 0 ≤ odds 11 a then B^odds 11 a else 0)=
      ∑ k ∈ survivors a 0 with True, B^score a 0 k := by
  have eq : alive a 0 0 ↔ bar 0 ≤ odds 11 a := by simp [alive,score,start]
  simp [survivors,sum_filter,eq,score,start]

theorem width_eq (a d : ℕ) : width d (odds 11 a)=(survivors a d).card := by
  have high : 2^d<2^(d+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have low : (survivors a d).card≤2^d := (card_filter_le _ _).trans_eq (card_range _)
  have eq := unpacked (survivors a d) (score a d) (B:=2^(d+1)+1) (by omega)
  rw [Nat.add_sub_cancel] at eq
  unfold width
  rw [exact (by rw [Nat.zero_add];omega) a (fun _ => True) (by simp) (init _ _)]
  simpa only [Nat.zero_add,filter_true] using eq

end CollatzMarks.SievePath
