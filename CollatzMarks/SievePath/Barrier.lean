import CollatzMarks.SievePath.Floor

/-! All times use the same rational lower bound on the number of
odd inputs. The two integer comparisons include the additive
slack from the verified orbit floor. -/
namespace CollatzMarks.SievePath
open Thin
variable {a k d n t i : ℕ}

def bar (d : ℕ) := (306*d+2805)/485

private theorem step : 1048577^485*3^306≤2097152^485 := by decide +kernel
private theorem intercept : (32:ℕ)^485<3^485*3^1046 := by decide +kernel

set_option exponentiation.threshold 2048 in
theorem ratio (low : 485*i+1046≤306*t) :
    32*1048577^t*3^i<3*2097152^t := by
  by_contra! weak
  have h := Nat.pow_le_pow_left weak 485
  have est := Nat.pow_le_pow_left step t
  rw [mul_pow,pow_right_comm 1048577,pow_right_comm 2097152] at est
  have upper : 32^485*3^(i*485)<3^485*3^(306*t) := by
    calc
      _ < (3^485*3^1046)*3^(i*485) := Nat.mul_lt_mul_of_pos_right intercept (by positivity)
      _ ≤ _ := by
        rw [Nat.mul_assoc,←pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have cost := Nat.mul_lt_mul_of_pos_left upper (by positivity : 0<(1048577^t)^485)
  rw [mul_pow,mul_pow,mul_pow,←pow_mul 3 i] at h
  rw [←pow_mul 3 306] at est
  have finish := Nat.mul_le_mul_left (3^485) est
  rw [Nat.mul_left_comm] at finish
  apply cost.not_ge
  exact finish.trans (h.trans_eq (by ring))

theorem enough (init : n%3≠0) (bad : ¬Resolved n) (d : ℕ) :
    bar d ≤ odds (11+d) n := by
  by_contra! low
  exact (needed init bad (11+d)).not_gt (ratio (by unfold bar at low;omega))

theorem previous (r : ℕ) : 5*r+5≤bar (8*r) := by unfold bar;omega

/-- The prefix test cannot keep a start missed by the earlier
eight-step score test at the same horizon. -/
def alive (a d k : ℕ) := ∀ j≤d, bar j ≤ score a j k

instance : Decidable (alive a d k) := by unfold alive;infer_instance

theorem resolves (init : (start a k)%3≠0) (no : ¬alive a d k) :
    Resolved (start a k) := by
  by_contra bad
  exact no (fun j _ => enough init bad j)

theorem retained {r : ℕ} (ok : alive a (8*r) k) :
    k%2^(8*r)∈remaining a r := by
  rw [remaining,Finset.mem_filter,score_period]
  exact ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),(previous r).trans (ok _ le_rfl)⟩

theorem conclude (go : ∀ a<4478976, ∀ k, Refined.Candidate (start a k) →
    (start a k)%3≠0 → Resolved (start a k)) : CollatzTarget := by
  apply Refined.collatz_iff_refined_meetings.mpr
  intro n c
  let a := n%4478976
  let k := n/4478976
  have eq : start a k=n := Nat.mod_add_div _ _
  have init : (start a k)%3≠0 := by
    have tags : TernaryCandidate (n%2187) := of_decide_eq_true (Bool.and_eq_true_iff.mp c.2).1
    rw [eq];have := ((ternary_period _).mp tags).1;omega
  have res := go a (Nat.mod_lt _ (by decide)) k (eq.symm ▸ c) init
  rwa [eq] at res

theorem all_prefixes : CollatzTarget ↔
    ∀ a<4478976, ∀ k, Refined.Candidate (start a k) → ∃ d, ¬alive a d k := by
  constructor
  · intro yes a le k cand
    obtain ⟨b,off⟩ := collatz_iff_exit.mp yes a le k cand
    exact ⟨_,fun good => off (retained good)⟩
  intro h
  apply conclude
  intro a low k hc init
  obtain ⟨_,no⟩ := h a low k hc
  exact resolves init no

end CollatzMarks.SievePath
