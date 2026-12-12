import CollatzMarks.HistoryPrice.OneEarlier

/-! A backward source that can lower the price is detected by
divisibility at one threshold and one more ternary digit. -/
namespace CollatzMarks.Receiver
open Cluster Wide Origin Roll

def saves (n p k : ℕ) := 2^k*(4*(4*p+3)) < 3^k*(n+1)

def Threshold (n p k : ℕ) :=
  0<k ∧ ¬saves n p (k-1) ∧ saves n p k

def probe (p k : ℕ) :=
  3^k ∣ 4*p+3 ∧ (2^k*((4*p+3)/3^k))%3≠1

instance (p k : ℕ) : Decidable (probe p k) := by unfold probe;infer_instance

private theorem rises {n p j k : ℕ} (old : saves n p j) (le : j≤k) :
    saves n p k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' le
  unfold saves at *
  rw [pow_add,pow_add,Nat.mul_assoc,Nat.mul_assoc]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left old (Nat.two_pow_pos _))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) d))

private theorem cuts {n p j k : ℕ} (h : Threshold n p k) :
    saves n p j ↔ k≤j := by
  exact ⟨fun yes => Nat.le_of_not_gt fun low => h.2.1 (rises yes (by omega)),
    rises h.2.2⟩

private theorem factor {p k u : ℕ} (eq : 4*p+3=3^k*u) :
    (4*p+3)/3^k=u := by rw [eq,Nat.mul_div_cancel_left _ (by positivity)]

theorem probe_iff {p x r : ℕ} (src : Source p x r) (k : ℕ) :
    probe p k ↔ k≤r := by
  obtain ⟨ph,u,eq,h⟩ := src
  unfold phase at ph
  constructor
  · rintro ⟨dv,bit⟩
    by_contra! gt
    obtain ⟨z,e⟩ := dv
    rw [factor e] at bit
    obtain ⟨j,ek⟩ := Nat.exists_eq_add_of_le (by omega : r+1≤k)
    rw [ek,pow_add,pow_succ,Nat.mul_assoc,Nat.mul_assoc] at e
    have raw := Nat.eq_of_mul_eq_mul_left (show 0<3^r by positivity) (eq.symm.trans e)
    cases j with
    | zero =>
      rw [ek,Nat.add_zero] at bit
      rw [raw,pow_zero,one_mul,show r+2=r+1+1 by omega,pow_succ 2 (r+1)] at h
      rw [show 2^(r+1)*2*(3*z)=6*(2^(r+1)*z) by ring] at h
      omega
    | succ j =>
      rw [raw,pow_succ' 3 j] at h
      rw [show 2^(r+2)*(3*(3*3^j*z))=9*(2^(r+2)*(3^j*z)) by ring] at h
      omega
  · intro le
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [pow_add 3,Nat.mul_assoc] at eq
    refine ⟨⟨_,eq⟩,?_⟩
    rw [factor eq]
    cases j with
    | zero =>
      rw [pow_zero,one_mul]
      rw [Nat.add_zero,pow_add,Nat.mul_right_comm] at h
      norm_num at h
      omega
    | succ j =>
      rw [pow_succ' 3,Nat.mul_assoc 3,Nat.mul_left_comm _ 3]
      omega

open private peel_pow from CollatzMarks.Origin

theorem cheaper_iff {n p k : ℕ} (h : Threshold n p k) :
    best (27*p+20)<n ↔ probe p k := by
  cases dec : Origin.decode p with
  | none =>
    have miss := (no_source p).mp dec
    have off : ¬probe p k := by
      intro hit
      have : 3 ∣ 4*p+3 :=
        (show 3∣3^k from dvd_pow_self _ h.1.ne').trans hit.1
      omega
    have first : ¬saves n p 0 := mt (cuts h).mp (by have := h.1;omega)
    norm_num [saves] at first
    have row := best_exit p
    have ep := peel_pow (by omega : (4*p+3)%3≠0) 0
    norm_num at ep
    rw [ep] at row
    norm_num at row
    refine iff_of_false ?_ off
    split at row <;> omega
  | some z =>
    obtain ⟨x,r⟩ := z
    have src := (exact_source ..).mp dec
    rw [recovered src,probe_iff src,←cuts h]
    obtain ⟨_,u,a,b⟩ := src
    have e : 2^r*(4*(4*p+3))=3^r*(x+1) := by rw [a,b];ring
    rw [saves,e,Nat.mul_lt_mul_left (by positivity)]
    omega

/-- The next ternary digit is sufficient. -/
theorem same_digit {p p' k : ℕ} (e : p≡p' [MOD 3^(k+1)]) :
    probe p k ↔ probe p' k := by
  have eq := (e.mul_left 4).add_right 3
  rw [Nat.ModEq,pow_succ] at eq
  have both := congrArg (· % 3^k) eq
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at both
  unfold probe
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,both]
  have digit := congrArg (· / 3^k) eq
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at digit
  rw [Nat.mul_mod,digit,←Nat.mul_mod]

end CollatzMarks.Receiver
