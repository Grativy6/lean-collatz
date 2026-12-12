import CollatzMarks.HistoryPrice.Timing

/-! The position a counts the initial zero-index groups. For k=3r
each position class mod three supplies one third of the full fibre. -/
namespace CollatzMarks.Cluster.Repeated
open Finset

def sender (k w a : ℕ) := (4^k*w-2*4^a)/3
def senders (k w : ℕ) := (range k).image (sender k w)

theorem four_mod (k : ℕ) : 4^k%3=1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih]

theorem target_mod {n k w : ℕ} (h : observed k w 1 n) : w%3=2 := by
  obtain ⟨a,_,eq⟩ := (one ..).mp h
  have := congrArg (·%3) eq
  rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod 2,Nat.mul_mod (4^k),four_mod,four_mod] at this
  omega

theorem equation {k w a : ℕ} (hw : w%3=2) (lt : a<k) :
    3*sender k w a+2*4^a=4^k*w := by
  have rem : (4^k*w)%3=2 := by rw [Nat.mul_mod,four_mod,hw]
  have rem' : (2*4^a)%3=2 := by rw [Nat.mul_mod,four_mod]
  have high : 2*4^a ≤ 4^k*w := by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) lt.le) (by omega)
  unfold sender
  omega

theorem hit {k w a : ℕ} (hw : w%3=2) (lt : a<k) :
    observed k w 1 (sender k w a) := (one ..).mpr ⟨a,lt,equation hw lt⟩

theorem inverse {k w n a : ℕ} (e : 3*n+2*4^a=4^k*w) : sender k w a=n := by
  unfold sender
  omega

theorem exact_senders {k w : ℕ} (hw : w%3=2) (n : ℕ) :
    n ∈ senders k w ↔ observed k w 1 n := by
  rw [senders,mem_image]
  constructor
  · rintro ⟨a,mem,rfl⟩
    exact hit hw (mem_range.mp mem)
  intro h
  obtain ⟨a,lt,e⟩ := (one ..).mp h
  exact ⟨a,mem_range.mpr lt,inverse e⟩

theorem inj {k w a b : ℕ} (hw : w%3=2) (ha : a<k) (hb : b<k)
    (eq : sender k w a=sender k w b) : a=b := by
  have left := equation hw ha
  have right := equation hw hb
  exact (Nat.pow_right_injective (by decide : 1 < 4)) (show 4^a=4^b by omega)

theorem sender_count {w : ℕ} (hw : w%3=2) (k : ℕ) : (senders k w).card=k := by
  rw [senders,card_image_of_injOn,card_range]
  exact fun _ a _ b ↦ inj hw (mem_range.mp a) (mem_range.mp b)

/-- Every block of three consecutive positions produces all three
residues, in an order fixed by the destination. -/
theorem power (i : ℕ) : 4^i%9=1+3*(i%3) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    omega

theorem residue {w r a : ℕ} (hw : w%3=2) (ha : a<3*r) :
    sender (3*r) w a%3=(w/3+a)%3 := by
  have eq := congrArg (·%9) (equation hw ha)
  rw [Nat.add_mod,Nat.mul_mod 2,Nat.mul_mod (4^(3*r)),power,power,
    Nat.mul_mod_right, Nat.mul_zero, Nat.add_zero,Nat.one_mul] at eq
  omega

def place (w u : ℕ) := (u+3-w/3%3)%3

def slice (r w u : ℕ) := (range r).image fun i ↦ sender (3*r) w (3*i+place w u)

theorem slice_iff {w u : ℕ} (hw : w%3=2) (hu : u<3) (r n : ℕ) :
    n ∈ slice r w u ↔ observed (3*r) w 1 n ∧ n%3=u := by
  rw [slice,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have lim := mem_range.mp hi
    have h : 3*i+place w u<3*r := by unfold place;omega
    exact ⟨hit hw h,by rw [residue hw h];unfold place;omega⟩
  rintro ⟨ok,s⟩
  obtain ⟨a,lt,e⟩ := (one ..).mp ok
  have rem := residue hw lt
  rw [inverse e] at rem
  exact ⟨a/3,mem_range.mpr (by omega),by rw [show 3*(a/3)+place w u=a by unfold place;omega,
    inverse e]⟩

theorem slice_count {w : ℕ} (hw : w%3=2) (r u : ℕ) : (slice r w u).card=r := by
  rw [slice,card_image_of_injOn,card_range]
  intro i hi j hj eq
  have il := mem_range.mp hi
  have jl := mem_range.mp hj
  have low : place w u<3 := Nat.mod_lt _ (by decide)
  have := inj hw (by omega : 3*i+place w u<3*r) (by omega : 3*j+place w u<3*r) eq
  omega

end CollatzMarks.Cluster.Repeated
