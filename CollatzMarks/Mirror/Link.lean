import CollatzMarks.Mirror.Unique

/-! The two family prices give a test on one actual partner. -/
namespace CollatzMarks.Mirror
open Reverse
open private room from CollatzMarks.Mirror.Transfer

variable {r d s m h a u x v p q : ℕ}

theorem Price.least {b : Bool} (P : Price b r d s h) :
    LeastPrice b (r+d) (r+d+(s+d)) := by
  obtain ⟨a,root⟩ := P.witness
  refine ⟨Nat.le_add_right ..,?_,?_⟩
  · rw [Nat.add_sub_cancel_left]
    exact (price_iff ..).mpr ⟨by have := P.rise;omega,by have := P.paid;omega,
      a,_,P.qualifies root⟩
  intro k ok
  by_contra! cheap
  obtain ⟨_,a,t,qual⟩ := required ok
  have large := room P.cover qual
  rw [show k=k-d+d by omega] at qual
  obtain ⟨w,p,j,_,_,_,small,mark,_,div,first,bill⟩ :=
    realize_bits P.rise (by omega : 0<k-d) qual 0 1 (by decide) (2^r-1) 0
      (by rw [Nat.sub_add_cancel (Nat.two_pow_pos r)])
  obtain ⟨u,start⟩ := div
  have := (P.extract start small mark first (by omega)).2.1
  omega

/-- The number of odd steps to attach before the ordinary partner. -/
theorem Price.gap (P : Price false r d s h) (Q : Price true r d m h) :
    m=s+1 ∨ m=s+2 := by
  have := premium P.least Q.least
  omega

/-- p is a checkpoint which first takes a two-cut. In the second
case it then takes a one-cut to the unrestricted partner q. -/
def Link (s m p q : ℕ) : Prop :=
  p%12=5 ∧ ((m=s+1 ∧ 3*p+1=4*q) ∨ (m=s+2 ∧ 9*p+7=8*q))

def Gate (s m q : ℕ) : Prop :=
  (m=s+1 ∧ q%9=4) ∨ (m=s+2 ∧ q%27=20)

theorem gate_iff : Gate s m q ↔ ∃ p, Link s m p q := by
  constructor
  · rintro (⟨one,rem⟩|⟨two,rem⟩)
    · exact ⟨(4*q-1)/3,by omega,.inl ⟨one,by omega⟩⟩
    · exact ⟨(8*q-7)/9,by omega,.inr ⟨two,by omega⟩⟩
  rintro ⟨p,mark,⟨one,eq⟩|⟨two,eq⟩⟩
  · exact .inl ⟨one,by omega⟩
  exact .inr ⟨two,by omega⟩

/-- At the minimum price, stripping the initial one or two odd
operations gives the arithmetic record of the unrestricted partner. -/
theorem Passage.peel (marked : Passage true r d m h u p) (gap : m=s+1 ∨ m=s+2) :
    ∃ q, Link s m p q ∧ Passage false r d s h u q := by
  obtain ⟨a,x,v,root,bal,term,orig⟩ := marked
  change x+1=3^(m-1)*v at term
  change p%12=5 ∧ 3*p+5=4*2^(m-1)*v at orig
  rw [Nat.mul_assoc] at orig
  rcases gap with rfl|rfl
  · rw [Nat.add_sub_cancel] at orig term
    exact ⟨(3*p+1)/4,⟨orig.1,.inl ⟨rfl,by omega⟩⟩,a,x,v,root,bal,term,
      show (3*p+1)/4+1=2^s*v by omega⟩
  rw [show s+2-1=s+1 by omega,pow_succ' 2 s,Nat.mul_assoc 2] at orig
  rw [show s+2-1=s+1 by omega,pow_succ' 3 s,Nat.mul_assoc] at term
  refine ⟨(9*p+7)/8,⟨orig.1,.inr ⟨rfl,by omega⟩⟩,a,x,3*v,root,bal,?_,?_⟩
  · change x+1=3^s*(3*v)
    rw [Nat.mul_left_comm,term]
  change (9*p+7)/8+1=2^s*(3*v)
  rw [Nat.mul_left_comm]
  omega

theorem Passage.prepend (any : Passage false r d s h u q) (link : Link s m p q) :
    Passage true r d m h u p := by
  obtain ⟨a,x,v,root,bal,term,orig⟩ := any
  change x+1=3^s*v at term
  change q+1=2^s*v at orig
  obtain ⟨mark,⟨rfl,one⟩|⟨rfl,two⟩⟩ := link
  · refine ⟨a,x,v,root,bal,term,?_⟩
    change p%12=5 ∧ 3*p+5=4*2^s*v
    rw [Nat.mul_assoc,←orig]
    omega
  have three : 3∣2^s*v := by rw [←orig];omega
  obtain ⟨z,hz⟩ := (((by decide : Nat.Coprime 3 2).pow_right s).dvd_of_dvd_mul_left three)
  rw [hz,Nat.mul_left_comm] at orig
  refine ⟨a,x,z,root,bal,?_,?_⟩
  · change x+1=3^(s+1)*z
    rw [term,hz,pow_succ,Nat.mul_assoc]
  change p%12=5 ∧ 3*p+5=4*2^(s+1)*z
  rw [Nat.mul_assoc,pow_succ',Nat.mul_assoc]
  omega

end CollatzMarks.Mirror
