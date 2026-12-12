import CollatzMarks.PairArrival.Senders

/-! Two smaller senders reach the penultimate value before the
first marked contact. The incoming time is unrestricted throughout. -/
namespace CollatzMarks.PairArrival
open Reverse IntervalMap PairMap

variable {q n d H : ℕ}

def Offer (k n d H : ℕ) (accept : ℕ → Prop) :=
  ∃ i≤H, ∃ p<k, accept p ∧ ∃ j, (collatzStep^[j]) p=(collatzStep^[i]) n ∧
    oddMoves p j≤oddMoves n i+d

theorem through_ten (side : Side q n) (digits : base q%3^d≤1) : Protected (base q) n 10 d := by
  apply Guard.earlier
  rw [(at_ten side).1,(at_ten side).2]
  exact ten digits

theorem first_any (side : Side q n) (digits : base q%3^d≤1) :
    Offer (base q) n d H (fun p => 0<p) ↔ 11≤H := by
  constructor
  · rintro ⟨i,le,p,low,_,j,hit,fee⟩
    by_contra! early
    exact low.not_ge (through_ten side digits i (by omega) p j hit.symm fee)
  intro le
  obtain ⟨low,hit,fee⟩ := (senders (p:=visitor q) (j:=1) digits).mpr (.inl ⟨rfl,rfl⟩)
  rw [←(at_eleven side).1] at hit
  refine ⟨11,le,_,low,by unfold visitor;omega,1,hit,?_⟩
  rwa [(at_eleven side).2]

theorem marked_from (side : Side q n)
    (guard : ∀ p, p%12=5 → Stops (base q) (4+d) (4*mark q) p) :
    Offer (base q) n d H (fun p => p%12=5) ↔ 12≤H := by
  constructor
  · rintro ⟨i,le,p,low,hp,j,hit,fee⟩
    by_contra! early
    by_cases before : i≤10
    · have safe : Stops (base q) (oddMoves n 10+d) ((collatzStep^[10]) n) p := by
        rw [(at_ten side).1,(at_ten side).2]
        exact guard p hp
      exact low.not_ge (safe.earlier before hit.symm fee)
    have eq : i=11 := by omega
    subst i
    rw [(at_eleven side).1] at hit
    rw [(at_eleven side).2] at fee
    have only := (senders_for (guard p hp)).mp ⟨low,hit,fee⟩
    unfold visitor at only
    omega
  intro le
  exact ⟨12,le,mark q,by unfold mark base;omega,by unfold mark;omega,0,
    (at_twelve side).1.symm,Nat.zero_le _⟩

theorem first_marked (side : Side q n) (digits : base q%3^d≤1) :
    Offer (base q) n d H (fun p => p%12=5) ↔ 12≤H :=
  marked_from side (fun p _ => ten digits p)

theorem first_below (side : Side q n) :
    (collatzStep^[12]) n<base q ∧ ∀ i<12, base q≤(collatzStep^[i]) n := by
  refine ⟨by rw [(at_twelve side).1];unfold mark base;omega,?_⟩
  intro i le
  by_cases early : i≤10
  · exact through_ten side (d:=0) (by rw [pow_zero,Nat.mod_one];decide) i early _ 0 rfl (Nat.zero_le _)
  rw [show i=11 by omega,(at_eleven side).1]
  unfold mark base
  omega

/-- The same pattern at every requested odd budget, above every floor,
even with the eventual orbit component prescribed in advance. -/
theorem every_orbit {z : ℕ} (positive : 0<z) (d floor : ℕ) :
    ∃ q>floor, 3^d∣base q ∧ Meet (base q) z ∧
      (∀ h, Box (2*base q) (2*base q+1) h ↔ 9≤h) ∧
      ∀ n, Side q n → ∀ H,
        (Offer (base q) n d H (fun p => 0<p) ↔ 11≤H) ∧
        (Offer (base q) n d H (fun p => p%12=5) ↔ 12≤H) := by
  let root := Nat.chineseRemainder (((by decide : Nat.Coprime 2 3).pow_left 11).pow_right d) 7 0
  obtain ⟨t,big,_,meet⟩ := Progression.meets_every_address positive 11 d root.val (floor+1)
  let q := root.val/2048+3^d*t
  have high := Nat.le_mul_of_pos_left t (by positivity : 0<3^d)
  have rem : root.val%2048=7 := root.property.1
  have eq : base q=root.val+2^11*3^d*t := by
    unfold base q
    rw [Nat.mul_assoc (2^11)]
    norm_num
    omega
  have digit : 3^d∣base q := by
    rw [eq]
    exact dvd_add (Nat.modEq_zero_iff_dvd.mp root.property.2)
      (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  refine ⟨q,by unfold q;omega,digit,by rwa [eq],(turn_three q).clocks (by decide),?_⟩
  have low : base q%3^d≤1 := by rw [Nat.mod_eq_zero_of_dvd digit];omega
  exact fun _ side _ => ⟨first_any side low,first_marked side low⟩

end CollatzMarks.PairArrival
