import CollatzMarks.VisitRay.Ordinary

/-! Fix an ordinary deadline i and an allowance d. Each
visitor route has its own stride along the target progression.
The free factor 12 keeps both starts in their checkpoint classes. -/
namespace CollatzMarks.VisitRay
open Reverse Entrance
open private iterate_positive from CollatzMarks.MarkSieve
variable {n d i p j k u : ℕ}

def By (n d i : ℕ) := ∃ p<n, p%12=5 ∧ Seen p n d i

def stride (n d i : ℕ) := 2^halves n i * (12*3^d)
def target (n d i k : ℕ) := n+stride n d i*k
def velocity (n d i p j : ℕ) :=
  2^halves p j * (12*3^(oddMoves n i+d-oddMoves p j))
def guest (n d i p j k : ℕ) := p+velocity n d i p j*k

/-- A route can be recorded even if its source is currently too large. -/
def Ready (n d i p j : ℕ) :=
  p%12=5 ∧ (collatzStep^[j]) p=(collatzStep^[i]) n ∧ oddMoves p j ≤ oddMoves n i+d

theorem at_base (n d i : ℕ) : By n d i ↔ ∃ p<n, ∃ j, Ready n d i p j := by
  constructor
  · rintro ⟨p,small,mark,seen⟩
    obtain ⟨j,hit,cost⟩ := at_last.mp seen
    exact ⟨p,small,j,mark,hit,cost⟩
  rintro ⟨p,small,j,mark,hit,cost⟩
  exact ⟨p,small,mark,at_last.mpr ⟨j,hit,cost⟩⟩

theorem tag (p b h k : ℕ) :
    (p+2^b*(12*3^h)*k)%12=p%12 := by
  rw [show 2^b*(12*3^h)*k=12*(2^b*3^h*k) by ring, Nat.add_mul_mod_self_left]

theorem target_mark (n d i k : ℕ) : target n d i k%12=n%12 :=
  tag n (halves n i) d k

theorem shift (n i b k : ℕ) :
    (collatzStep^[i]) (target n b i k) =
      (collatzStep^[i]) n+12*3^(oddMoves n i+b)*k ∧
    oddMoves (target n b i k) i=oddMoves n i := by
  rw [target,stride,Nat.mul_assoc (2^_) (12*_) k]
  obtain ⟨hit,cost⟩ := push n i
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2∣12) (3^b)) k)
  exact ⟨by rw [hit,pow_add];ring,cost⟩

theorem move (fee : oddMoves p j ≤ oddMoves n i+d) (k : ℕ) :
    (collatzStep^[j]) (guest n d i p j k) =
      (collatzStep^[j]) p+12*3^(oddMoves n i+d)*k ∧
    oddMoves (guest n d i p j k) j=oddMoves p j := by
  have h := shift p j (oddMoves n i+d-oddMoves p j) k
  rw [Nat.add_sub_of_le fee] at h
  exact h

theorem Ready.up (ok : Ready n d i p j) (k : ℕ) :
    Ready (target n d i k) d i (guest n d i p j k) j := by
  obtain ⟨a,b⟩ := shift n i d k
  obtain ⟨c,e⟩ := move ok.2.2 k
  exact ⟨(tag ..).trans ok.1,by rw [a,c,ok.2.1],by rw [b,e]; exact ok.2.2⟩

theorem down (pos : 0<n) (ok : Ready (target n d i k) d i u j) :
    ∃ p, Ready n d i p j ∧ u=guest n d i p j k := by
  obtain ⟨mark,meet,fee⟩ := ok
  obtain ⟨a,b⟩ := shift n i d k
  rw [b] at fee
  rw [a] at meet
  let e := oddMoves n i+d-oddMoves u j
  have eq : 12*3^(oddMoves n i+d)*k=3^oddMoves u j*(12*3^e*k) := by
    conv_lhs => rw [←Nat.add_sub_of_le fee]
    unfold e; rw [pow_add];ring
  rw [eq] at meet
  obtain ⟨p,base,arrive,cost⟩ := pull
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2∣12) (3^e)) k)
    (iterate_positive pos i) meet
  have line : u=guest n d i p j k := by
    unfold guest velocity halves
    rw [cost,Nat.mul_assoc (2^_) (12*_) k]
    exact base
  exact ⟨p,⟨(tag ..).symm.trans (line ▸ mark : guest n d i p j k%12=5),
    arrive,cost.trans_le fee⟩,line⟩

theorem exact_test (pos : 0<n) (d i k : ℕ) :
    By (target n d i k) d i ↔ ∃ p j, Ready n d i p j ∧ guest n d i p j k < target n d i k := by
  rw [at_base]
  constructor
  · rintro ⟨u,low,j,ok⟩
    obtain ⟨p,link,eq⟩ := down pos ok
    exact ⟨p,j,link,eq ▸ low⟩
  rintro ⟨p,j,ok,low⟩
  exact ⟨_,low,j,ok.up k⟩

end CollatzMarks.VisitRay
