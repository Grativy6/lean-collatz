import CollatzMarks.Climbs.Envelope

/-! A large enough endpoint near 3^R u / 2^H determines both
clock counts. The two comparison intervals are separated by an
integer multiple of the visitor's leading term. -/
namespace CollatzMarks.Climbs

structure Near (u R H y : ℕ) : Prop where
  low : 3^R*u ≤ 2^H*(y+2)
  high : 2^H*y ≤ 3^R*u+2^H
  big : 4*4^H < 3^R*u

variable {u R H y g b s P V Q M : ℕ}

private theorem error_lt (limit : 4*4^H<Q) (le : 3^b*P≤Q)
    (large : 3≤P) (pairs : b≤g) :
    2*2^H*(2*(3^b*2^(g-b))) < 2^g*Q := by
  by_cases low : b≤H
  · have a : 3^b*2^(H-b)≤4^H := calc
      _ ≤ 4^b*4^(H-b) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
        (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [←pow_add,Nat.add_sub_of_le low]
    have eq : 2^H*2^(g-b)=2^g*2^(H-b) := by rw [←pow_add,←pow_add];congr 1;omega
    calc
      _ = 4*3^b*(2^H*2^(g-b)) := by ring
      _ = 2^g*(4*(3^b*2^(H-b))) := by rw [eq];ring
      _ < _ := Nat.mul_lt_mul_of_pos_left ((Nat.mul_le_mul_left _ a).trans_lt limit)
        (Nat.two_pow_pos _)
  have rate : 2*2^H*2^(g-b)≤2^g := by
    rw [←pow_succ',←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have gain : 2*3^b<Q :=
    (Nat.mul_lt_mul_of_pos_right (by omega : 2<P) (by positivity : 0<3^b)).trans_le
      (by rwa [Nat.mul_comm P])
  calc
    _ = (2*2^H*2^(g-b))*(2*3^b) := by ring
    _ < _ := Nat.mul_lt_mul_of_le_of_lt rate gain (by positivity)

theorem Near.ceiling (near : Near u R H y) (tail : Tail P y g b)
    (le : 3^b*P≤3^R*u) (large : 3≤P) : g≤H := by
  by_contra! more
  have err := error_lt near.big le large tail.pairs
  have grow := Nat.mul_le_mul (show 2*2^H≤2^g by
    rw [←pow_succ'];exact Nat.pow_le_pow_right (by decide) more) le
  have lift := Nat.mul_le_mul_left (2*2^H) tail.upper
  rw [Nat.mul_add (3^b),Nat.mul_left_comm (3^b) 2,Nat.mul_add (2*_)] at lift
  have high := Nat.mul_le_mul_left (2*2^g) near.low
  rw [show 2*2^H*(2^g*(y+2))=2*2^g*(2^H*(y+2)) by ring] at lift
  rw [Nat.mul_assoc 2 (2^g)] at high
  omega

private theorem isolate (eq : 2^H=M*2^g)
    (big : 4*4^H<Q) (high : 2^H*y≤Q+2^H)
    (floor : V≤2^g*y+1) (ceiling : Q≤M*(V+2*4^g)) (dvd : V∣Q) :
    Q=M*V := by
  have pos : 0<M := Nat.pos_of_mul_pos_right (eq ▸ Nat.two_pow_pos H)
  have main : M*(M*4^g)=4^H := by
    rw [←Nat.mul_assoc,←sq,show 4=2^2 by decide,pow_right_comm 2 2 g,pow_right_comm 2 2 H,
      ←mul_pow,←eq]
  have margin : M*(2*4^g)<V := by
    by_contra! no
    have bound : V+2*4^g≤4*(M*4^g) := by
      have := Nat.le_mul_of_pos_left (4^g) pos
      rw [Nat.mul_left_comm M] at no
      omega
    have endpt := ceiling.trans (Nat.mul_le_mul_left _ bound)
    rw [Nat.mul_left_comm _ 4,main] at endpt
    omega
  have side := Nat.mul_le_mul_left M floor
  rw [Nat.mul_add,←Nat.mul_assoc,←eq,Nat.mul_one] at side
  have short : M+2^H<V := by
    have a := Nat.mul_le_mul_left M (Nat.pow_le_pow_left (by decide : 2≤4) g)
    have c := Nat.le_mul_of_pos_right M (by positivity : 0<2^g)
    rw [Nat.mul_left_comm M 2] at margin
    omega
  rw [Nat.mul_add] at ceiling
  obtain ⟨z,part⟩ := dvd
  rcases lt_trichotomy z M with sub|same|sup
  · have := Nat.mul_le_mul_right V sub
    rw [Nat.succ_mul,Nat.mul_comm z,←part] at this
    omega
  · rw [part,same,Nat.mul_comm]
  have := Nat.mul_le_mul_right V sup
  rw [Nat.succ_mul,Nat.mul_comm z,←part] at this
  omega

theorem Near.lock (near : Near u R H y) (tail : Tail (3^s*u) y g b)
    (cap : s+b≤R) (large : 3≤3^s*u) : g=H ∧ s+b=R := by
  have le : 3^b*(3^s*u)≤3^R*u := by
    rw [←Nat.mul_assoc,←pow_add,Nat.add_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) cap)
  have rel := near.ceiling tail le large
  obtain ⟨l,len⟩ := Nat.exists_eq_add_of_le rel
  have width : 2^H=2^l*2^g := by rw [←pow_add,len,Nat.add_comm]
  have upper : 3^R*u≤2^l*(3^b*(3^s*u)+2*4^g) := by
    have bound : 3^b*2^(g-b)≤4^g := calc
      _ ≤ 4^b*4^(g-b) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
        (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [←pow_add,Nat.add_sub_of_le tail.pairs]
    apply near.low.trans
    rw [width,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    exact tail.upper.trans (by
      rw [Nat.mul_add,Nat.mul_left_comm (3^b) 2]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 bound) _)
  have dvd : 3^b*(3^s*u)∣3^R*u := by
    rw [←Nat.mul_assoc,←pow_add,Nat.add_comm]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow 3 cap) u
  have eq := isolate width near.big near.high tail.floor upper dvd
  have pos : 0<u := by by_contra! no;rw [show u=0 by omega,Nat.mul_zero] at large;omega
  rw [←Nat.mul_assoc (3^b),←pow_add,←Nat.mul_assoc (2^l)] at eq
  have same := Nat.eq_of_mul_eq_mul_right pos eq
  have lzero : l=0 := by
    by_contra ne
    have even : 2∣3^R := same.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ne) _
    have := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=R))
    omega
  rw [lzero,pow_zero,one_mul,Nat.add_comm] at same
  exact ⟨by omega,Nat.pow_right_injective (by decide : 2≤3) same.symm⟩

end CollatzMarks.Climbs
