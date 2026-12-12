import CollatzMarks.Mirror.Required
import CollatzMarks.LongReturn.First
import CollatzMarks.LongReturn.Attach

/-! The test on the mirror clock is sufficient. Choose the unobserved
part of the original to place a run of single cuts before the mirror
suffix. Even the eventual orbit component can be prescribed. -/
namespace CollatzMarks.Mirror
open Reverse LongReturn

/-- Inside one arithmetic progression, any compatible number of low
binary digits can be kept while the orbit component is prescribed. -/
private theorem binary {r ref w z : ℕ} (refRun : 2^r∣ref+1)
    (wRun : 2^r∣w+1) (pos : 0<z) (e b B : ℕ) :
    ∃ j≥B, w+2^r*3^e*j ≡ ref [MOD 2^b] ∧ Meet (w+2^r*3^e*j) z := by
  have cop := ((by decide : Nat.Coprime 2 3).pow_left (r+b)).pow_right e
  let v := Nat.chineseRemainder cop ref w
  obtain ⟨q,large,_,hit⟩ := Progression.meets_every_address pos (r+b) e v.val (B+w)
  let n := v.val + 2^(r+b)*3^e*q
  have bin : n ≡ ref [MOD 2^(r+b)] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) q)).trans v.property.1
  have tri : n ≡ w [MOD 3^e] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) q)).trans v.property.2
  have both : n ≡ w [MOD 2^r] :=
    (bin.of_dvd (pow_dvd_pow 2 (by omega : r≤r+b))).trans
      (Nat.ModEq.add_right_cancel' 1 (refRun.modEq_zero_nat.trans wRun.modEq_zero_nat.symm))
  have cp := ((by decide : Nat.Coprime 2 3).pow_left r).pow_right e
  obtain ⟨j,hj⟩ := cp.mul_dvd_of_dvd_of_dvd both.symm.dvd' tri.symm.dvd'
  have scale : 2^r*3^e ≤ 2^(r+b)*3^e :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have high : 2^r*3^e*B+w ≤ n := by
    have := Nat.mul_le_mul scale large
    have extra := Nat.le_mul_of_pos_left w (by positivity : 0<2^r*3^e)
    rw [Nat.mul_add] at this
    unfold n;omega
  have eq : w+2^r*3^e*j=n := by omega
  refine ⟨j,Nat.le_of_mul_le_mul_left (by omega : 2^r*3^e*B≤2^r*3^e*j) (by positivity),?_⟩
  rw [eq]
  exact ⟨bin.of_dvd (pow_dvd_pow 2 (by omega : b≤r+b)),hit⟩

private theorem align {a z : ℕ} (big : 3≤a) (pos : 0<z) (h r e b B ref bits : ℕ) (refRun : 2^r∣ref+1) :
    ∃ w u x d, B<u ∧ w+1=2^r*3^e*u ∧ Meet w z ∧ w ≡ ref [MOD 2^bits] ∧
      x+a=2^b*(4*u) ∧ x+1=3^h*d ∧ (2^h*d)%9=5 := by
  let v := 2^(b+2)*a-a
  have eq : v+a=2^(b+2)*a :=
    Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨k,turn⟩ := prescribe v h (b+2)
  let w₀ := 2^r*3^e*(a+k)-1
  have start : w₀+1=2^r*3^e*(a+k) := Nat.sub_add_cancel (show 0<2^r*3^e*(a+k) by positivity)
  have run : 2^r∣w₀+1 := by rw [start,Nat.mul_assoc];exact dvd_mul_right ..
  obtain ⟨j,large,same,hit⟩ := binary refRun run pos (e+(h+2)) bits B
  obtain ⟨d,choice,phase⟩ := turn j
  let u := a+(k+3^(h+2)*j)
  refine ⟨_,u,_,d,?_,?_,hit,same,?_,choice,phase⟩
  · have := Nat.le_mul_of_pos_left j (by positivity : 0<3^(h+2))
    unfold u;omega
  · rw [Nat.add_right_comm,start,pow_add 3 e];unfold u;ring
  · rw [Nat.add_right_comm,eq,pow_add 2 b]
    unfold u;ring

private theorem head {marked : Bool} {s x d : ℕ} (hs : 0<s)
    (choice : x+1=3^(if marked then s-1 else s)*d)
    (phase : (2^(if marked then s-1 else s)*d)%9=5) :
    ∃ p i, (marked=true → p%12=5) ∧ p%3≠0 ∧ i≤2*s+1 ∧
      (collatzStep^[i]) p=x ∧ oddMoves p i=s ∧
      3^s*(p+1)≤fee marked*2^s*(x+1) := by
  cases marked with
  | false =>
    change x+1=3^s*d at choice
    change (2^s*d)%9=5 at phase
    let p := 2^s*d-1
    have start : p+1=2^s*d := by unfold p;omega
    obtain ⟨hit,ct⟩ := ones start choice
    refine ⟨p,2*s,by simp,by omega,by omega,hit,ct,?_⟩
    rw [show fee false=1 by rfl,start,choice,one_mul,Nat.mul_left_comm]
  | true =>
    obtain _|s := s
    · omega
    change x+1=3^s*d at choice
    change (2^s*d)%9=5 at phase
    obtain ⟨p,mark,hit,cnt,left,_⟩ := attach choice phase
    refine ⟨p,_,fun _ => mark,by omega,by omega,hit,by omega,?_⟩
    rw [show fee true=2 by rfl,pow_succ 2 s]
    exact left.le.trans_eq (by ring)

private theorem less {p x a w u r e s b : ℕ} {marked : Bool} (big : 3≤a) (pos : 0<u)
    (start : w+1=2^r*3^e*u) (tailEq : x+a=2^b*(4*u))
    (cost : 3^s*(p+1)≤fee marked*2^s*(x+1))
    (rate : fee marked * 2^s * (2^b*4)<3^s*(2^r*3^e)) : p<w := by
  have cmp : 3^s*(p+1) < 3^s*(w+1) := by
    calc
      _ ≤ _ := cost
      _ ≤ fee marked*2^s*(x+a) := Nat.mul_le_mul_left _ (by omega)
      _ = fee marked*2^s*(2^b*4)*u := by rw [tailEq];ring
      _ < 3^s*(2^r*3^e)*u := Nat.mul_lt_mul_of_pos_right rate pos
      _ = _ := by rw [start,Nat.mul_assoc]
  exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left cmp)

/-- Arithmetic test for a supplied original. A match always produces
a smaller partner prime to three. Large size is used only for freshness. -/
theorem fixed {marked : Bool} {r e s a t w u x d : ℕ} (hr : 0<r) (hs : 0<s)
    (ok : Qualifies marked (r+e) (s+e) a t)
    (start : w+1=2^r*3^e*u) (tailEq : x+a=2^(t-(r+e))*(4*u))
    (choice : x+1=3^(if marked then s-1 else s)*d)
    (phase : (2^(if marked then s-1 else s)*d)%9=5) :
    ∃ p j, p<w ∧ (marked=true → p%12=5) ∧ p%3≠0 ∧
      (collatzStep^[2*r-1]) w=(collatzStep^[j]) p ∧ oddMoves p j=r+e+s ∧
      (4^(2*r+2*s+t+2)<u → fresh w p (2*r-1) j) := by
  obtain ⟨big,_,go,ct,rate⟩ := ok
  have pos : 0<u := by by_contra! hu;rw [show u=0 by omega,mul_zero] at start;omega
  have long : 2^r∣w+1 := ⟨3^e*u,by rw [start,Nat.mul_assoc]⟩
  let y := (collatzStep^[2*r]) w
  have rise : y+1=3^(r+e)*u := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r)
    rw [show 2^r*(y+1)=3^r*(w+1) from row long,start,pow_add];ring
  obtain ⟨p,i,mark,prime,limit,lead,paid,cost⟩ := head (marked:=marked) hs choice phase
  have small := less big pos start tailEq cost (by
    apply Nat.lt_of_mul_lt_mul_right (a:=2^e)
    rw [pow_add 2 s,pow_add 3 s,pow_add 2 r] at rate
    convert rate using 1 <;> ring)
  obtain ⟨hit,price⟩ := (opposite rise).mpr ⟨a,big,go,ct,tailEq⟩
  have right : (collatzStep^[i+t]) p=4*y := by
    rw [Nat.add_comm,Function.iterate_add_apply,lead,hit]
  have last : (collatzStep^[i+t+1]) p=2*y := by
    rw [Function.iterate_succ_apply',right,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
    omega
  have bill : oddMoves p (i+t+1)=r+e+s := by
    rw [oddMoves,right,oddUpdate,if_pos (by omega),oddMoves_add,paid,lead,price]
    omega
  obtain _|k := r
  · omega
  obtain ⟨odd,_,left,_⟩ := branch long
  rw [show 2*(k+1)-1=2*k+1 by omega]
  refine ⟨p,i+t+1,small,mark,prime,left.trans last.symm,bill,?_⟩
  intro large
  have room : 4^(2*(k+1)+2*s+t+2) ≤ 2*y := by
    have := Nat.le_mul_of_pos_left u (by positivity : 0<3^(k+1+e))
    omega
  apply LongReturn.first left last _ (B:=2*(k+1)+2*s+t+2) (by omega) (by omega) room
  rw [right];omega

/-- Choose free digits beyond the requested binary and ternary precision.
This construction works at every depth, including outside the region
where we have a necessary lower bound. -/
theorem realize_bits {marked : Bool} {r e s a t : ℕ} (hr : 0<r) (hs : 0<s)
    (ok : Qualifies marked (r+e) (s+e) a t) (B z : ℕ) (hz : 0<z)
    (ref bits : ℕ) (refRun : 2^r∣ref+1) :
    ∃ w p j, B<w ∧ Meet w z ∧ w ≡ ref [MOD 2^bits] ∧ p<w ∧ (marked=true → p%12=5) ∧ p%3≠0 ∧
      2^r*3^e∣w+1 ∧ fresh w p (2*r-1) j ∧ oddMoves p j=r+e+s := by
  let horizon := 2*r+2*s+t+2
  obtain ⟨w,u,x,d,size,start,same,keep,tailEq,choice,phase⟩ :=
    align ok.1 hz (if marked then s-1 else s) r e (t-(r+e)) (B+1+4^horizon) ref bits refRun
  have cap : 0<4^horizon := by positivity
  have large : B<w := by have := Nat.le_mul_of_pos_left u (by positivity : 0<2^r*3^e);omega
  obtain ⟨p,j,small,mark,prime,_,paid,first⟩ := fixed hr hs ok start tailEq choice phase
  exact ⟨w,p,j,large,same,keep,small,mark,prime,⟨u,start⟩,first (by unfold horizon at size;omega),paid⟩

/-- The same budget can always be attained exactly, with a partner
prime to three, on arbitrarily large originals in every positive component.
This does not keep the original fixed. -/
theorem realize_price {marked : Bool} {r s a t : ℕ} (hr : 0<r) (hs : 0<s)
    (ok : Qualifies marked r s a t) (B z : ℕ) (hz : 0<z) :
    ∃ w p j, B<w ∧ Meet w z ∧ p<w ∧ (marked=true → p%12=5) ∧ p%3≠0 ∧
      2^r∣w+1 ∧ fresh w p (2*r-1) j ∧ oddMoves p j=r+s := by
  obtain ⟨w,p,j,large,same,_,small,mark,unit,long,go,paid⟩ :=
    realize_bits (e:=0) hr hs ok B z hz (2^r-1) 0
      (by rw [Nat.sub_add_cancel (Nat.two_pow_pos r)])
  rw [pow_zero,mul_one] at long
  exact ⟨w,p,j,large,same,small,mark,unit,long,go,paid⟩

/-- A decision about existence somewhere on the rising family can be
made on the subtract-one side without searching any positive originals. -/
theorem price_iff (marked : Bool) (r s : ℕ) :
    Possible marked r s ↔ 0<r ∧ 0<s ∧ ∃ a t, Qualifies marked r s a t := by
  refine ⟨fun ok => ⟨ok.1,required ok⟩,?_⟩
  rintro ⟨hr,hs,a,t,ok⟩
  obtain ⟨w,p,j,_,_,small,mark,_,long,first,cnt⟩ :=
    realize_price hr hs ok 0 1 (by decide)
  exact ⟨hr,w,p,j,small,mark,long,first,cnt.le⟩

end CollatzMarks.Mirror
