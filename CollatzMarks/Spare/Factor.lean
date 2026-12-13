import CollatzMarks.Spare.Offset

/-! A finite route to a spare edge for either sign. Only the
prefix of the incoming path remains unspecified. -/
namespace CollatzMarks.Spare
open Mirror Reverse ExitBudget Entrance Halving
variable {n r s i p d u b c a w : ℕ}

structure Lane (n r s i : ℕ) : Prop where
  stage : Stage n r s
  high : 4≤r
  live : 0 < i
  le : i < s

theorem Lane.param (h : Lane n r s i) :
    ∃ u z, n+1=2^r*u ∧ 2^i*(4*z)=3^r*u+1 ∧ base n r+1=2^i*z ∧
      endValue (base n r) i+1=3^i*z := by
  obtain ⟨u,v,src,_,_,_,_,bc,_⟩ := h.stage.param
  have le := h.le
  have run : 2^i∣base n r+1 :=
    (pow_dvd_pow 2 (by omega : i ≤ s-1)).trans (show 2^(s-1)∣base n r+1 from ⟨v,bc⟩)
  obtain ⟨z,go⟩ := run
  exact ⟨u,z,src,by rw [Nat.mul_left_comm,←go];exact h.stage.base_eq src,go,end_eq go⟩

def Side (p n r i d : ℕ) := AtCost p (4*endValue (base n r) i) (r+i+d)

theorem Lane.extract (h : Lane n r s i) (small : p<n) (path : Side p n r i d) :
    ∃ b c a w, Shape r i b c a w ∧ Pays d b c ∧ AtCost p (gate n b c a w) d := by
  obtain ⟨u,z,src,scale,first,top⟩ := h.param
  obtain ⟨j,visit,budget⟩ := path
  have lo := h.high
  have high := le_of_not_gt (mt h.stage.base_lt.mp (by omega))
  have enough := (Mirror.cost high small (row (show 2^i∣base n r+1 from ⟨_,first⟩)) visit).1
  obtain ⟨l,t,eq,odd,cnt⟩ := odd_suffix h.live enough.le
  rw [eq,Nat.add_comm,Function.iterate_add_apply] at visit
  rw [eq,oddMoves_add,cnt] at budget
  obtain ⟨b,a,_,seed,sum,sign⟩ := cut h.live odd top scale visit cnt
  obtain ⟨c,w,ok,price,reach⟩ := offset src h.high small odd seed sum sign
    (t:=l) (d:=d) rfl (by omega)
  exact ⟨b,c,a,w,ok,price,reach⟩

theorem Shape.midpoint (ok : Shape r i b c a w) (src : n+1=2^r*u) (high : 4≤r) :
    (collatzStep^[2*r+c]) (gate n b c a w)+a=2^b*(3^r*u+1) ∧
    oddMoves (gate n b c a w) (2*r+c)=r := by
  obtain ⟨seed,_,(⟨low,prof⟩|⟨neg,_,go⟩)⟩ := ok
  · have first := Entrance.path prof (2^b*u)
    have start : 2^(r+c)*(2^b*u)+w=gate n b c a w := by rw [gate,if_pos low,src];ring
    rw [start,show r+c+r=2*r+c by omega] at first
    rw [first.1,first.2,Nat.add_assoc,Nat.sub_add_cancel low.le]
    exact ⟨by ring,rfl⟩
  have bound := seed_bound seed
  have short := go.small high (by omega) (by omega : a-2^b≤3*2^b)
  have sum : gate n b c a w+w=2^(b+c)*(n+1) := by
    rw [gate,if_neg (by omega)]
    exact Nat.sub_add_cancel (short.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  obtain ⟨eq,cost⟩ := project src high go sum
  rw [Nat.mul_succ]
  exact ⟨by omega,cost⟩

theorem Lane.suffix (h : Lane n r s i) (ok : Shape r i b c a w) :
    let t := 2*r+c+(2*i+b)
    let v := gate n b c a w
    (collatzStep^[t]) v=4*endValue (base n r) i ∧ oddMoves v t=r+i := by
  obtain ⟨u,z,src,scale,_,top⟩ := h.param
  obtain ⟨first,cost⟩ := ok.midpoint src h.high
  obtain ⟨lo,_,go,fee⟩ := ok.1
  let x := (collatzStep^[2*r+c]) (gate n b c a w)
  have last : (collatzStep^[2*i+b]) x=4*endValue (base n r) i ∧ oddMoves x (2*i+b)=i := by
    apply (opposite top).mpr
    rw [show 2*i+b=i+(i+b) by omega]
    exact ⟨a,lo,go,fee,by rw [Nat.add_sub_cancel_left,pow_add,Nat.mul_comm (2^i),
      Nat.mul_assoc,scale];exact first⟩
  dsimp only
  rw [oddMoves_add,cost,Nat.add_comm (2*r+c),Function.iterate_add_apply]
  exact ⟨last.1,congrArg (r+·) last.2⟩

theorem Lane.factor (h : Lane n r s i) (small : p<n) :
    Side p n r i d ↔
    ∃ b c a w, Shape r i b c a w ∧ Pays d b c ∧ AtCost p (gate n b c a w) d := by
  refine ⟨h.extract small,?_⟩
  rintro ⟨b,c,a,w,ok,_,reach⟩
  have path := h.suffix ok
  rw [Side,Nat.add_comm (r+i)]
  exact Second.append reach ⟨_,path.1,path.2.le⟩

end CollatzMarks.Spare
