import CollatzMarks.Second.Positive

/-! Two shorter trajectories encode the part of the visitor that
rejoins the second rise. The original size limit remains n throughout. -/
namespace CollatzMarks.Second
open Entrance PairArrival IntervalMap ExitBudget Reverse Mirror
variable {n r s p t j b c d a B w u : ℕ}

structure Runs (n r s : ℕ) : Prop where
  turn : Turn n r
  first : 2≤r
  length : 2≤s
  next : 2^s∣halfway n r+1

def peak (n r s : ℕ) := endValue (halfway n r) s

def Side (p n r s d : ℕ) := AtCost p (4*peak n r s) (r+s+d)

def Shape (r s b c a B w : ℕ) :=
  Seed s (s+b) a ∧ 0<B ∧ B+a=2^(b+1) ∧
  0<w ∧ w%2=1 ∧ shortcutProfile (r+c) w=(r,B)

def Pays (d b c : ℕ) := 2^d*2^(b+c+1)<3^d
def target (n b c w : ℕ) := 2^(b+c+1)*(n+1)+w

theorem parameters (h : Runs n r s) :
    ∃ u z, n+1=2^r*u ∧ 2^(s+1)*z=3^r*u+1 ∧ peak n r s+1=3^s*z := by
  obtain ⟨u,base,_,_⟩ := h.turn
  obtain ⟨z,step⟩ := h.next
  have x := (sizes h.turn h.first).2.2.1
  have y := end_eq base
  refine ⟨u,z,base,?_,end_eq step⟩
  rw [pow_succ',Nat.mul_assoc,←step]
  omega

theorem extract (h : Runs n r s) (small : p<n) (path : Side p n r s d) :
    ∃ b c a B w, Shape r s b c a B w ∧ Pays d b c ∧ AtCost p (target n b c w) d := by
  obtain ⟨j,visit,budget⟩ := path
  have enough := (Mirror.cost (sizes h.turn h.first).1 small (row h.next) visit).1
  have two := h.length
  obtain ⟨i,t,eq,odd,cnt⟩ := odd_suffix (by omega : 0<s) enough.le
  rw [eq,Nat.add_comm,Function.iterate_add_apply] at visit
  rw [eq,oddMoves_add,cnt] at budget
  obtain ⟨u,z,base,scale,top⟩ := parameters h
  obtain ⟨b,a,B,_,split,pos,total,seed⟩ := terminal two odd top scale visit cnt
  have prior := h.first
  obtain ⟨k,_,c,w,_,_,low,parity,prof,seen,price,bill⟩ :=
    inside base small pos odd split (t:=i) (d:=d) rfl (by omega) (by omega)
  exact ⟨b,c,a,B,w,⟨seed,pos,total,low,parity,prof⟩,bill,k,seen,price⟩

theorem append {x y z i : ℕ} (first : AtCost x y i) (later : AtCost y z j) :
    AtCost x z (i+j) := by
  obtain ⟨m,go,cost⟩ := first
  obtain ⟨l,endpt,fee⟩ := later
  refine ⟨m+l,?_,?_⟩
  · rw [Nat.add_comm,Function.iterate_add_apply,go,endpt]
  rw [oddMoves_add,go];omega

theorem suffix (h : Runs n r s) (ok : Shape r s b c a B w) :
    (collatzStep^[2*r+c+(2*s+b)]) (target n b c w)=4*peak n r s ∧
      oddMoves (target n b c w) (2*r+c+(2*s+b))=r+s := by
  obtain ⟨u,z,base,scale,top⟩ := parameters h
  obtain ⟨⟨big,_,go,count⟩,_,total,_,_,prof⟩ := ok
  let x := 2^(b+1)*(3^r*u)+B
  have first := path prof (2^(b+1)*u)
  have start : 2^(r+c)*(2^(b+1)*u)+w=target n b c w := by
    unfold target;rw [base];ring
  rw [start,show r+c+r=2*r+c by omega,show 3^r*(2^(b+1)*u)+B=x by unfold x;ring] at first
  have second : (collatzStep^[2*s+b]) x=4*peak n r s ∧ oddMoves x (2*s+b)=s := by
    apply (opposite top).mpr
    refine ⟨a,big,?_,?_,?_⟩
    · rwa [show 2*s+b=s+(s+b) by omega]
    · rwa [show 2*s+b=s+(s+b) by omega]
    unfold x
    rw [Nat.add_assoc,total,←Nat.mul_succ,Nat.succ_eq_add_one,←scale,show 2*s+b-s=s+b by omega]
    ring
  rw [oddMoves_add,first.1,first.2,second.2,Nat.add_comm (2*r+c),Function.iterate_add_apply,
    first.1,second.1]
  exact ⟨rfl,rfl⟩

theorem lift (h : Runs n r s) (ok : Shape r s b c a B w)
    (prefixHit : AtCost p (target n b c w) d) : Side p n r s d := by
  have hit := suffix h ok
  unfold Side
  rw [Nat.add_comm (r+s)]
  exact append prefixHit ⟨_,hit.1,hit.2.le⟩

theorem factor (h : Runs n r s) (small : p<n) :
    Side p n r s d ↔
      ∃ b c a B w, Shape r s b c a B w ∧ Pays d b c ∧ AtCost p (target n b c w) d :=
  ⟨extract h small,fun ⟨_,_,_,_,_,ok,_,go⟩ => lift h ok go⟩

end CollatzMarks.Second
