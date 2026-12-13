import CollatzMarks.Mixed.EntryPrice

/-! When the identity of the sender is immaterial, a second
smaller sender can replace an expensive entrance to the turn. -/
namespace CollatzMarks.Entrance
open Reverse Mirror ExitBudget PairArrival IntervalMap Incoming
open private raised from CollatzMarks.ExitBudget.Carry
open private profile_shift from CollatzMarks.Window
variable {k p n r d : ℕ}

theorem path {s x a y : ℕ} (eq : shortcutProfile s x=(a,y)) (q : ℕ) :
    (collatzStep^[s+a]) (2^s*q+x) = 3^a*q+y ∧
      oddMoves (2^s*q+x) (s+a) = a := by
  have bill := (profile_bill s (2^s*q+x)).1
  unfold Thin.odds at bill
  rw [profile_shift,eq] at bill
  exact ⟨by simpa only [eq] using ordinary_profile s q x,bill⟩

theorem replacement (tag : k%729=45) (budget : 6≤d) :
    ∃ z>0, z<k ∧ Seen z (2*k+1) d 1 := by
  let q := k/729
  have eq : k=729*q+45 := by unfold q;omega
  have h := path (s:=8) (x:=31) (a:=6) (y:=91) (by decide +kernel) (2*q)
  rw [show 2^8*(2*q)+31=512*q+31 by ring,show 3^6*(2*q)+91=2*k+1 by omega] at h
  exact ⟨512*q+31,by omega,by omega,0,by decide,14,h.1,h.2.le.trans (by omega)⟩

theorem third (size : 7≤n) (run : 4∣n+1) (small : p<n) (cap : d≤10)
    (visit : Seen p n d 3) : Seen p n d 1 ∨ (n%729=45 ∧ n≤2*p+1) := by
  by_cases old : Seen p n d 1
  · exact .inl old
  right
  have prev : 2^1∣n+1 := (by decide : 2^1∣4).trans run
  have ge := raised prev
  obtain ⟨odd,rel,_,_⟩ := branch (h:=1) run
  have stop := mt (last_even (d:=d) (r:=0) small prev).mp old
  rw [at_last,show (2*(0+1):ℕ)=2*1 by decide,rise_count prev] at stop
  rw [at_last,show (3:ℕ)=2*1+1 by decide,oddMoves,rise_count prev,oddUpdate,
    if_neg (by omega),Function.iterate_succ_apply',collatzStep,if_neg (by rw [Nat.even_iff];omega),
    show 1+1+d=1+d+1 by omega] at visit
  by_contra wrong
  have side : Stops n (1+d+1) (2*(3*(collatzStep^[2*1]) n+1)) p := by
    intro j hit fee
    exact (wrong (new_entry size run small (j:=j)
      (by rw [hit,rel,←Nat.mul_assoc]) (by omega))).elim
  exact (blocks small).mp (((blocks small).mpr stop).join side ge) visit

/-- The original visits some point on a smaller positive path
through one halving after the joint. -/
def Has (k r d : ℕ) := ∃ p>0, p<k ∧ Seen p k d (2*r+3)
def Quick (k d : ℕ) := ∃ p>0, p<k ∧ (Seen p k d 1 ∨ Seen p (2*k+1) d 1)

theorem early (turn : Turn k r) (long : 2≤r) (yes : Quick k d) : Has k r d := by
  obtain ⟨p,pos,lt,h|h⟩ := yes
  · exact ⟨p,pos,lt,h.extend (by omega)⟩
  have ok := (common (d:=d) (p:=p) turn long).mpr (h.extend (by omega))
  exact ⟨p,pos,lt,ok.extend (by omega)⟩

theorem substitute (turn : Turn k r) (long : 2≤r) (size : 7≤k) (cap : d≤10) :
    Has k r d ↔ Quick k d := by
  refine ⟨?_,early turn long⟩
  rintro ⟨p,pos,lt,hit⟩
  by_cases low : d≤8
  · exact ⟨p,pos,lt,(short_view lt turn long low).mp hit⟩
  have flat := (two_prefixes lt turn long (by decide : 0<2) long (depth_three (by omega : d≤11))).mp hit
  have run : 4∣k+1 := (pow_dvd_pow 2 long).trans ⟨_,turn.choose_spec.1⟩
  rcases flat with a|b
  · rcases third size run lt cap a with old|⟨new,_⟩
    · exact ⟨p,pos,lt,.inl old⟩
    obtain ⟨q,live,back,yes⟩ := replacement new (by omega : 6≤d)
    exact ⟨q,live,back,.inr yes⟩
  rcases third (by omega : 7≤2*k+1) (by omega) (by omega : p<2*k+1) cap b with old|⟨_,bad⟩
  · exact ⟨p,pos,lt,.inr old⟩
  omega

theorem before_iff (odd : n%2=1) :
    Before k n d ↔ ∃ p>0, p<k ∧ Seen p n d 1 := by
  have eq (i : ℕ) (hi : i≤1) : oddMoves n i=i := by
    interval_cases i <;> simp [oddMoves,oddUpdate,odd]
  unfold Before Seen AtCost
  constructor
  · rintro ⟨p,pos,lt,i,b,j,h,c⟩
    exact ⟨p,pos,lt,i,b,j,h.symm,by rw [eq i b,Nat.add_comm];exact c⟩
  rintro ⟨p,pos,lt,i,b,j,h,c⟩
  exact ⟨p,pos,lt,i,b,j,h.symm,by rw [eq i b,Nat.add_comm] at c;exact c⟩

theorem quick_iff (odd : k%2=1) :
    Quick k d ↔ Contact k d ∨ Before k (2*k+1) d := by
  rw [Incoming.Contact,before_iff odd,before_iff (by omega : (2*k+1)%2=1)]
  unfold Quick
  constructor
  · rintro ⟨p,pos,lt,h|h⟩
    · exact .inl ⟨p,pos,lt,h⟩
    · exact .inr ⟨p,pos,lt,h⟩
  rintro (⟨p,pos,lt,h⟩|⟨p,pos,lt,h⟩)
  · exact ⟨p,pos,lt,.inl h⟩
  exact ⟨p,pos,lt,.inr h⟩

end CollatzMarks.Entrance
