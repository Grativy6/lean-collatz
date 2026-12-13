import CollatzMarks.PairArrival.Guard

/-! The two rising segments join at a common ordinary value. A residue
of zero or one modulo 3^d prevents a smaller sender arriving there with d extra odd moves,
regardless of the number of intervening halvings. -/
namespace CollatzMarks.PairArrival
open IntervalMap ExitBudget Reverse AfterTurn PairMap
open private twice from CollatzMarks.ExitBudget.Turn

variable {k r d i j p n H x : ℕ}

def halfway (k r : ℕ) := endValue k r / 2
def joint (k r : ℕ) := 3*halfway k r+1

theorem sizes (turn : Turn k r) (long : 2≤r) :
    k≤halfway k r ∧ halfway k r%2=1 ∧
    endValue k r=2*halfway k r ∧ endValue (2*k+1) (r+1)=2*joint k r := by
  obtain ⟨u,start,_,side⟩ := turn
  have right : 2^(r+1)∣2*k+1+1 := ⟨u,by rw [pow_succ',Nat.mul_assoc,←start];omega⟩
  have := twice long start
  have relation := adjacent right
  unfold joint halfway
  omega

theorem guarded (turn : Turn k r) (long : 2≤r) (digits : k%3^d≤1) :
    Guard k (r+1+d) (joint k r) := by
  obtain ⟨size,odd,left,right⟩ := sizes turn long
  obtain ⟨u,start,_,_⟩ := turn
  have l : Guard k (r+d) (2*halfway k r) := by
    rw [←left]
    intro p j hit cap
    exact at_top (by omega) digits (A:=1) le_rfl (by omega) ⟨u,start⟩ hit cap
  have rightRise : 2^(r+1)∣2*k+1+1 := ⟨u,by rw [pow_succ',Nat.mul_assoc,←start];omega⟩
  have h : Guard k (r+d+1) (2*joint k r) := by
    rw [←right]
    intro p j hit cap
    exact at_top (by omega) digits (A:=2) (by decide) (by omega) rightRise hit (by omega)
  rw [show r+1+d=r+d+1 by omega]
  exact fun p => ((l p).halve size (.inl odd)).join (h p) size

theorem left_path (turn : Turn k r) :
    (collatzStep^[2*r+2]) k=joint k r ∧ oddMoves k (2*r+2)=r+1 := by
  obtain ⟨u,start,odd,side⟩ := turn
  obtain ⟨one,fee⟩ := after start odd
  rw [Function.iterate_succ_apply',oddMoves,fee,one,collatzStep,oddUpdate,
    if_neg (by rw [Nat.even_iff];omega),if_neg (by omega)]
  exact ⟨rfl,rfl⟩

theorem pair_path (turn : Turn k r) (long : 2≤r) (nside : n=2*k ∨ n=2*k+1) :
    (collatzStep^[2*r+3]) n=joint k r ∧ oddMoves n (2*r+3)=r+1 := by
  have right := (sizes turn long).2.2.2
  rcases nside with rfl|rfl
  · obtain ⟨go,cost⟩ := left_path turn
    rw [Function.iterate_succ_apply,show collatzStep (2*k)=k by simp [collatzStep],go]
    rw [show 2*r+3=1+(2*r+2) by omega,oddMoves_add]
    rw [show (collatzStep^[1]) (2*k)=k by simp [collatzStep],cost]
    simp [oddMoves,oddUpdate]
  obtain ⟨u,start,_,_⟩ := turn
  have run : 2^(r+1)∣2*k+1+1 := ⟨u,by rw [pow_succ',Nat.mul_assoc,←start];omega⟩
  unfold endValue at right
  rw [show 2*r+3=2*(r+1)+1 by omega,Function.iterate_succ_apply',oddMoves,
    rise_count run,right]
  simp [collatzStep,oddUpdate]

/-- At every earlier contact compare the two actual odd counts there. -/
def Protected (k n H d : ℕ) := ∀ i≤H, ∀ p, ∀ j,
    (collatzStep^[i]) n=(collatzStep^[j]) p → oddMoves p j≤oddMoves n i+d → k≤p

theorem Stops.earlier (ok : Stops k (oddMoves n H+d) ((collatzStep^[H]) n) p)
    (le : i≤H) (hit : (collatzStep^[i]) n=(collatzStep^[j]) p)
    (cost : oddMoves p j≤oddMoves n i+d) : k≤p := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  apply ok (j+t)
  · rw [Nat.add_comm j t,Nat.add_comm i t,Function.iterate_add_apply,
      Function.iterate_add_apply,hit]
  rw [oddMoves_add,oddMoves_add,hit]
  omega

theorem Guard.earlier (ok : Guard k (oddMoves n H+d) ((collatzStep^[H]) n)) :
    Protected k n H d :=
  fun _ time p _ hit cost => (ok p).earlier time hit cost

theorem both_sides (turn : Turn k r) (long : 2≤r) (digits : k%3^d≤1)
    (side : n=2*k ∨ n=2*k+1) : Protected k n (2*r+3) d := by
  obtain ⟨hit,fee⟩ := pair_path turn long side
  apply Guard.earlier
  rw [hit,fee]
  exact guarded turn long digits

theorem any_depth {z : ℕ} (pos : 0<z) (long : 2≤r) (d floor : ℕ) :
    ∃ k>floor, Meet k z ∧ (∀ h, Box (2*k) (2*k+1) h ↔ 2*r+3≤h) ∧
      Protected k (2*k) (2*r+3) d ∧ Protected k (2*k+1) (2*r+3) d := by
  obtain ⟨k,high,res,turn,link⟩ := every_component pos r d 0 floor
  have digits : k%3^d≤1 := by rw [Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp res)];omega
  exact ⟨k,high,link,turn.clocks long,both_sides turn long digits (.inl rfl),
    both_sides turn long digits (.inr rfl)⟩

end CollatzMarks.PairArrival
