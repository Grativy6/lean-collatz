import CollatzMarks.PairArrival.Grid
import CollatzMarks.PairArrival.Joining

/-! For every choice of both widths and every reverse-search budget,
at least one label remains. A corresponding positive start may be
chosen in any positive orbit component. -/
namespace CollatzMarks.PairArrival
open IntervalMap Incoming AfterTurn ExitBudget Reverse
open private profile_end growth from CollatzMarks.Window

variable {b k d h r n : ℕ}

private theorem all_odd (rise : 2^b∣n+1) :
    (shortcutProfile b n).1=b ∧ double b n=false ∧ ∀ A r g, scan A r b g n=false := by
  induction b generalizing n with
  | zero => simp [shortcutProfile,double,scan]
  | succ b ih =>
    obtain ⟨u,eq⟩ := rise
    rw [pow_succ',Nat.mul_assoc] at eq
    have odd : n%2≠0 := by omega
    have run : 2^b∣shortcut n+1 := ⟨3*u,by rw [shortcut,if_neg odd,Nat.mul_left_comm];omega⟩
    obtain ⟨full,no,rest⟩ := ih run
    have clean : double (b+1) n=false := by rwa [double,if_neg odd]
    refine ⟨by rw [shortcutProfile,oddUpdate,if_neg odd];simp [full],clean,?_⟩
    intro A r g
    rw [scan,clean,rest]
    simp

private theorem ones (b : ℕ) : 2^b-1∈bits b := by
  induction b with
  | zero => simp [bits]
  | succ b ih =>
    have lo := Nat.two_pow_pos b
    have eq : 2^(b+1)-1+1=2^(b+1) := Nat.sub_add_cancel (Nat.two_pow_pos _)
    rw [bits,List.mem_filter,Bool.and_eq_true]
    refine ⟨List.mem_flatMap.mpr ⟨_,ih,?_⟩,?_,?_⟩
    · rw [pow_succ]
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · rw [high,decide_eq_true_eq]
      exact .inl (by rw [(all_odd (show 2^(b+1)∣2^(b+1)-1+1 by rw [eq])).1]
                     exact Nat.pow_le_pow_left (by decide) _)
    rw [turnOK,decide_eq_true_eq]
    by_cases short : b+1<4
    · exact .inl short
    right;right;left
    rw [eq,show 2^(b+1)=2^(b+1-2)*4 by
      rw [show (4:ℕ)=2^2 from rfl,←pow_add,show b+1-2+2=b+1 by omega],
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

theorem last_row (b : ℕ) : 2^b-1∈rows b := by
  let x := 2^b-1
  have eq : x+1=2^b := Nat.sub_add_cancel (Nat.two_pow_pos _)
  have rise : 2^b∣x+1 := ⟨1,by rw [eq,Nat.mul_one]⟩
  obtain ⟨count,_,stop⟩ := all_odd rise
  have out : (shortcutProfile b x).2+1=3^b := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b)
    rw [profile_end,growth rise,eq,Nat.mul_comm]
  change x ∈ rows b
  rw [rows,List.mem_filter,kept,List.mem_filter,stop]
  refine ⟨⟨ones b,rfl⟩,?_⟩
  simp only [rescue,count,out,eq]
  have ge := Nat.pow_le_pow_left (by decide : 2≤3) b
  cases b <;> simp [search,not_lt_of_ge ge]

private theorem no_offer (ok : Protected k n r d) (pos : 1≤r) (odd : n%2=1) :
    ¬ Before k n d := by
  rintro ⟨p,_,low,i,time,j,hit,fee⟩
  have paid : oddMoves n i=i := by interval_cases i <;> simp [oddMoves,oddUpdate,odd]
  exact low.not_ge (ok i (time.trans pos) p j hit (by omega))

/-- The all-zero trits and a single trailing one survive. The exact comparison is used at an
arbitrarily large lift with a two-turn rise. -/
private theorem full {a : ℕ} (low : a≤1) (d h : ℕ) (fuel : 3^d<2^h) : a%3^d∈addresses d h := by
  obtain ⟨k,large,res,turn,_⟩ := every_component (by decide : 0<1) 2 d a (2^(d+4)*3^d)
  have div : k%3^d≤1 := (show k%3^d=a%3^d from res).le.trans ((Nat.mod_le _ _).trans low)
  have left : Protected k k (2*2+2) d := by
    apply Guard.earlier
    rw [(left_path turn).1,(left_path turn).2]
    exact guarded turn le_rfl div
  have twin := both_sides turn le_rfl div (.inr rfl)
  have odd : k%2=1 := by obtain ⟨u,eq,_⟩ := turn;norm_num at eq;omega
  rw [←show k%3^d=a%3^d from res,exact_pair odd large.le fuel]
  exact ⟨no_offer left (by decide) odd,no_offer twin (by decide) (by omega)⟩

private theorem longer {z c g H : ℕ} (le : h≤H) (seen : smaller z d c g h=true) :
    smaller z d c g H=true := by
  have pos : 0<z+3^d*1 := by positivity
  rw [semantics pos rfl] at seen ⊢
  obtain ⟨p,pp,s,time,hit,cap,saving⟩ := seen
  exact ⟨p,pp,s,time.trans le,hit,cap,saving⟩

theorem small_address {a : ℕ} (low : a≤1) (d h : ℕ) : a%3^d∈addresses d h := by
  let H := h+3^d
  have high : 3^d<2^H := lt_of_le_of_lt (show 3^d≤H by unfold H;omega) Nat.lt_two_pow_self
  have complete := full low d H high
  have more : h≤H := Nat.le_add_right ..
  simp only [addresses,keptTrits,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,
    found,partner] at complete ⊢
  exact ⟨⟨complete.1.1,fun hit => complete.1.2 (longer more hit)⟩,fun hit => complete.2 (longer more hit)⟩

theorem witness {z : ℕ} (positive : 0<z) (b d h floor : ℕ) :
    ∃ k>floor, Meet k z ∧ allowed b d h (2*k) ∧
      Protected k (2*k) (2*(b+2)+3) d ∧ Protected k (2*k+1) (2*(b+2)+3) d := by
  obtain ⟨k,large,res,turn,link⟩ := every_component positive (b+2) d 0 floor
  have eq0 := Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp res)
  have digits : k%3^d≤1 := by omega
  have left : k%2^b=2^b-1 := by
    obtain ⟨u,rise,_,_⟩ := turn
    have run : 2^b∣k+1 := (pow_dvd_pow 2 (by omega : b≤b+2)).trans ⟨u,rise⟩
    have div := Nat.mod_eq_zero_of_dvd run
    have lt := Nat.mod_lt k (Nat.two_pow_pos b)
    have eq : (k%2^b+1)%2^b=0 := by rwa [Nat.mod_add_mod]
    have le : 2^b≤k%2^b+1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero eq)
    omega
  refine ⟨k,large,link,?_,both_sides turn (by omega) digits (.inl rfl),
    both_sides turn (by omega) digits (.inr rfl)⟩
  rw [allowed,Nat.mul_div_cancel_left _ (by decide : 0<2),left,eq0]
  exact ⟨by omega,last_row b,by simpa using small_address (a:=0) (by decide) d h⟩

theorem nonempty (b d h : ℕ) : (cells b d h).Nonempty := by
  obtain ⟨k,_,_,ok,_⟩ := witness (by decide : 0<1) b d h 0
  exact ⟨2*k%period b d,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.mod_lt _ (by unfold period;positivity)),(periodic ..).mpr ok⟩⟩

end CollatzMarks.PairArrival
