import CollatzMarks.NextCheckpoint.Tables

/-! Construct all the new early checkpoint offers. In particular
the 44 and 46 routes use the same 37-step suffix as the 42 route. -/
namespace CollatzMarks.NextCheckpoint
open FirstCheckpoint Reverse
open private shift from CollatzMarks.Mirror.At53.Entries

def last := [387942,484750,102064,243733,479929,224050,57838,296950,326434,
             121720,339538,50117]

def early (q T J : ℕ) :=
  earlyFive q T J ∨
  (1≤T ∧ 44≤J ∧ q%177147=105952) ∨
  (46≤J ∧ q%531441=289128) ∨
  (1≤T ∧ 46≤J ∧ q%531441=361831) ∨
  (1≤T ∧ 47≤J ∧ q%531441∈last)

theorem path44 (x : ℕ) : FiveHit (origin (177147*x+105952)) 1 44 := by
  let b := 90310400+2^24*9*x
  have eq : parent37 (81*x+48)+1=3^2*b := by unfold parent37 b;ring
  rw [show origin (177147*x+105952)=entry (81*x+48) by unfold entry origin;ring]
  exact use_left (by decide) eq rfl (by norm_num [b];omega)

theorem path46 (x : ℕ) : FiveHit (origin (531441*x+361831)) 1 46 := by
  let b := 102804736+2^24*9*x
  have eq : parent37 (243*x+165)+1=3^3*b := by unfold parent37 b;ring
  rw [show origin (531441*x+361831)=entry (243*x+165) by unfold entry origin;ring]
  exact use_left (by decide) eq rfl (by norm_num [b];omega)

/-- This residue admits the shorter route for every next trit. -/
theorem path47 (x : ℕ) : FiveHit (origin (531441*x+479929)) 1 47 := by
  let b := 45453056+2^24*3*x
  have eq : parent37 (243*x+219)+1=3^4*b := by unfold parent37 b;ring
  rw [show origin (531441*x+479929)=entry (243*x+219) by unfold entry origin;ring]
  exact use_right (by decide) eq rfl (by norm_num [b];omega)

theorem direct46 (x : ℕ) : FiveHit (origin (531441*x+289128)) 0 46 := by
  let p := 3*2^30*x+1752492713
  have join := (shift (x:=1752492713) (k:=18) (t:=46) (z:=origin 289128)
    (by decide +kernel) (by decide +kernel) (6*x)).1
  refine ⟨p,?_,?_,0,le_rfl,46,le_rfl,?_⟩
  · norm_num [p,origin];omega
  · rw [show p=1752492713+12*(2^28*x) by unfold p;ring,Nat.add_mul_mod_self_left]
  rw [Function.iterate_zero_apply, show p=1752492713+2^(46-18)*(2*(6*x)) by unfold p;ring,join]
  unfold origin;ring

private def senders := [2351434409,2938217129,618640937,1477339817,1358035169,
  350573705,1799904233,1978615721,737781929,2058043049,303774377]

private theorem other47 {r : ℕ} (mem : r∈last) (x : ℕ) :
    FiveHit (origin (531441*x+r)) 1 47 := by
  by_cases branch : r=479929
  · subst r;exact path47 x
  have table : ∀ i ∈ last, i≠479929 → ∃ p ∈ senders,
      p%12=5 ∧ p<origin i ∧ (collatzStep^[47]) p=3*origin i+1 ∧ oddMoves p 47=19 := by
    decide +kernel
  obtain ⟨p,_,mark,low,hit,cost⟩ := table r mem branch
  have seen := (shift hit cost (6*x)).1
  refine ⟨p+2^(47-19)*(2*(6*x)),?_,?_,1,le_rfl,47,le_rfl,?_⟩
  · norm_num [origin] at low ⊢;omega
  · rw [show 2^(47-19)*(2*(6*x))=12*(2^28*x) by ring,Nat.add_mul_mod_self_left,mark]
  rw [Function.iterate_one,collatzStep,
    if_neg (by rw [Nat.even_iff];norm_num [origin];omega),seen]
  unfold origin;ring

theorem enough {q T J : ℕ} (yes : early q T J) : FiveHit (origin q) T J := by
  rcases yes with old|⟨t,j,eq⟩|⟨j,eq⟩|⟨t,j,eq⟩|⟨t,j,mem⟩
  · exact sufficient_five old
  · rw [show q=177147*(q/177147)+105952 by omega]
    exact (path44 _).extend t j
  · rw [show q=531441*(q/531441)+289128 by omega]
    exact (direct46 _).extend (Nat.zero_le _) j
  · rw [show q=531441*(q/531441)+361831 by omega]
    exact (path46 _).extend t j
  have ok := other47 mem (q/531441)
  rw [Nat.div_add_mod] at ok
  exact ok.extend t j

end CollatzMarks.NextCheckpoint
