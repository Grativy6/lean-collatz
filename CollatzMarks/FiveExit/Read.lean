import CollatzMarks.FiveExit.Shortest

/-! Prescribe any of the sixteen suffixes in any positive component.
Even the critical digit can change while the ternary information
and all lower binary digits stay put. -/
namespace CollatzMarks.FiveExit.Fork
open Beyond IntervalMap
variable {n k m v z d a i : ℕ}

theorem unique {p q : Option ℕ} (left : Result n k d p) (right : Result n k d q) :
    p=q := by
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some b =>
      have lo := (right.2 _).mp left
      have hi : b≤16 := right.1
      omega
  | some a =>
    cases q with
    | none =>
      have lo := (left.2 _).mp right
      have hi : a≤16 := left.1
      omega
    | some b =>
      have diff (u : ℕ) := (left.2 u).symm.trans (right.2 u)
      have := diff (12*k+a)
      have := diff (12*k+b)
      congr 1;omega

theorem realize (pos : 0<z) (k d a r B : ℕ) :
    ∃ n>B, ∃ m, Track n k m ∧ m%16=r%16 ∧ n%3^d=a%3^d ∧ Meet n z := by
  obtain ⟨n,large,label,same,meet⟩ := prescribe pos k 15 (2048*r+453) d a B
  obtain ⟨x,c,rem⟩ := (label_iff (by omega : (2048*r+453)%2=1) (by decide : 0<15)).mp label
  change x%32768=(2048*r+453)%32768 at rem
  refine ⟨n,large,x/2048,?_,by omega,same,meet⟩
  rwa [Track,show 2048*(x/2048)+453=x by omega]

def width (k : ℕ) := if k=10 then 3 else if k=11 then 2 else if k≤14 then 4 else 0

theorem same (h : m%16=v%16) (k : ℕ) : schedule k m=schedule k v := by
  unfold schedule
  split_ifs <;> first | rfl | omega

theorem enough (hi : 10≤k) (h : m%2^(width k)=v%2^(width k)) :
    schedule k m=schedule k v := by
  unfold width at h
  split_ifs at h <;> norm_num at h <;> unfold schedule <;> split_ifs <;> first | rfl | omega

theorem read {y : ℕ} (c : Track n k m) (c' : Track y k v) (hi : 10≤k)
    (tag : n%3^d≤1) (tag' : y%3^d≤1)
    (bits : n ≡ y [MOD 2^(7*k+(11+width k))]) :
    ∀ o, Result n k d o ↔ Result y k d o := by
  have h := (scales c c' (11+width k)).mp bits
  rw [pow_add] at h
  have low : m%2^(width k)=v%2^(width k) :=
    Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ)^11≠0) (h.add_right_cancel' 453)
  have l := through c hi tag
  have r := through c' hi tag'
  rw [enough hi low] at l
  intro o
  constructor
  · intro ho;exact (unique l ho) ▸ r
  intro ho;exact (unique r ho) ▸ l

private theorem split_at (hi : 10≤k) (low : k≤14) :
    ∃ r s, r%2^(width k-1)=s%2^(width k-1) ∧
      schedule k r≠none ∧ schedule k s=none := by
  by_cases a : k=10
  · subst k;exact ⟨3,7,by decide,by decide,by decide⟩
  by_cases b : k=11
  · subst k;exact ⟨2,0,by decide,by decide,by decide⟩
  refine ⟨14,6,?_,?_,?_⟩ <;> simp [width,a,b,low,schedule,show ¬ k≤11 by omega,show 12≤k by omega]

theorem sharp (pos : 0<z) (hi : 10≤k) (low : k≤14) (tag : a%3^d≤1) (B : ℕ) :
    ∃ n>B, ∃ y>B, ∃ m v, Track n k m ∧ Track y k v ∧
      n ≡ y [MOD 2^(7*k+(11+(width k-1)))] ∧
      n%3^d=a%3^d ∧ y%3^d=a%3^d ∧ Meet n z ∧ Meet y z ∧
      ¬Clear n d (12*k+16) ∧ Clear y d (12*k+16) := by
  obtain ⟨r,s,eq,yes,no⟩ := split_at hi low
  obtain ⟨x,big,m,c,mr,l,left⟩ := realize pos k d a r B
  obtain ⟨y,tall,v,e,vs,u,right⟩ := realize pos k d a s B
  refine ⟨x,big,y,tall,m,v,c,e,?_,l,u,left,right,?_,?_⟩
  · apply (scales c e _).mpr
    rw [pow_add]
    apply Nat.ModEq.add_right 453
    apply Nat.ModEq.mul_left' (2^11)
    have divides : 2^(width k-1)∣16 := pow_dvd_pow 2 (by unfold width;split_ifs <;> omega : width k-1≤4)
    exact ((show m ≡ r [MOD 16] from mr).of_dvd divides).trans
      ((show r ≡ s [MOD 2^(width k-1)] from eq).trans ((show v ≡ s [MOD 16] from vs).of_dvd divides).symm)
  · rw [missed c hi (l.le.trans tag),same mr]
    exact yes
  rw [missed e hi (u.le.trans tag),same vs]
  exact no

end CollatzMarks.FiveExit.Fork
