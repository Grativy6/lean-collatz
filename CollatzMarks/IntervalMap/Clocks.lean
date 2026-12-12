import CollatzMarks.IntervalMap.Pair
import CollatzMarks.Mirror.FreshLink

/-! Different clocks cannot bring the first adjacent pair together
any earlier. Keep every ordinary value, including the intermediate evens. -/
namespace CollatzMarks.IntervalMap
open ExitBudget PairMap
open private rising from CollatzMarks.Mirror.FreshLink

variable {k r u i j : ℕ}

private theorem below (run : 2^r∣k+1) (le : i≤r) : 2^i∣k+1 :=
  (pow_dvd_pow 2 le).trans run

private theorem profile (run : 2^r∣k+1) (le : i≤2*r) :
    ∃ t≤r, (collatzStep^[i]) k=endValue k t ∨
      (0<t ∧ (collatzStep^[i]) k=2*endValue k t) := by
  rcases show i=2*(i/2) ∨ i=2*(i/2)+1 by omega with eq|eq
  · exact ⟨i/2,by omega,.inl (congrArg (fun t => (collatzStep^[t]) k) eq)⟩
  have lt : i/2+1≤r := by omega
  have hit := (Mirror.branch (below run lt)).2.2.1
  exact ⟨_,lt,.inr ⟨by omega,(congrArg (fun t => (collatzStep^[t]) k) eq).trans hit⟩⟩

private theorem tag (run : 2^i∣k+1) (pos : 0 < i) : endValue k i%3=2 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact (Mirror.branch run).2.2.2

private theorem unequal (a : 2^i∣k+1) (b : 2^j∣2*k+1+1) :
    endValue k i ≠ endValue (2*k+1) j := by
  intro same
  have l := Mirror.row a
  have r := Mirror.row b
  unfold endValue at same
  rw [same] at l
  have eq : 2^j*3^i=2*2^i*3^j := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<k+1 by omega)
    calc
      _ = 2^i*(2^j*((collatzStep^[2*j]) (2*k+1)+1)) := by rw [Nat.mul_assoc,←l];ring
      _ = _ := by rw [r];ring
  rcases le_total j i with less|less
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le less
    have h : 3^d=2*2^d := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^j*3^j)
      rw [pow_add,pow_add] at eq
      convert eq using 1 <;> ring
    have := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow (n:=d))
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le less
  have h : 2^d=2*3^d := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i*3^i)
    rw [pow_add,pow_add] at eq
    convert eq using 1 <;> ring
  have := Nat.pow_le_pow_left (by decide : 2≤3) d
  have := Nat.two_pow_pos d
  omega

private theorem last_ne (start : k+1=2^r*u) (long : 2≤r) (turn : endValue k r%4=2) :
    endValue k r/2 ≠ 2*k+1 := by
  have odd : 3^r%8=1 ∨ 3^r%8=3 := by
    suffices all : ∀ n : ℕ, 3^n%8=1 ∨ 3^n%8=3 from all r
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ];omega
  have div := (pow_dvd_pow 2 long).trans (show 2^r∣k+1 from ⟨u,start⟩)
  norm_num at div
  have eq := end_eq start
  intro same
  have small : u∣1 := by
    refine ⟨4*2^r-3^r,?_⟩
    rw [Nat.mul_sub,Nat.mul_comm u (4*_),Nat.mul_comm u (3^r),Nat.mul_assoc,←start]
    omega
  rw [Nat.eq_one_of_dvd_one small,mul_one] at eq
  omega

theorem separate (start : k+1=2^r*u) (long : 2≤r) (turn : endValue k r%4=2) :
    ¬Box (2*k) (2*k+1) (2*r+2) := by
  have l : 2^r∣k+1 := ⟨u,start⟩
  have right : 2^(r+1)∣2*k+1+1 := ⟨u,by rw [pow_succ',Nat.mul_assoc,←start];omega⟩
  rintro ⟨a,la,b,lb,eq⟩
  obtain ⟨j,lj,hj⟩ := profile right (show b≤2*(r+1) by omega)
  have br := below right lj
  have big : 2*k+1≤endValue (2*k+1) j := rising br
  by_cases zero : a=0
  · subst a
    change 2*k=_ at eq
    rcases hj with h|⟨_,h⟩ <;> omega
  rw [show a=a-1+1 by omega,Function.iterate_succ_apply,
    show collatzStep (2*k)=k by simp [collatzStep]] at eq
  by_cases last : a=2*r+2
  · rw [show a-1=2*r+1 by omega,Function.iterate_succ_apply'] at eq
    change collatzStep (endValue k r)=_ at eq
    rw [collatzStep,if_pos (by rw [Nat.even_iff];omega)] at eq
    rcases hj with h|⟨_,h⟩
    · by_cases zero : j=0
      · subst j;exact last_ne start long turn (eq.trans h)
      have := tag br (by omega)
      have := tag l (by omega)
      omega
    omega
  obtain ⟨i,li,hi⟩ := profile l (show a-1≤2*r by omega)
  have bl := below l li
  have diff := unequal bl br
  rcases hi with h|⟨il,h⟩ <;> rcases hj with g|⟨jl,g⟩
  · omega
  · have := tag br jl
    by_cases zero : i=0
    · subst i;change _=k at h;omega
    have := tag bl (by omega)
    omega
  · have := tag bl il
    by_cases zero : j=0
    · subst j;change _=2*k+1 at g;omega
    have := tag br (by omega)
    omega
  omega

theorem deadline (start : k+1=2^r*u) (long : 2≤r) (turn : endValue k r%4=2) (h : ℕ) :
    Box (2*k) (2*k+1) h ↔ 2*r+3≤h := by
  constructor
  · rintro ⟨i,li,j,lj,hit⟩
    by_contra! early
    exact separate start long turn ⟨i,by omega,j,by omega,hit⟩
  exact fun le => ⟨_,le,_,le,(first_contact start turn).1⟩

end CollatzMarks.IntervalMap
