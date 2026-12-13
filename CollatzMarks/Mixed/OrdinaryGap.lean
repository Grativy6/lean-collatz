import CollatzMarks.Mixed.Separated

/-! A fixed amount of extra ordinary time cannot find a return
to the earlier starts on every exponent. Aligning a meeting may
spend one further halving, charged in the conversion below. -/
namespace CollatzMarks.Spectrum
open private settled synchronize from CollatzMarks.Window
variable {u r t n i j k : ℕ}

private theorem settle (run : 2^r∣n+1) (limit : i≤2*r+t) :
    ∃ a≤r+(t+1), (shortcut^[a]) n=settled ((collatzStep^[i]) n) := by
  induction r generalizing i n with
  | zero =>
    obtain ⟨a,le,h⟩ := synchronize i n
    exact ⟨a,by omega,h⟩
  | succ r ih =>
    obtain ⟨v,ev⟩ := run
    rw [pow_succ',Nat.mul_assoc] at ev
    have odd : n%2≠0 := by omega
    have step : (collatzStep^[2]) n=shortcut n := by
      simpa only [oddUpdate,if_neg odd] using ordinary_shortcut n
    have next : 2^r∣shortcut n+1 :=
      ⟨3*v,by rw [shortcut,if_neg odd,Nat.mul_left_comm];omega⟩
    cases i with
    | zero => exact ⟨0,by omega,by simp [settled,odd]⟩
    | succ i =>
      cases i with
      | zero =>
        refine ⟨1,by omega,?_⟩
        change shortcut n=settled (collatzStep n)
        rw [shortcut,if_neg odd,collatzStep,if_neg (by rwa [Nat.even_iff]),settled,if_pos (by omega)]
      | succ i =>
        obtain ⟨a,le,h⟩ := ih (i:=i) next (by omega)
        refine ⟨a+1,by omega,?_⟩
        rw [Function.iterate_succ_apply,show i+1+1=i+2 by omega,
          Function.iterate_add_apply collatzStep i 2,step,h]

/-- A bounded-gap obstruction, even allowing two independent clocks.
The caps are relative to the two starts' own forced runs. The clocks
may also be stopped at any earlier point during those runs. -/
theorem ordinary (odd : u%2=1) (budget m : ℕ) (far : 20*(budget+2)≤m) :
    ∃ r, m≤r ∧ r≤m+7*(budget+2) ∧ exitValue u r%4=2 ∧
      ∀ k<r, ∀ i≤2*r+budget, ∀ j≤2*k+budget,
        (collatzStep^[i]) (start u r)≠(collatzStep^[j]) (start u k) := by
  have pos : 0<u := by omega
  obtain ⟨r,lo,hi,side,blocked⟩ := no_shortcuts odd
    (by omega : 2≤budget+2) m far
  refine ⟨r,lo,hi,side,?_⟩
  intro k lt i li j lj same
  obtain ⟨a,ha,left⟩ := settle (n:=start u r) (r:=r) (t:=budget) ⟨u,start_eq pos _⟩ li
  obtain ⟨b,hb,right⟩ := settle (n:=start u k) (r:=k) (t:=budget) ⟨u,start_eq pos _⟩ lj
  rw [same] at left
  exact blocked k lt a (by omega) b (by omega) (left.trans right.symm)

theorem drop_bits (pos : 0<u) (le : k≤r) :
    start u r / 2^(r-k)=start u k := by
  have ha := start_eq pos k
  have hb := start_eq pos r
  have factor : start u r+1=2^(r-k)*(start u k+1) := by
    rw [ha,hb,←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel le]
  rw [Nat.mul_comm] at factor
  apply Nat.div_eq_of_lt_le
  · rw [Nat.add_mul,Nat.one_mul] at factor
    have := Nat.two_pow_pos (r-k)
    omega
  · omega

end CollatzMarks.Spectrum
