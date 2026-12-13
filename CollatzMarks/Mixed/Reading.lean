import CollatzMarks.Mixed.Meter

/-! An explicit length for every surplus. For long enough
initial rises only a ternary address is needed to answer existence. -/
namespace CollatzMarks.Entrance
open Mirror Reverse ExitBudget IntervalMap
variable {k w d m r c s : ℕ}

private theorem coarse (d : ℕ) :
    (2*(2*d+2)+1)*(2^(d+2))^6 ≤ (3^(d+2))^6 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d+1+2=d+2+1 by omega,pow_succ 2 (d+2),pow_succ 3 (d+2),mul_pow,mul_pow]
    rw [←Nat.mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_right (3^6) ih)
    ring_nf;omega

theorem horizon (d : ℕ) : ¬Possible false (2*d+1+1) d := by
  intro yes
  obtain ⟨_,a,t,big,_,hit,cnt,rate⟩ := required yes
  have bound := distortion hit
  rw [cnt] at bound
  rw [show fee false=1 by rfl,one_mul,show 2*d+1+1=d+(d+2) by omega,pow_add 2 d] at rate
  have short : 2^(t-(2*d+2))*4<3^d*2^(d+2) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
    rw [Nat.mul_left_comm (2^d) (3^d)]
    simpa only [show 2*d+2=d+(d+2) by omega] using rate
  have cmp : (3^(2*d+2)*a)^6 < (3^(2*d+2))^6 := calc
    _ ≤ _ := bound
    _ < (2*(2*d+2)+1)*(3^d*2^(d+2))^6 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left short (by decide : 6≠0)) (by omega)
    _ = (3^d)^6*((2*(2*d+2)+1)*(2^(d+2))^6) := by rw [mul_pow];ring
    _ ≤ (3^d)^6*(3^(d+2))^6 := Nat.mul_le_mul_left _ (coarse d)
    _ = _ := by rw [←mul_pow,←pow_add,show d+(d+2)=2*d+2 by omega]
  exact cmp.not_ge (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) _)

def readAt (m d k : ℕ) := test m d 1 k || test m d 2 k

private theorem window_top (pos : 0<m) (run : 2^m∣w+1) (above : k≤w) :
    (∃ p>0, p<k ∧ Seen p w d (2*m-1)) ↔ Sender k (endValue w m) (m+d) := by
  obtain ⟨b,rfl⟩ : ∃ b, m=b+1 := ⟨m-1,by omega⟩
  rw [show 2*(b+1)-1=2*b+1 by omega]
  have eq (p : ℕ) (lt : p<k) : Seen p w d (2*b+1) ↔ AtCost p (endValue w (b+1)) (b+1+d) := by
    rw [←last_even (lt.trans_le above) run,at_last,rise_count run];rfl
  exact ⟨fun ⟨p,hp,lt,h⟩ => ⟨p,hp,lt,(eq p lt).mp h⟩,
    fun ⟨p,hp,lt,h⟩ => ⟨p,hp,lt,(eq p lt).mpr h⟩⟩

theorem read_iff (turn : Turn k r) (long : 2≤r) (size : 6^d≤k)
    (pos : 0<m) (fit : m≤r) (toll : ¬Possible false (m+1) d) :
    Has k r d ↔ readAt m d k=true := by
  have run : 2^m∣k+1 := (pow_dvd_pow 2 fit).trans ⟨_,turn.choose_spec.1⟩
  have aux : 2^m∣2*k+1+1 := by rw [show 2*k+1+1=2*(k+1) by omega];exact dvd_mul_of_dvd_right run _
  rw [readAt,Bool.or_eq_true,←arrive (by decide : 0<1) size pos (by omega) run,
    ←arrive (by decide : 0<2) size pos (by omega) aux,←window_top pos run (le_refl k),
    ←window_top pos aux (by omega : k≤2*k+1)]
  constructor
  · rintro ⟨p,hp,lt,yes⟩
    rcases (two_prefixes lt turn long pos fit toll).mp yes with a|b
    · exact .inl ⟨p,hp,lt,a⟩
    exact .inr ⟨p,hp,lt,b⟩
  rintro (⟨p,hp,lt,a⟩|⟨p,hp,lt,b⟩)
  · exact ⟨p,hp,lt,(two_prefixes lt turn long pos fit toll).mpr (.inl a)⟩
  exact ⟨p,hp,lt,(two_prefixes lt turn long pos fit toll).mpr (.inr b)⟩

theorem same_column (same : k ≡ w [MOD 3^d]) (a : 2^m∣k+1) (b : 2^m∣w+1) :
    readAt m d k=readAt m d w := by
  obtain ⟨u,h⟩ := a
  obtain ⟨v,g⟩ := b
  have col (c : ℕ) (pos : 0<c) : column m d c k=column m d c w :=
    column_eq same (c*u) (c*v) (by rw [h];ring) (by rw [g];ring) pos
  simp only [readAt,test,col 1 (by decide),col 2 (by decide)]

theorem same_answer (left : Turn k r) (right : Turn w s) (a : 2≤r) (b : 2≤s)
    (hk : 6^d≤k) (hw : 6^d≤w) (u : 2*d+1≤r) (v : 2*d+1≤s)
    (same : k ≡ w [MOD 3^d]) : Has k r d ↔ Has w s d := by
  rw [read_iff left a hk (by omega) u (horizon d),read_iff right b hw (by omega) v (horizon d),
    same_column same ((pow_dvd_pow 2 u).trans ⟨_,left.choose_spec.1⟩)
      ((pow_dvd_pow 2 v).trans ⟨_,right.choose_spec.1⟩)]

end CollatzMarks.Entrance
