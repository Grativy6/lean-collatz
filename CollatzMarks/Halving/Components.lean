import CollatzMarks.Halving.Price
import CollatzMarks.Halving.Clocks

/-! The switch separates the local question in every positive
component. Neither answer decides the global conjecture. -/
namespace CollatzMarks.Halving
open IntervalMap PairArrival Second Entrance ExitBudget Reverse
variable {n s m z : ℕ}

/-- Preserve a chosen number of binary and ternary digits, as
well as the answer, and enter any given orbit component. -/
theorem Aligned.copy (a : Aligned n s) (pos : 0<z) (k b B : ℕ) :
    ∃ y>B, Aligned y s ∧ y ≡ n [MOD 2^k*3^b] ∧ Meet y z ∧
      (Extra y 7 s 9 ↔ Extra n 7 s 9) := by
  obtain ⟨j,large,_,meet⟩ := Progression.meets_every_address pos (s+10+k) (9+b) n (B+1)
  let y := n+2^(s+10+k)*3^(9+b)*j
  have big : B<y := by
    have := Nat.le_mul_of_pos_left j (by positivity : 0<2^(s+10+k)*3^(9+b))
    unfold y;omega
  have eq : y=n+2^(s+9)*3^9*(2*2^k*3^b*j) := by
    unfold y
    rw [pow_add 2 (s+10),pow_add 3 9,pow_succ 2 (s+9)];ring
  have t : Aligned y s := by rw [eq];exact (a.shift _).1
  have moduli : ∀ i, i≤s+10+k → y ≡ n [MOD 2^i*3^b] := by
    intro i hi
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left
      (Nat.mul_dvd_mul (pow_dvd_pow 2 hi) (pow_dvd_pow 3 (by omega : b≤9+b))) _)
  refine ⟨y,big,t,moduli k (by omega),meet,?_⟩
  exact (exact_price (s:=s) a.live (2^(s+10)*3^b) 0).mpr (dvd_mul_right ..)
    _ _ (Nat.zero_le _) (Nat.zero_le _) t a (moduli _ (by omega))

theorem Aligned.other (a : Aligned n s) (pos : 0<z) (b B : ℕ) :
    ∃ y>B, Aligned y s ∧ y ≡ n [MOD 2^(s+9)*3^b] ∧ Meet y z ∧
      (Extra y 7 s 9 ↔ ¬Extra n 7 s 9) := by
  have loss : ¬2^(s+10)∣2^(s+9)*3^b := by
    rw [pow_succ 2 (s+9),Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)]
    have := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=b))
    omega
  obtain ⟨x,_,ax,same,flip⟩ := a.twin loss B
  obtain ⟨y,big,ay,eq,meet,ok⟩ := ax.copy pos (s+9) b B
  exact ⟨y,big,ay,eq.trans same,meet,ok.trans flip⟩

theorem both_answers (pos : 0<z) (live : 2≤s) (b B : ℕ) :
    ∃ x>B, ∃ y>B, Aligned x s ∧ Aligned y s ∧ x ≡ y [MOD 2^(s+9)*3^b] ∧
      Meet x z ∧ Meet y z ∧ Extra x 7 s 9 ∧ ¬Extra y 7 s 9 := by
  obtain ⟨n,_,a⟩ := aligned_above live B
  obtain ⟨x,lx,ax,_,mx,_⟩ := a.copy pos (s+9) b B
  obtain ⟨y,ly,ay,eq,my,flip⟩ := ax.other pos b B
  by_cases yes : Extra x 7 s 9
  · exact ⟨x,lx,y,ly,ax,ay,eq.symm,mx,my,yes,fun h => flip.mp h yes⟩
  exact ⟨y,ly,x,lx,ay,ax,eq,my,mx,flip.mpr yes,yes⟩

theorem residual (live : 2≤s) (B : ℕ) :
    CollatzTarget ↔ ∀ n>B, Aligned n s → ¬Extra n 7 s 9 → ReachesOne n := by
  constructor
  · exact fun all _ hi _ _ => all _ (by omega)
  intro test z pos
  obtain ⟨_,_,y,hi,_,a,_,_,meet,_,miss⟩ := both_answers pos live 9 B
  exact meet.reachesOne_iff.mp (test y hi a miss)

end CollatzMarks.Halving
