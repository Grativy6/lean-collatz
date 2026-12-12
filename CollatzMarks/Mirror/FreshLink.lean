import CollatzMarks.Mirror.Link

/-! Adding or removing the checkpoint prefix preserves the first meeting.
The verification uses only the original rise and the two smaller starts. -/
namespace CollatzMarks.Mirror
open Reverse
variable {w p q r s m n i j : ℕ}

private theorem rising {k : ℕ} (run : 2^k∣w+1) :
    w≤(collatzStep^[2*k]) w := by
  have cmp := Nat.mul_le_mul_right (w+1) (Nat.pow_le_pow_left (by decide : 2≤3) k)
  rw [←row run] at cmp
  have := Nat.le_of_mul_le_mul_left cmp (Nat.two_pow_pos k)
  omega

/-- Every earlier even observation has exactly one factor of two. -/
private theorem earlier (run : 2^r∣w+1) (lt : i < 2*r-1) :
    let x := (collatzStep^[i]) w
    w≤x ∧ (x%2=1 ∨ (2*w≤x ∧ x%4=2)) := by
  let k := i/2
  have le : k+1≤r := by unfold k;omega
  have divide (j : ℕ) (l : j≤r) := (pow_dvd_pow 2 l).trans run
  rcases show i=2*k ∨ i=2*k+1 by unfold k;omega with eq|eq
  · rw [eq]
    exact ⟨rising (divide _ (by omega)),.inl (branch (divide (k+1) le)).1⟩
  have high := rising (divide _ le)
  have odd := (branch (divide (k+1+1) (by omega))).1
  have hit := (branch (divide (k+1) le)).2.2.1
  dsimp only at hit odd ⊢
  rw [eq,hit]
  omega

private theorem prepend_cut {a : ℕ} (run : 2^r∣w+1) (small : p<w) (below : q<w)
    (kind : a=1 ∨ a=2) (eq : 3*p+1=2^a*q) (visit : fresh w q (2*r-1) j) :
    fresh w p (2*r-1) (j+(1+a)) := by
  obtain ⟨go,_⟩ := LongReturn.cut (by omega : 1≤a) eq
  constructor
  · rw [Function.iterate_add_apply,go];exact visit.1
  intro i lt k le
  by_cases after : 1+a≤k
  · obtain ⟨b,e⟩ := Nat.exists_eq_add_of_le after
    rw [e,Nat.add_comm,Function.iterate_add_apply,go]
    exact visit.2 i lt b (by omega)
  have old := earlier run lt
  dsimp only at old
  have first : collatzStep p=3*p+1 := by
    have even : 2∣3*p+1 := eq.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  rcases show k=0 ∨ k=1 ∨ (k=2 ∧ a=2) by omega with rfl|rfl|⟨rfl,rfl⟩
  · rw [Function.iterate_zero_apply];omega
  · rw [Function.iterate_one,first]
    rcases kind with rfl|rfl <;> norm_num at eq <;> omega
  change _ ≠ collatzStep (collatzStep p)
  norm_num at eq
  rw [first,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
  omega

private theorem remove_cut (go : (collatzStep^[n]) p=q) (visit : fresh w p i (j+n)) :
    fresh w q i j := by
  have eq := visit.1
  rw [Function.iterate_add_apply,go] at eq
  refine ⟨eq,?_⟩
  intro x lt y le
  rw [←go,←Function.iterate_add_apply]
  exact visit.2 x lt _ (by omega)

theorem Link.steps (link : Link s m p q) :
    (collatzStep^[2*(m-s)+1]) p=q := by
  obtain ⟨mark,⟨rfl,one⟩|⟨rfl,two⟩⟩ := link
  · rw [Nat.add_sub_cancel_left]
    exact (LongReturn.cut (p:=p) (x:=q) (a:=2) (by decide) one).1
  let z := (3*p+1)/4
  have a := (LongReturn.cut (p:=p) (x:=z) (a:=2) (by decide) (by unfold z;norm_num;omega)).1
  have b := (LongReturn.cut (p:=z) (x:=q) (a:=1) (by decide) (by unfold z;norm_num;omega)).1
  rw [Nat.add_sub_cancel_left]
  change (collatzStep^[(1+1)+(1+2)]) p=q
  rw [Function.iterate_add_apply,a,b]

theorem Link.fresh_iff {d h : ℕ} (link : Link s m p q) (run : 2^r∣w+1)
    (small : p<w) (below : q<w) :
    fresh w p (2*r-1) (partnerClock true r d m h) ↔ fresh w q (2*r-1) (partnerClock false r d s h) := by
  have len : partnerClock true r d m h=partnerClock false r d s h+(2*(m-s)+1) := by
    obtain ⟨_,⟨e,_⟩|⟨e,_⟩⟩ := link <;> simp [partnerClock] <;> omega
  rw [len]
  refine ⟨remove_cut link.steps,?_⟩
  intro visit
  obtain ⟨mark,⟨rfl,one⟩|⟨rfl,two⟩⟩ := link
  · rw [Nat.add_sub_cancel_left]
    exact prepend_cut run small below (a:=2) (.inr rfl) one visit
  let z := (3*p+1)/4
  have lt : z<w := by unfold z;omega
  have last := prepend_cut run lt below (a:=1) (.inl rfl) (by unfold z;norm_num;omega) visit
  rw [Nat.add_sub_cancel_left]
  exact prepend_cut run small lt (a:=2) (.inr rfl) (by unfold z;norm_num;omega) last

end CollatzMarks.Mirror
