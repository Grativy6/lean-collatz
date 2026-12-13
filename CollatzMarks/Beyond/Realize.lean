import CollatzMarks.Beyond.Address

/-! Prescribe a finite word and the ternary digits independently,
even after fixing a positive orbit component and a lower bound. -/
namespace CollatzMarks.Beyond
open IntervalMap PairArrival Entrance ExitBudget Reverse
variable {n d r h z x : ℕ} {rs : List ℕ}

theorem prepend (live : 0<h) (odd : x%2=1) (r : ℕ) :
    ∃ n, Turn n r ∧ halfway n r ≡ x [MOD 2^h] := by
  let v := Nat.chineseRemainder
    (((by decide : Nat.Coprime 2 3).pow_left (h+1)).pow_right r) (2*x+1) 0
  obtain ⟨u,eq⟩ := Nat.modEq_zero_iff_dvd.mp v.property.2
  have tag : 3^r*u ≡ 2*x+1 [MOD 2^(h+1)] := by rw [←eq];exact v.property.1
  have small : 3^r*u%4=(2*x+1)%4 := tag.of_dvd (pow_dvd_pow 2 (by omega : 2≤h+1))
  have pu : u%2=1 := by
    have par : 3^r*u%2=1 := by omega
    rw [Nat.mul_mod] at par
    have := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=r))
    rw [this] at par;omega
  let n := 2^r*u-1
  have src : n+1=2^r*u := Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) (by omega : 0<u))
  have top := end_eq src
  have side : endValue n r%4=2 := by omega
  have lift : 3^r*u=2*halfway n r+1 := by unfold halfway;omega
  rw [lift,pow_succ'] at tag
  exact ⟨n,⟨u,src,pu,side⟩,Nat.ModEq.mul_left_cancel' (by decide : 2≠0) (tag.add_right_cancel' 1)⟩

theorem construct (live : ∀ i∈rs, 0 < i) : ∃ x, Follows x rs := by
  induction rs with
  | nil => exact ⟨1,1,Chain.nil (by decide)⟩
  | cons r rs ih =>
    obtain ⟨x,z,rest⟩ := ih fun i mem => live i (List.mem_cons_of_mem _ mem)
    obtain ⟨n,turn,eq⟩ := prepend (by unfold bits;omega : 0<bits rs) rest.head r
    obtain ⟨_,chain⟩ := (cylinder rest _).mpr eq
    exact ⟨n,_,Chain.step (live _ List.mem_cons_self) turn chain⟩

theorem realize (live : ∀ i∈rs, 0 < i) (pos : 0<z) (d t B : ℕ) :
    ∃ n>B, Follows n rs ∧ n ≡ t [MOD 3^d] ∧ Meet n z := by
  obtain ⟨x,y,chain⟩ := construct live
  let a := Nat.chineseRemainder
    (((by decide : Nat.Coprime 2 3).pow_left (bits rs)).pow_right d) x t
  obtain ⟨j,large,_,link⟩ := Progression.meets_every_address pos (bits rs) d a.val (B+1)
  let n := a.val+2^bits rs*3^d*j
  have high : B<n := by
    have := Nat.le_mul_of_pos_left j (by positivity : 0<2^bits rs*3^d)
    unfold n;omega
  exact ⟨n,high,(cylinder chain _).mpr
    ((Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) _)).trans a.property.1),
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) _)).trans a.property.2,link⟩

theorem Paid.live (ok : Paid rs) : ∀ i∈rs, 0 < i := by
  induction ok with
  | nil => simp
  | tall high _ ih => exact List.forall_mem_cons.mpr ⟨by omega,ih⟩
  | pair high pos _ ih =>
    exact List.forall_mem_cons.mpr ⟨by omega,List.forall_mem_cons.mpr ⟨pos,ih⟩⟩
  | low high _ ih =>
    exact List.forall_mem_cons.mpr ⟨by decide,List.forall_mem_cons.mpr ⟨by omega,ih⟩⟩

theorem remaining (ok : Paid rs) (d B : ℕ) :
    CollatzTarget ↔ ∀ n>B, Follows n rs → 3^d∣n → Clear n d (ticks rs) → ReachesOne n := by
  constructor
  · exact fun all n big _ _ _ => all n (by omega)
  intro test z pos
  obtain ⟨n,big,⟨y,chain⟩,tag,hit⟩ := realize ok.live pos d 0 B
  have div := Nat.modEq_zero_iff_dvd.mp tag
  exact hit.reachesOne_iff.mp (test n big ⟨y,chain⟩ div
    (guarded ok chain (by rw [Nat.mod_eq_zero_of_dvd div];omega)))

end CollatzMarks.Beyond
