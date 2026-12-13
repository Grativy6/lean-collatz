import CollatzMarks.Mixed.Sparse

/-! The eight-step outcome depends on a single binary digit of
the core. When a finite answer exists, 64 is the exact width even
if every power-of-two partner is available. -/
namespace CollatzMarks.Spectrum
open private step from CollatzMarks.Mixed.Slots
variable {u m w b r : ℕ}

def Bright (u : ℕ) := u%8=1 ∨ u%8=3

private theorem stable (ok : Bright u) (k : ℕ) : Bright (3^k*u) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    unfold Bright at *
    rw [pow_succ',Nat.mul_assoc];omega

private theorem grid :
    (List.range 256).all (fun x =>
      !(x%8 == 1 || x%8 == 3) ||
        (List.range 64).any (fun i => 3^i*x%256 == 187))=true := by decide +kernel

theorem bright_index (ok : Bright u) (size : 4≤m) :
    ∃ b, m≤b ∧ b<m+64 ∧ 3^(b-4)*u%256=187 := by
  let x := 3^(m-4)*u
  have p : Bright x := stable ok _
  have hit := List.all_eq_true.mp grid (x%256) (List.mem_range.mpr (by omega))
  have target : (x%256%8 == 1 || x%256%8 == 3)=true := by
    unfold Bright at p
    simp only [Bool.or_eq_true,beq_iff_eq];omega
  rw [target] at hit
  change (List.range 64).any (fun i => 3^i*(x%256)%256 == 187)=true at hit
  obtain ⟨i,hi,yes⟩ := List.any_eq_true.mp hit
  rw [List.mem_range] at hi
  rw [beq_iff_eq] at yes
  have eq : 3^i*(x%256)%256=3^i*x%256 := (Nat.mod_modEq x 256).mul_left _
  refine ⟨m+i,by omega,by omega,?_⟩
  rw [show m+i-4=i+(m-4) by omega,pow_add,Nat.mul_assoc]
  exact eq.symm.trans yes

theorem bright_half (ok : Bright u) (size : 4≤m) :
    ∃ r, m≤r ∧ r<m+64 ∧ Within u 8 1 r := by
  obtain ⟨r,lo,hi,yes⟩ := bright_index ok size
  have hit : ties 8 2 (3^(r-4)*u)=true := by
    simp only [ties,row,show 2^8=256 by decide,yes]
    decide +kernel
  unfold Bright at ok
  have p := step (by omega : 0<u) (by omega : 3^(r-4)*u%4=3)
    (by decide : 2≤8) le_rfl (by decide : 2=2 ∨ 2=4) (by decide : 2-1≤1) hit
  rw [Nat.sub_add_cancel (by omega : 4≤r)] at p
  exact ⟨r,lo,hi,p⟩

private theorem period :
    (List.range 63).all (fun i => 3^(i+1)*187%256 != 187)=true := by decide +kernel

private theorem in_between (pos : 0<u) (far : 16≤b) (good : 3^(b-4)*u%256=187) :
    Blind u 8 63 (b+1) := by
  intro r lo hi sync
  have yes := unique_phase pos (by omega : 16≤r) sync
  let i := r-(b+1)
  have no := List.all_eq_true.mp period i (List.mem_range.mpr (by unfold i;omega))
  have eq : 3^(i+1)*(3^(b-4)*u)%256=3^(i+1)*187%256 :=
    (show 3^(b-4)*u ≡ 187 [MOD 256] from good).mul_left _
  rw [←Nat.mul_assoc,←pow_add,show i+1+(b-4)=r-4 by unfold i;omega,yes] at eq
  simp [←eq] at no

theorem sharp_half (ok : Bright u) (a : ℕ) : ∃ m, a≤m ∧ Blank u 8 63 m := by
  obtain ⟨b,far,_,good⟩ := bright_index ok (m:=a+1280) (by omega)
  have pos : 0<u := by unfold Bright at ok;omega
  have next : 3^(b+384-4)*u%256=187 := by
    rw [show b+384-4=384+(b-4) by omega,pow_add,Nat.mul_assoc]
    have eq := (show 3^(b-4)*u ≡ 187 [MOD 256] from good).mul_left (3^384)
    exact eq.trans (by decide +kernel : 3^384*187 ≡ 187 [MOD 256])
  have first := in_between pos (by omega : 16≤b) good
  have last := in_between pos (by omega : 16≤b+384) next
  rw [show b+384+1=b+1+6*64 by omega] at last
  rcases blocks pos (by decide : 0<64) (by decide) (by decide) (by omega) first last with x|x
  · exact ⟨b+1,by omega,x⟩
  exact ⟨b+1+6*64,by omega,x⟩

def Recurs (u t w : ℕ) := ∀ m≥4, ∃ r, m≤r ∧ r<m+w ∧ Slot u t r

theorem exact_eight (odd : u%2=1) (w : ℕ) :
    Recurs u 8 w ↔ Bright u ∧ 64≤w := by
  constructor
  · intro all
    have ok : Bright u := by
      by_contra bad
      unfold Bright at bad
      obtain ⟨m,lo,no⟩ := gaps_eight (by omega : u%8=5 ∨ u%8=7) w 4
      obtain ⟨r,x,y,hit⟩ := all m lo
      exact no r x y hit
    refine ⟨ok,?_⟩
    by_contra! small
    obtain ⟨m,lo,no⟩ := sharp_half ok 4
    obtain ⟨r,x,y,hit⟩ := all m lo
    exact no r x (by omega) hit
  · rintro ⟨ok,width⟩ m legal
    obtain ⟨r,x,y,hard,h,pos,_,hit⟩ := bright_half ok legal
    exact ⟨r,x,by omega,hard,h,pos,hit⟩

end CollatzMarks.Spectrum
