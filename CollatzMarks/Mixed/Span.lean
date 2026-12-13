import CollatzMarks.Mixed.Normalized

/-! A nine-bit reading either already supplies a hit within 102
positions, or leads to 367 modulo 512 in at most 25 steps. At that
one address we distinguish the 32 possible fourteen-bit lifts. -/
namespace CollatzMarks.Spectrum

def short (x : ℕ) := decide (x%512=187 ∨ x%512=251 ∨ x%512=407 ∨ x%512=443)

private def try_first (x : ℕ) :=
  (List.range 102).any (fun j => short (3^j*x)) ||
  (List.range 26).any (fun j => (3^j*x)%512 == 367)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem base :
    (List.range 512).all (fun x => (x%2 == 0) || try_first x)=true := by decide +kernel

def second : List ℕ := [6,10,22,34,66,70,76]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem look :
    (List.range 32).all (fun k => second.any (fun j => gate (3^j*(512*k+367))))=true :=
  by decide +kernel

theorem congr {x y : ℕ} (eq : x ≡ y [MOD 16384]) : gate x=gate y := by
  have a : x%4=y%4 := eq.of_dvd (by decide : 4∣16384)
  have b : x%2^9=y%2^9 := eq.of_dvd (by decide : 2^9∣16384)
  have c : x%2^14=y%2^14 := eq
  simp only [gate,ties,row,a,b,c]

theorem immediate {x : ℕ} (ok : short x=true) : gate x=true := by
  have h : x%4=3 ∧ ties 9 2 x=true := by
    rw [short,decide_eq_true_eq] at ok
    have same : x%2^9=x%512 := rfl
    simp only [ties,row,same]
    rw [←Nat.mod_mod_of_dvd x (by decide : 4∣512)]
    rcases ok with e|e|e|e <;> rw [e] <;> decide +kernel
  simp [gate,h.1,h.2]

theorem refine_at {x : ℕ} (address : x%512=367) :
    ∃ j≤76, gate (3^j*x)=true := by
  let k := x%16384/512
  have small : k<32 := by unfold k;omega
  have rep : x ≡ 512*k+367 [MOD 16384] := by
    have eq : x%16384=512*k+367 := by unfold k;omega
    rw [←eq]
    exact (Nat.mod_modEq ..).symm
  have q := List.all_eq_true.mp look k (List.mem_range.mpr small)
  obtain ⟨j,sel,h⟩ := List.any_eq_true.mp q
  refine ⟨j,?_,?_⟩
  · exact (show ∀ n ∈ second, n≤76 by decide +kernel) j sel
  rw [congr (rep.mul_left _)];exact h

theorem select {x : ℕ} (odd : x%2=1) : ∃ j<102, gate (3^j*x)=true := by
  have row := List.all_eq_true.mp base (x%512) (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,beq_iff_eq,Nat.mod_mod_of_dvd _ (by decide : 2∣512),odd] at row
  have h := row.resolve_left (by decide)
  rw [try_first,Bool.or_eq_true] at h
  rcases h with early | late
  · obtain ⟨j,lo,yes⟩ := List.any_eq_true.mp early
    have eq : (3^j*(x%512))%512=(3^j*x)%512 := (Nat.mod_modEq x 512).mul_left _
    refine ⟨j,List.mem_range.mp lo,immediate ?_⟩
    unfold short at *
    rwa [eq] at yes
  obtain ⟨i,lo,yes⟩ := List.any_eq_true.mp late
  have eq : (3^i*(x%512))%512=(3^i*x)%512 := (Nat.mod_modEq x 512).mul_left _
  rw [beq_iff_eq,eq] at yes
  obtain ⟨j,hi,ok⟩ := refine_at yes
  rw [List.mem_range] at lo
  exact ⟨j+i,by omega,by rw [pow_add,Nat.mul_assoc];exact ok⟩

theorem window {u : ℕ} (odd : u%2=1) (m : ℕ) (size : 4≤m) :
    ∃ r, m≤r ∧ r<m+102 ∧
      let n := start u r
      exitValue u r%4=2 ∧
      ∃ h, (h=2 ∨ h=4) ∧ 0<n/2^h ∧ n/2^h<n ∧
        (collatzStep^[2*r+(28-h)]) n=(collatzStep^[2*(r-h)+28]) (n/2^h) := by
  have par := Nat.odd_iff.mp (((show Odd (3:ℕ) by decide).pow (n:=m-4)).mul
    (Nat.odd_iff.mpr odd))
  obtain ⟨j,lo,ok⟩ := select par
  rw [←Nat.mul_assoc,←pow_add] at ok
  exact ⟨j+(m-4)+4,by omega,by omega,aligned (by omega) ok⟩

end CollatzMarks.Spectrum
