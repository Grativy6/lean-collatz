import CollatzMarks.LocalFloor.Blocks

/-! At height 12 the last thirteen shortcuts have a fixed joint
residue modulo 2^13 and 27. Their entire price table can be
checked on the single representative 63256. -/
namespace CollatzMarks.LocalFloor
open Thin Climbs
open private profile_shift profile_end from CollatzMarks.Window
variable {k n u q t j : ℕ}

theorem terminal (g : Site (Home.exit t) k u 12 q) (odd : q%2=1) :
    (shortcut^[10+3*k]) (Home.root t)%221184=63256 := by
  have h := (block_at g.src).2
  have line := g.line
  rw [pow_add,Nat.mul_right_comm] at line
  have hi := g.hi
  have trit := dvd_mul_of_dvd_left
    (pow_dvd_pow 3 (show 3≤2*k by omega)) u
  let x := (shortcut^[10+3*k]) (Home.root t)
  have m : x ≡ 63256 [MOD 8192] := by
    apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 8192 9)
    have coeff : 9*x+40=4096*q := by unfold x;omega
    clear * - coeff odd
    unfold Nat.ModEq
    omega
  have y : x ≡ 63256 [MOD 27] := by
    have e : 27∣x+5 := h.symm ▸ trit
    clear * - e
    unfold Nat.ModEq
    omega
  have both := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8192 27)).mp ⟨m,y⟩
  exact both

theorem representative (r : n%221184=63256) (small : j≤13) :
    odds j n=odds j 63256 ∧ digit j n=digit j 63256 := by
  have e : n=2^j*(27*(2^(13-j)*(n/221184)))+63256 := by
    rw [Nat.mul_left_comm (2^j) 27,←Nat.mul_assoc (2^j),
      ←pow_add,Nat.add_sub_of_le small]
    omega
  unfold odds digit
  rw [e,←profile_end,←profile_end j 63256,profile_shift]
  exact ⟨rfl,Nat.add_modEq_right_iff.mpr
    (dvd_mul_of_dvd_right (dvd_mul_right 27 _) _)⟩

def charge (j : ℕ) :=
  306*j+extra (digit j 63256)-(2350+485*odds j 63256)

theorem charges : ∀ j∈List.range 14,
    (j≤10 → charge j≤208) ∧ (j=11 → charge j=225) ∧
    (12≤j → charge j=1270) := by decide +kernel

private theorem balance (hi : 4≤k) (small : j≤13) :
    charge j≤52*k ↔ j≤10 ∨ (j=11 ∧ 5≤k) ∨ 25≤k := by
  obtain ⟨a,b,c⟩ := charges j (List.mem_range.mpr (by omega))
  omega

theorem tail (hi : 4≤k) (g : Site (Home.exit t) k u 12 q) (odd : q%2=1)
    (small : j≤13) :
    bar (3*k+j-1) (digit (10+3*k+j) (Home.root t)) ≤ odds (10+3*k+j) (Home.root t) ↔
    j≤10 ∨ (j=11 ∧ 5≤k) ∨ 25≤k := by
  obtain ⟨cost,rem⟩ := representative (terminal g odd) small
  have digit_add (a b x : ℕ) : digit (a+b) x=digit b ((shortcut^[a]) x) := by
    rw [digit,digit,Nat.add_comm,Function.iterate_add_apply]
  rw [←balance hi small,digit_add,score_add _ (10+3*k) j,(block_at g.src).1,cost,rem]
  unfold bar charge
  omega

end CollatzMarks.LocalFloor
