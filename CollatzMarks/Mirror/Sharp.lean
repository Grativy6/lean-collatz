import CollatzMarks.Mirror.Rising
import CollatzMarks.Mirror.HeightTest
import CollatzMarks.Mirror.Block

/-! Matching odd-cost lower bounds at step 51 on two domains.
A clock always counts ordinary steps unless explicitly labelled odd. -/
namespace CollatzMarks.Mirror
open Reverse

theorem coordinates {v : ℕ} (long : 2^17∣raised v+1) :
    ∃ z, v=14368+32768*z ∧ start v=58854503+134217728*z ∧
      4*(collatzStep^[34]) (raised v)=1486144995800+4*3^25*z := by
  obtain ⟨u,eq⟩ := long
  have inv : 32768∣6561*v+5088 := ⟨u,by norm_num [raised] at eq;omega⟩
  have e : (6561*v+5088) ≡ 6561*14368+5088 [MOD 32768] :=
    (Nat.modEq_zero_iff_dvd.mpr inv).trans (by decide)
  have low := (by decide : Nat.Coprime 32768 6561)
  have bits : v%32768=14368 :=
    (Nat.ModEq.add_right_cancel' 5088 e).cancel_left_of_coprime low.gcd_eq_one
  refine ⟨v/32768,by omega,by unfold start;omega,?_⟩
  have h := row (show 2^17∣raised v+1 from ⟨u,eq⟩)
  norm_num [raised] at h
  norm_num [raised]
  omega

theorem narrow {v : ℕ} (long : 2^17∣raised v+1) (lane : start v%2187=1819) :
    ∃ z, start v=275607850087+293534171136*z ∧
      4*(collatzStep^[34]) (raised v)=6959420205741716+4*3^32*z := by
  obtain ⟨q,_,n,y⟩ := coordinates long
  have e : 134217728*q+58854503 ≡ 134217728*2053+58854503 [MOD 2187] := by
    rw [Nat.add_comm,←n]
    exact lane.trans (by decide : 1819=(134217728*2053+58854503)%2187)
  have low := (by decide : Nat.Coprime 2187 134217728)
  have bits : q%2187=2053 :=
    (Nat.ModEq.add_right_cancel' 58854503 e).cancel_left_of_coprime low.gcd_eq_one
  refine ⟨q/2187,by omega,?_⟩
  norm_num at y ⊢
  omega

private theorem invoice {p n z j k f b s : ℕ}
    (big : 10≤n) (lt : p<n) (hit : (collatzStep^[j]) p=z)
    (enough : k≤oddMoves p j) (pos : 0<k)
    (address : z ≡ b [MOD 2*3^k]) (no : possible f b k=false)
    (price : ℕ) (low : n≤price)
    (h : 6^k*price≤2^(f+1)*(z-2*2^k))
    (u : 3^s*n≤2^s*price) (m : 4*3^(s+1)*n≤5*2^(s+1)*price) :
    k+s+1≤oddMoves p j ∧ (p%12=5 → k+s+3≤oddMoves p j) := by
  obtain ⟨a,t,eq,odd,ct⟩ := odd_suffix pos enough
  rw [eq,Nat.add_comm,Function.iterate_add_apply] at hit
  have floor := costly hit ct address no h
  obtain ⟨un,mark⟩ := toll big lt odd (low.trans floor)
    (u.trans (Nat.mul_le_mul_left _ floor)) (m.trans (Nat.mul_le_mul_left _ floor)) rfl
  rw [eq,oddMoves_add,ct]
  exact ⟨by omega,fun flag => by have := mark flag;omega⟩

theorem broad {v p j : ℕ} (long : 2^17∣raised v+1)
    (small : p<start v) (first : fresh (start v) p 51 j) :
    63≤oddMoves p j ∧ (p%12=5 → 65≤oddMoves p j) := by
  obtain ⟨z,_,n,y⟩ := coordinates long
  have enough := (fifty_one long small first).1
  obtain ⟨_,b,_,meet,cnt⟩ := enter (h:=16) (by unfold start raised;omega) small long
    (transfer (i:=33) first)
  rw [←cnt]
  refine invoice (s:=37) (by omega) small meet (by omega) (by decide) ?_ blocked
    (4000000*start v) (by omega) ?_ ?_ ?_
  all_goals (norm_num [Nat.ModEq] at y ⊢; omega)

theorem screened {v p j : ℕ} (long : 2^17∣raised v+1) (lane : start v%2187=1819)
    (small : p<start v) (first : fresh (start v) p 51 j) :
    73≤oddMoves p j ∧ (p%12=5 → 75≤oddMoves p j) := by
  obtain ⟨z,n,y⟩ := narrow long lane
  have enough := (fifty_one long small first).1
  obtain ⟨_,b,_,meet,cnt⟩ := enter (h:=16) (by unfold start raised;omega) small long
    (transfer (i:=33) first)
  rw [←cnt]
  refine invoice (s:=40) (by omega) small meet (by omega) (by decide) ?_ screened_blocked
    (14000000*start v) (by omega) ?_ ?_ ?_
  all_goals (norm_num [Nat.ModEq] at y ⊢; omega)

end CollatzMarks.Mirror
