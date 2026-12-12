import CollatzMarks.Ternary.Trits
import CollatzMarks.ExitRay

/-! The same ternary question before and after the single-even exit.
All the starts constructed for the lower bound actually reach one. -/
namespace CollatzMarks.TernaryPrice.Ray
open Exit Origin
open private phase_two phase_three from CollatzMarks.ExitRay
open private shift_multiple from CollatzMarks.DeepAncestors

abbrev source (d k : ℕ) := start (ray d k)

/-- Recover the original coordinate on the coordinator's existing family. -/
theorem identities (d k : ℕ) :
    source d k+1=2^(run d+2)*(385+1728*k) ∧
    4*ray d k+3=3^(run d)*(385+1728*k) ∧
    excess (ray d k)=run d ∧ source d k%27=1 ∧ source d k%2=1 ∧
    4478976<source d k := by
  let r := run d
  let u := 385+1728*k
  let n := 2^(r+2)*u-1
  have pos : 0<u := by unfold u;omega
  have ne : n+1=2^(r+2)*u := Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) pos)
  have four : n%4=3 := by
    rw [pow_add,Nat.mul_comm (2^r),Nat.mul_assoc] at ne
    omega
  have tern : n%27=1 := by
    have eq := Nat.ModEq.mul (show 2^(r+2) ≡ 8 [MOD 27] from phase_two (d/144+1))
      (show u ≡ 7 [MOD 27] by unfold u Nat.ModEq;omega)
    rw [←ne] at eq
    change (n+1)%27=2 at eq
    omega
  have q : 4*ray d k+3=3^r*u := by
    have hm := Nat.ModEq.mul (show 3^r ≡ 3 [MOD 64] from phase_three (d/144+1))
      (show u ≡ 1 [MOD 64] by unfold u Nat.ModEq;omega)
    change (3^r*u)%64=3 at hm
    change 4*(3^r*u/4)+3=3^r*u
    omega
  have src : Source (ray d k) n r := ⟨.inl (by omega),u,q,ne⟩
  have decoded := Origin.unique src
  have value : source d k=n := by simp [source,start,decoded]
  have time : excess (ray d k)=r := by simp [excess,decoded]
  have large : 4478976<source d k := ((retained d k).2 d le_rfl).2.1
  refine ⟨?_,q,time,?_,?_,large⟩ <;> rw [value]
  · exact ne
  · exact tern
  · omega

theorem precision (d k l b : ℕ) :
    ray d k ≡ ray d l [MOD 3^(run d+b)] ↔ source d k ≡ source d l [MOD 3^b] := by
  obtain ⟨hk,qk,_⟩ := identities d k
  obtain ⟨hl,ql,_⟩ := identities d l
  constructor
  · intro same
    have multiplied := (same.mul_left 4).add_right 3
    rw [qk,ql,pow_add] at multiplied
    have narrow := Nat.ModEq.mul_left_cancel' (Nat.pow_pos (by decide : 0<3) (n:=run d)).ne'
      multiplied
    apply Nat.ModEq.add_right_cancel' 1
    rw [hk,hl]
    exact narrow.mul_left _
  · intro same
    have shifted := same.add_right 1
    rw [hk,hl] at shifted
    have rem := Nat.ModEq.cancel_left_of_coprime
      (((by decide : Nat.Coprime 3 2).pow_left b).pow_right (run d+2)) shifted
    apply Nat.ModEq.cancel_left_of_coprime
      ((by decide : Nat.Coprime 3 4).pow_left (run d+b))
    apply Nat.ModEq.add_right_cancel' 3
    rw [qk,ql,pow_add]
    exact rem.mul_left' _

private theorem linear_start (d k : ℕ) :
    source d k=source d 0+2^(run d+8)*27*k := by
  apply Nat.add_right_cancel (m:=1)
  rw [(identities d k).1,Nat.add_right_comm,(identities d 0).1,
      show run d+8=run d+2+6 by omega,pow_add 2 (run d+2) 6]
  ring

private theorem target {x c z : ℕ} (hx : x%27=1) (hz : z%27=1) (small : z<2187)
    (co : Nat.Coprime c 81) : ∃ k, (x+c*27*k)%2187=z := by
  obtain ⟨k,h⟩ := shift_multiple co (by decide) (x/27+(81-z/27))
  obtain ⟨j,hj⟩ := h
  have low : x/27+c*k=z/27+81*(j-1) := by omega
  exact ⟨k,by
    rw [show x+c*27*k=z+2187*(j-1) by rw [show c*27*k=27*(c*k) by ring];omega,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]⟩

/-- Pick arbitrary shared low binary digits, then choose a seventh
ternary digit of the start, without losing a genuine finish. -/
theorem select (d a B : ℕ) {z : ℕ} (res : z%27=1) (small : z<2187) :
    ∃ k, B≤ray d k ∧ ReachesOne (source d k) ∧ source d k%2187=z ∧
      ray d k ≡ ray d 0 [MOD 2^a] ∧ source d k ≡ source d 0 [MOD 2^a] := by
  let t := run d+8+a
  have base := (identities d 0).2.2.2.1
  obtain ⟨w,h⟩ := target (c:=2^t) base res small ((by decide : Nat.Coprime 2 81).pow_left t)
  obtain ⟨v,hv,good⟩ := Progression.convergent_in_every_address t 7
    (source d 0+2^t*27*w) B
  let k := 2^a*(w+81*v)
  have shifted : source d k=source d 0+2^t*27*w+2^t*3^7*v := by
    rw [linear_start]
    unfold k t
    rw [pow_add 2 (run d+8) a]
    ring
  have large : B≤k := by
    have := Nat.le_mul_of_pos_left (w+81*v) (Nat.two_pow_pos a)
    unfold k
    omega
  refine ⟨k,?_,by rwa [shifted],?_,?_,?_⟩
  · rw [Exit.linear]
    exact large.trans ((Nat.le_mul_of_pos_left k
      (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide)))).trans (Nat.le_add_left _ _))
  · rw [shifted,show 2^t*3^7*v=2187*(2^t*v) by ring,Nat.add_mul_mod_self_left,h]
  · rw [Exit.linear]
    unfold k
    rw [Nat.mul_left_comm]
    exact Nat.add_mul_mod_self_left _ _ _
  · rw [linear_start]
    unfold k
    rw [Nat.mul_left_comm]
    exact Nat.add_mul_mod_self_left _ _ _

end CollatzMarks.TernaryPrice.Ray
