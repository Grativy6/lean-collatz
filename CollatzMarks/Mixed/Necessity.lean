import CollatzMarks.Mixed.Fifth
import CollatzMarks.Mirror.Extract

/-! A visitor newly admitted at time five must pay the minimal
mirror price. This forces both the ternary label and the sender. -/
namespace CollatzMarks.Entrance
open Reverse Mirror ExitBudget
variable {p k i j d : ℕ}

private theorem new_visit (hit : (collatzStep^[j]) p=(collatzStep^[i]) k)
    (cost : oddMoves p j≤oddMoves k i+d)
    (earlier : ∀ a < i, ¬Seen p k d a)
    (new : ∀ a < i, (collatzStep^[a]) k ≠ (collatzStep^[i]) k) : fresh k p i j := by
  refine ⟨hit.symm,?_⟩
  intro a lt b le same
  have room : b+(i-a)≤j := by
    by_contra! short
    apply new (a+(j-b)) (by omega)
    rw [Nat.add_comm,Function.iterate_add_apply,same,
      ←Function.iterate_add_apply,Nat.sub_add_cancel le,hit]
  apply earlier a lt
  refine ⟨a,le_rfl,b,same.symm,?_⟩
  have bound : oddMoves p (b+(i-a))≤oddMoves p j := by
    obtain ⟨e,equal⟩ := Nat.exists_eq_add_of_le room
    rw [equal,oddMoves_add p (b+(i-a))];omega
  have total : oddMoves k a+oddMoves ((collatzStep^[a]) k) (i-a)=oddMoves k i := by
    rw [←oddMoves_add,Nat.add_sub_of_le lt.le]
  rw [oddMoves_add,←same] at bound
  omega

private theorem higher (run : 8∣k+1) :
    ∀ a<5, (collatzStep^[a]) k≠(collatzStep^[5]) k := by
  obtain ⟨_,a,b,_⟩ := branch (h:=0) ((by decide : 2^1∣8).trans run)
  obtain ⟨_,c,d,_⟩ := branch (h:=1) ((by decide : 2^2∣8).trans run)
  obtain ⟨_,_,e,_⟩ := branch (h:=2) run
  have h := row (r:=3) run
  intro i lo
  norm_num at a b c d e h
  interval_cases i <;> norm_num <;> omega

theorem third_price : Price false 3 0 12 8 := by
  have no := (noMirror_complete (r:=3) (h:=7) (n:=30) (by decide +kernel)).mp
    (by decide +kernel)
  exact ⟨by decide,(first_trit (by decide)).mono (by decide),by decide,
    ⟨39,by decide +kernel⟩,fun a t h e => no a t h e,by decide,by decide⟩

private theorem decode {v : ℕ} (eq : 128*k+90=531441*v) :
    k%531441=506529 := by
  have share : 128*k+90 ≡ 128*506529+90 [MOD 531441] := by
    rw [eq]
    exact (Nat.mod_eq_zero_of_dvd (dvd_mul_right 531441 v)).trans (by decide)
  have a := (share.add_right_cancel' 90).cancel_left_of_coprime
    (by decide : Nat.Coprime 531441 128)
  exact a

theorem forced_fifth (bits : k%8=7) (small : p<k) (miss : ¬Seen p k 12 4)
    (hit : (collatzStep^[j]) p=(collatzStep^[5]) k) (paid : oddMoves p j≤15) :
    k%531441=506529 ∧ p=sideVisitor k ∧ j=36 ∧ oddMoves p j=15 := by
  have run : 8∣k+1 := by omega
  obtain ⟨u,base⟩ := run
  have price : oddMoves k 5=3 := by
    have a := rise_count (r:=3) (n:=k) ⟨u,base⟩
    have b := (branch (w:=k) (h:=2) ⟨u,base⟩).2.2.1
    change oddMoves k 6=3 at a
    change (collatzStep^[5]) k=2*(collatzStep^[6]) k at b
    rw [show 6=5+1 by rfl,oddMoves,oddUpdate,if_pos (by rw [b];omega)] at a
    exact a
  have first := new_visit hit (d:=12) (by rw [price];exact paid)
    (fun _ lt h => miss (h.extend (by omega))) (higher ⟨u,base⟩)
  obtain ⟨time,cost,a,x,v,root,hx,eq,orig⟩ :=
    third_price.extract (u:=u) base small (by simp) first paid
  have seed := (all_roots (n:=60) (by decide +kernel) _).mp root
  rw [show roots (3+0) 8 60=[39] by decide +kernel] at seed
  obtain rfl := List.mem_singleton.mp seed
  change p+1=4096*v at orig
  change x+1=531441*v at eq
  change x+39=32*8*(4*u) at hx
  have tag := decode (k:=k) (v:=v) (by clear * - hx eq base;omega)
  have rem : k%4251528=3695175 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 531441)).mp
      (show k ≡ 3695175 [MOD 8] ∧ k ≡ 3695175 [MOD 531441] from ⟨bits,tag⟩)
  refine ⟨tag,?_,time,cost⟩
  have value := Nat.mod_add_div k 4251528
  rw [rem] at value
  unfold sideVisitor
  clear * - value orig eq hx base
  omega

end CollatzMarks.Entrance
