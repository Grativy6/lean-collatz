import CollatzMarks.Cluster.Receiver

/-! The terminal test reads the cheapest possible origin. It may
search farther backwards than the original number of swaps. -/
namespace CollatzMarks.Receiver
open Wide Roll Origin Crossing
open private before after failed from CollatzMarks.Roll.Directed

theorem move {q w b h t : ℕ} (e : Edge q b h w)
    (dis : Diff (left q) (right q) t) :
    ∃ u<t, Diff (left w) (right w) u := by
  obtain ⟨a,d⟩ := e.swap
  have advance := e.advance
  have nz : w≠0 := by
    rintro rfl
    rcases dis with ⟨_,no⟩|⟨_,no⟩
    · exact failed no d ⟨9,by decide +kernel⟩
    · exact failed no a ⟨1,by decide⟩
  rcases dis with ⟨hit,no⟩|⟨hit,no⟩
  · have lim := before hit a (by unfold right;omega)
    exact ⟨_,by show t-(b+h)<t;omega,.inr ⟨after hit a lim,failed no d⟩⟩
  · have lim := before hit d (by unfold left;omega)
    exact ⟨_,by show t-(b+h)<t;omega,.inl ⟨after hit d lim,failed no a⟩⟩

theorem exit {q t : ℕ} (dis : Diff (left q) (right q) t) :
    ∃ k b h w, Path q k b h w ∧ ¬entered w := by
  induction t using Nat.strongRecOn generalizing q with
  | ind t ih =>
    by_cases inside : entered q
    · obtain ⟨i,a,rfl⟩ := (families q).mp inside
      obtain ⟨s,u,fac,_,hit|⟨w,act,_⟩⟩ := (entry i a).exit
      · have same := hit.2.meet.reachesOne_iff
        rcases dis with ⟨yes,no⟩|⟨yes,no⟩
        · exact (no (same.mp ⟨_,yes⟩)).elim
        · exact (no (same.mpr ⟨_,yes⟩)).elim
      · have e : (shape i).Lands a s w := by
          unfold Shape.Lands
          rw [fac,←act];ring
        obtain ⟨_,lt,next⟩ := move (edge e) dis
        obtain ⟨_,_,_,_,p,last⟩ := ih _ lt next
        exact ⟨_,_,_,_,.step (edge e) p,last⟩
    · exact ⟨_,_,_,_,.stop _,inside⟩

/-- The budget function chooses any additional backward depth.
No start, times or intermediate counters are supplied to the reader. -/
def Ticket (depth extra : ℕ → ℕ) (k w : ℕ) :=
  let d := k+extra k
  let q := sender w (k%2) d
  ¬entered w ∧ Cluster.retained (depth q) q ∧
  read w (k%2) d=Exit.start q ∧ ∃ b h, Path q k b h w

theorem terminal (depth extra : ℕ → ℕ) :
    CollatzTarget ↔ ∀ k w, Ticket depth extra k w → Front.direction k w := by
  constructor
  · intro yes k w _
    unfold Front.direction
    split <;> intro _
    · exact yes _ (by unfold left;omega)
    · exact yes _ (by unfold right;omega)
  · intro solve
    apply LeastUnitFailure.iff_none.mpr
    intro n fail
    obtain ⟨q,same,pass,good,bad⟩ := Exit.obstruction fail
    obtain ⟨t,hit⟩ := good
    obtain ⟨k,b,h,w,path,out⟩ := exit (q:=q) (t:=t) (.inr ⟨hit,bad⟩)
    have dec := Exit.read_source (pass 0)
    rw [same] at dec
    have src := (exact_source ..).mp dec
    obtain ⟨cost,senderEq⟩ := recover fail src path (Nat.mod_mod k 2) (Nat.le_add_right k (extra k))
    have ticket : Ticket depth extra k w := by
      unfold Ticket
      dsimp only
      rw [senderEq,cost,same]
      exact ⟨out,Cluster.picked fail same pass ⟨_,hit⟩ bad _,rfl,_,_,path⟩
    have atEnd := solve k w ticket
    have walk := path.output
    have yes : ReachesOne (atRight q (b+h)) := (reachesOne_iterate_iff _ _).mpr ⟨_,hit⟩
    apply bad
    apply (reachesOne_iterate_iff _ (b+h)).mp
    change ReachesOne (atLeft q (b+h))
    unfold Front.direction at atEnd
    split at walk <;> rename_i e
    · rw [if_pos e] at atEnd
      rw [(Prod.mk.inj walk).2] at yes
      rw [(Prod.mk.inj walk).1]
      exact atEnd yes
    · rw [if_neg e] at atEnd
      rw [(Prod.mk.inj walk).2] at yes
      rw [(Prod.mk.inj walk).1]
      exact atEnd yes

end CollatzMarks.Receiver
