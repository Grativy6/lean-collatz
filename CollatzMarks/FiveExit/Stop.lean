import CollatzMarks.FiveExit.Short

/-! Return to the ordinary clock. Cut a long arrival at its
last A odd updates. The entry to that suffix would already
have been visible to the original protected interval. -/
namespace CollatzMarks.FiveExit
open Beyond Entrance Reverse Thin
open private count_le from CollatzMarks.Window
variable {t : Cut} {n k x z p j d : ℕ}

theorem Scene.suffix (g : Scene n k x z t)
    (hit : (collatzStep^[j]) p=z) (cap : oddMoves p j≤t.bill k) :
    Known t p x (oddMoves p j) ∨
      (n<p ∧ (oddMoves p j=t.bill k → p%2=1 → ∃ b, 2^b*n≤p ∧ 8*(p+1)≤2^b*(8*(n+1)+(8+4*t.extra)))) := by
  have comp : ∃ h, (shortcut^[h]) p=z ∧ h+odds h p=j := by
    rcases g.terminal with odd|even
    · exact Cycle.ordinary_to_short odd hit
    obtain ⟨h,pr,go⟩ := AfterTurn.finish (by omega : z%3≠1) hit
    exact ⟨h,go,pr⟩
  obtain ⟨h,reach,price⟩ := comp
  have eq := (Incoming.profile_bill h p).1
  rw [price] at eq
  rw [eq] at cap ⊢
  by_cases long : t.width≤h
  · exact g.walk long reach cap
  refine .inr ⟨g.early (by omega) reach cap,?_⟩
  intro impossible
  have lo := g.high
  have cut := g.cert.2.1
  unfold Cut.bill at cut
  have bound : odds h p≤h := count_le ..
  unfold Cut.bill at impossible;omega

theorem Scene.before (g : Scene n k x z t) (band : Band n n d 8 8)
    (pos : 0<p) (lt : p<n) (m : ℕ) (budget : m≤t.bill k+d) : ¬Known t p x m := by
  obtain ⟨go,paid⟩ := scaled g.chain
  have reach := (pairs_paid _).carry g.chain band
  rw [(lengths k).1] at reach
  have rem := g.rem
  have no := reach.next_pair go paid (by omega)
  obtain ⟨last,cost⟩ := original g.chain rem 1 (by decide)
  change (collatzStep^[12*k+2]) n=(3*x+1)/2 at last
  change oddMoves n (12*k+2)=5*k+1 at cost
  rintro ⟨j,eq,bill⟩
  apply no p pos lt
  rw [at_last,last,cost]
  exact ⟨j,by omega,by unfold Cut.bill at budget;omega⟩

theorem Scene.denied (g : Scene n k x z t) (band : Band n n d 8 (8+4*t.extra)) :
    ¬Sender n z (t.bill k+d) := by
  have slim := band.narrow (by omega : 8≤8+4*t.extra)
  rintro ⟨p,pos,low,s,go,price⟩
  by_cases enough : oddMoves p s≤t.bill k
  · have high := (g.suffix go enough).resolve_left (g.before slim pos low _ price)
    exact low.not_ge high.1.le
  have room := g.cert.2.1
  have hi := g.high
  unfold Cut.bill at room
  obtain ⟨i,j,dur,odd,bill⟩ := Mirror.odd_suffix
    (by unfold Cut.bill;omega : 0<t.bill k) (by omega : t.bill k≤oddMoves p s)
  have tail : (collatzStep^[j]) ((collatzStep^[i]) p)=z := by
    rw [←Function.iterate_add_apply,Nat.add_comm,←dur,go]
  rw [dur,oddMoves_add,bill] at price
  rcases g.suffix tail bill.le with old|new
  · obtain ⟨u,last,fee⟩ := old
    apply g.before slim pos low (t.bill k+d) le_rfl
    exact ⟨i+u,by rw [Nat.add_comm,Function.iterate_add_apply,last],
      by rw [oddMoves_add];omega⟩
  obtain ⟨b,lo,top⟩ := new.2 bill odd
  exact band.block _ _ lo top (.inl odd) ⟨p,pos,low,i,rfl,by omega⟩

end CollatzMarks.FiveExit
