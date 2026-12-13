import CollatzMarks.Mixed.Choices
import CollatzMarks.Mixed.Sample

/-! A receiving client using only exported conclusions. -/
namespace MixedClient
open CollatzMarks CollatzMarks.Mixed

theorem line (q : ℕ) :
    ∃ p>0, p<32768*q+26367 ∧ Meet (32768*q+26367) p := by
  obtain ⟨p,pos,less,_,meet⟩ := binary_line q
  exact ⟨p,pos,less,meet⟩

theorem late (H J floor : ℕ) :
    ∃ q>floor, ReachesOne (32768*q+26367) ∧
      AfterTurn.Clear (32768*q+26367) H J ∧
      ∃ p>0, p<32768*q+26367 ∧ Meet (32768*q+26367) p := by
  obtain ⟨q,big,meet,none,yes⟩ := no_deadline (by decide : 0<1) H J floor
  exact ⟨q,big,meet.reachesOne_iff.mpr ⟨0,rfl⟩,none,yes⟩

def a : TurnData := ⟨19683,3,145288623,by decide,by decide⟩
def b : TurnData := ⟨54675,3,403568949,by decide,by decide⟩

theorem opposite : source a.q%262144=source b.q%262144 ∧
    source a.q%2187=source b.q%2187 ∧ a.choice=false ∧ b.choice=true := by
  decide +kernel

theorem both : (collatzStep^[32]) 644998911=(collatzStep^[6]) 581154491 ∧
    (collatzStep^[33]) 1791616767=(collatzStep^[25]) 1511676647 :=
  ⟨a.check.2.2,b.check.2.2⟩

/-- Corrupting the ternary digit invalidates the proposed example. -/
theorem check_route : Rule.valid 18 7 1027 27 ⟨7,819,2048,2187,117,18,29,false⟩=true ∧
    Rule.valid 18 7 1027 27 ⟨7,820,2048,2187,117,18,29,false⟩=false := by
  decide +kernel

#print axioms late
#print axioms both
#print axioms check_route
end MixedClient
