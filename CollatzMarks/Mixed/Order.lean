import CollatzMarks.Mixed.Winner

/-! Same starting site. Same two records in a different order.
Even the common band and the final signed difference are identical.
For every lift, different sites are uniquely usable at the supplied
sub-schedules. The third sites differ by two. -/
namespace CollatzMarks.Phase.Order
open Stitch
open private profile_end profile_shift from CollatzMarks.Window

def start (q : ℕ) := 6718464*q+897
def low (q : ℕ) := 4194304*q+559
def mid (q : ℕ) := 4251528*q+569
def far (q : ℕ) := 7962624*q+1063

abbrev back : Clocks := (0,12)
abbrev front : Clocks := (7,0)

private theorem eval {i b o e : ℕ} (k q : ℕ) (eq : shortcutProfile i b=(o,e)) :
    (shortcut^[i]) (2^i*(k*q)+b)=3^o*(k*q)+e := by
  rw [←profile_end,profile_shift,eq]

private theorem sites (q : ℕ) :
    InBand (low q) (start q) ∧ InBand (low q) (low q) ∧ InBand (low q) (mid q) ∧
    InBand (low q) (far q) ∧ InBand (low q) (far q+2) := by
  unfold InBand Live start low mid far
  refine ⟨⟨by omega,by omega,by omega,?_⟩,⟨by omega,by omega,by omega,?_⟩,
    ⟨by omega,by omega,by omega,?_⟩,⟨by omega,by omega,by omega,?_⟩,
    ⟨by omega,by omega,by omega,?_⟩⟩
  · apply (read (r:=1) (u:=3359232*q+449) (by ring) (by omega)).mpr
    norm_num;omega
  · apply (read (r:=4) (u:=262144*q+35) (by ring) (by omega)).mpr
    norm_num;omega
  · apply (read (r:=1) (u:=2125764*q+285) (by ring) (by omega)).mpr
    norm_num;omega
  · apply (read (r:=3) (u:=995328*q+133) (by ring) (by omega)).mpr
    norm_num;omega
  · apply (read (r:=1) (u:=3981312*q+533) (by ring) (by omega)).mpr
    norm_num;omega

private theorem edges (q : ℕ) :
    (shortcut^[12]) (low q)=3*start q+2 ∧ (shortcut^[7]) (3*low q+2)=far q ∧
    (shortcut^[7]) (3*start q+2)=mid q ∧ (shortcut^[12]) (far q+2)=3*mid q+2 := by
  unfold start low mid far
  refine ⟨?_,?_,?_,?_⟩
  · convert eval (i:=12) (b:=559) (o:=9) (e:=2693) 1024 q (by decide +kernel) using 1 <;> first | ring1 | (apply congrArg (shortcut^[_]);ring)
  · convert eval (i:=7) (b:=1679) (o:=4) (e:=1063) 98304 q (by decide +kernel) using 1 <;> first | ring1 | (apply congrArg (shortcut^[_]);ring)
  · convert eval (i:=7) (b:=2693) (o:=3) (e:=569) 157464 q (by decide +kernel) using 1 <;> first | ring1 | (apply congrArg (shortcut^[_]);ring)
  · convert eval (i:=12) (b:=1065) (o:=8) (e:=1709) 1944 q (by decide +kernel) using 1 <;> first | ring1 | (apply congrArg (shortcut^[_]);ring)

theorem paths (q : ℕ) :
    Route (low q) (start q) (far q) [back,front] [start q,low q,far q] ∧
    Route (low q) (start q) (far q+2) [front,back] [start q,mid q,far q+2] := by
  obtain ⟨x,y,p,z,w⟩ := sites q
  obtain ⟨a,b,c,d⟩ := edges q
  exact ⟨.link x a.symm (.link y b (.one z)),.link x c (.link p d.symm (.one w))⟩

theorem cannot_erase_all (q : ℕ) :
    ¬Shows shortcut (start q) (3*far q+2) (schedule [back,front]) ∧
    ¬Shows shortcut (start q) (3*(far q+2)+2) (schedule [front,back]) := by
  obtain ⟨v,entry,_,_,endA⟩ := (paths q).1.selected
  change some (start q)=some v at entry
  cases Option.some.inj entry
  obtain ⟨v,entry,_,firstB,endB⟩ := (paths q).2.selected
  change some (mid q)=some v at entry
  cases Option.some.inj entry
  change 3*start q+2=(shortcut^[5]) (3*far q+2) at endA
  change (shortcut^[7]) (start q)=mid q at firstB
  change 3*mid q+2=(shortcut^[12]) (3*(far q+2)+2) at endB
  change start q≠(shortcut^[5]) (3*far q+2) ∧
    (shortcut^[7]) (start q)≠(shortcut^[12]) (3*(far q+2)+2)
  omega

theorem forced (q n : ℕ) :
    (Retains (start q) (far q) [back,front] [start q,low q,far q] n ↔ n=0) ∧
    (Retains (start q) (far q+2) [front,back] [start q,mid q,far q+2] n ↔ n=1) :=
  ⟨(paths q).1.winner (cannot_erase_all q).1 n,(paths q).2.winner (cannot_erase_all q).2 n⟩

end CollatzMarks.Phase.Order
