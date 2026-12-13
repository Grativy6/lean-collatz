import CollatzMarks.First158.Spur

/-! Only the offset seven at length 161 can connect a
smaller marked input to the target. The entire line of
inputs is checked together. -/
namespace CollatzMarks.First158
open Route Thin ClockGap
variable {t p i h : ℕ}

def baseLine : Line := ⟨8957952,852989⟩
def guestLine : Line := ⟨6291456,599081⟩
def point (a h : ℕ) : Line := ⟨2^h*14348907,2^h*1366329-a⟩

theorem tests :
    sole baseLine guestLine 32 14 (point 7 3)=true ∧
    Side.priceTree baseLine 48 14 (point 13 4)=true ∧
    Side.priceTree baseLine 48 14 (point 47 6)=true ∧
    Side.priceTree baseLine 48 14 (point 107 7)=true := by decide +kernel

theorem identify (small : p<Side.home t) (mark : p%12=5)
    (inPath : Portal p (Side.turn t) i h) :
    p=visitor t ∧ i=259 ∧ h=172 := by
  obtain ⟨b,a,v,which,cap,length,charge,eq⟩ := inPath
  have original : baseLine.value t=Side.home t := by unfold baseLine Line.value Side.home;dsimp;ring
  have guest : guestLine.value t=visitor t := by unfold guestLine Line.value visitor;dsimp;ring
  have hit := Incoming.profile_bill b p
  rw [←original] at small
  have go (h : ℕ) (idx : v-158=h) (enough : a≤2^h*1366329) :
      (collatzStep^[b+odds b p]) p=(point a h).value t := by
    rw [hit.2,point,Line.value];dsimp only
    rw [idx,Side.turn] at eq
    rw [show 2^h*(1366328+14348907*t+1)=(2^h*14348907)*t+2^h*1366329 by ring] at eq
    omega
  rw [←guest]
  rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨id,steps,fee⟩ := sole_ok tests.1 small mark (go 3 rfl (by decide)) (hit.1.trans_le cap)
    have count := hit.1
    exact ⟨id,by omega,by omega⟩
  · exact False.elim (Side.priceTree_ok tests.2.1 small mark
      ⟨_,go 4 rfl (by decide),hit.1.trans_le cap⟩)
  · exact False.elim (Side.priceTree_ok tests.2.2.1 small mark
      ⟨_,go 6 rfl (by decide),hit.1.trans_le cap⟩)
  exact False.elim (Side.priceTree_ok tests.2.2.2 small mark
    ⟨_,go 7 rfl (by decide),hit.1.trans_le cap⟩)

end CollatzMarks.First158
