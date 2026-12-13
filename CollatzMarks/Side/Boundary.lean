import CollatzMarks.Side.Ratio

/-! A few known input bits at the projected point eliminate the
near misses that satisfy the coarse bounds. -/
namespace CollatzMarks.Side
open Thin
open private profile_end profile_shift from CollatzMarks.Window
variable {r e q z c i b v u y : ℕ}

theorem bits (bal : Level c r q ((shortcut^[r+5]) z))
    (count : odds (r+5) z+e=r+5) (le : i≤r+5)
    (path : z=2^i*v+b) (profile : shortcutProfile i b=(u,y)) :
    6561*2^i*(3^u*v+y+1)≤3^(e+u)*c*(675807+6561*q) ∧
    3^(e+u)*c*(675807+6561*q)≤6561*2^i*(3^u*v+y+2^(e+u-i)) := by
  have h := segment bal count le
  have go : (shortcut^[i]) z=3^u*v+y := by rw [←profile_end,path,profile_shift,profile]
  have cost : odds i z=u := by rw [odds,path,profile_shift,profile]
  simpa only [go,cost] using h

theorem outside (bal : Level c r q ((shortcut^[r+5]) z))
    (count : odds (r+5) z+e=r+5)
    (turn : c=9 → 3≤r ∧ q%64=1) (res : q%8=1)
    (miss : (c=27 ∧ e=3 ∧ z=3^e*c*q+75086) ∨ (c=9 ∧ e=4 ∧ z=3^e*c*q+75086) ∨
      (c=9 ∧ e=1 ∧ z=3^e*c*q+2780)) : False := by
  rcases miss with ⟨rfl,rfl,eq⟩|⟨rfl,rfl,eq⟩|⟨rfl,rfl,eq⟩
  · have h := bits bal count (show 3≤r+5 by omega)
      (show z=2^3*(z/8)+7 by omega)
      (show shortcutProfile 3 7=(3,26) by decide)
    norm_num at h
    omega
  · have := turn rfl
    have h := bits bal count (show 6≤r+5 by omega)
      (show z=2^6*(z/64)+39 by omega)
      (show shortcutProfile 6 39=(5,152) by decide)
    norm_num at h
    omega
  have := turn rfl
  have h := bits bal count (show 4≤r+5 by omega)
    (show z=2^4*(z/16)+7 by omega)
    (show shortcutProfile 4 7=(3,13) by decide)
  norm_num at h
  omega

end CollatzMarks.Side
