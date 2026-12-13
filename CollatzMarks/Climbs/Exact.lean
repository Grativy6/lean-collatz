import CollatzMarks.Climbs.Site

/-! When the height separates consecutive possible slopes, each
eligible visit has an exact halving count. The divisibility
condition rules out contact while the guest is still climbing. -/
namespace CollatzMarks.Climbs
open Reverse Entrance IntervalMap
variable {n k u H q s t : ℕ}

structure Ready (n k u H q : ℕ) : Prop extends Site n k u H q where
  odd : q%2=1
  high : 4*4^H<3^(2*k+2)*u
  indiv : ¬u∣3*(2^H-5)

theorem Ready.short (g : Ready n k u H q) : ¬Early u q ∧ ¬Early u (3*q+1) := by
  have hi := Nat.pow_le_pow_right (by decide : 0<2) g.depth
  have odd := g.odd
  have stop : ¬u∣3*(q+1) := by
    intro small
    have add : 2^H*(3*(q+1))=3^(2*k+3)*u+3*(2^H-5) := by
      have line := g.slope
      rw [Nat.mul_add, Nat.mul_one] at line
      rw [Nat.mul_left_comm, Nat.mul_add, Nat.mul_one]
      rw [Nat.mul_left_comm] at line
      omega
    have yes := dvd_mul_of_dvd_right small (2^H)
    rw [add] at yes
    exact g.indiv ((Nat.dvd_add_right (dvd_mul_left _ _)).mp yes)
  constructor
  · rintro (⟨_,h⟩|⟨_,_⟩)
    · exact stop (dvd_mul_of_dvd_right h _)
    omega
  rintro (⟨_,_⟩|⟨_,h⟩)
  · omega
  exact stop (by rwa [show 3*(q+1)=3*q+1+2 by omega])

theorem Ready.first (g : Ready n k u H q) (s : ℕ) :
    ¬Seen (start u s) n 0 (5*k+H+2) := by
  have high := Nat.pow_le_pow_right (by decide : 0<2) g.depth
  have near : Near u (2*k+2) H q := by
    have rel := g.line
    exact ⟨by rw [Nat.mul_add];omega,by omega,g.high⟩
  rw [at_last,g.clock.1,g.clock.2,add_zero]
  rintro ⟨t,hit,paid⟩
  rcases near.cut g.live.1 g.live.2 (s:=s) (t:=t) ⟨hit,paid⟩ with ⟨_,h⟩|⟨_,_,_,_,_,bad⟩
  · exact g.short.1 h
  have := g.line
  omega

theorem Ready.after (g : Ready n k u H q) : Near u (2*k+3) H (3*q+1) := by
  have h := g.high
  have slope := g.slope
  have high := Nat.pow_le_pow_right (by decide : 0<2) g.depth
  refine ⟨?_,by omega,?_⟩
  · rw [Nat.mul_add _ (3*q+1)];omega
  exact h.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem Ready.at_clock (g : Ready n k u H q) :
    Hit u s (3*q+1) (2*k+3) t ↔
      ∃ b∈choices H, s+b=2*k+3 ∧ t=s+(2*k+3)+H := by
  have shape : (3*q+1)%6=4 := by have := g.odd;omega
  constructor
  · intro hit
    rcases g.after.cut g.live.1 g.live.2 hit with ⟨_,early⟩|⟨b,le,cost,len,last,_⟩
    · exact (g.short.2 early).elim
    exact ⟨b,member.mpr ⟨le,(accepts_iff g.live.2 shape g.slope cost).mpr last⟩,cost,len⟩
  rintro ⟨b,ok,cost,rfl⟩
  exact arrives (by have := g.live.1;omega) cost
    ((accepts_iff g.live.2 shape g.slope cost).mp (member.mp ok).2)

theorem Ready.all (g : Ready n k u H q) (s : ℕ) :
    Seen (start u s) n 0 (5*k+H+3) ↔ ∃ b∈choices H, s+b=2*k+3 := by
  obtain ⟨go,fee⟩ := g.next g.odd
  rw [at_last,go,fee,add_zero]
  constructor
  · rintro ⟨t,hit,cap⟩
    obtain ⟨b,ok,pay,_⟩ := (g.at_clock (s:=s) (t:=t)).mp ⟨hit,cap⟩
    exact ⟨b,ok,pay⟩
  rintro ⟨b,ok,pay⟩
  exact ⟨_,g.at_clock.mpr ⟨b,ok,pay,rfl⟩⟩

end CollatzMarks.Climbs
