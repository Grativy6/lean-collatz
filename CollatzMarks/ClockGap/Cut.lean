import CollatzMarks.ClockGap.Tickets

/-! Apply a receipt to every higher lift on the original grid.
The older clock correction belongs to another address. -/
namespace CollatzMarks.ClockGap
open Finset Thin LocalFloor
variable {a d n u t : ℕ}

theorem index_hit {g : Ticket} (hg : g∈tickets) (u : ℕ) :
    caught (g.index+2^g.depth*u) := by
  obtain ⟨pos,_,_,_,_,ticket⟩ := valid_tickets g hg
  have two : 2∣2^g.depth*u := dvd_mul_of_dvd_left (dvd_pow_self _ pos.ne') _
  rcases ticket with h|⟨l,mem,depth,rem⟩
  · exact .inl (by omega)
  right
  refine ⟨l,mem,?_⟩
  rw [depth,pow_succ',Nat.mul_assoc,
    show (g.index+2*(2^l.bits*u))/2=g.index/2+2^l.bits*u by omega,
    Nat.add_mul_mod_self_left,rem]

theorem paid_route (h : paid d n) : ∃ t, n=start 852989 t ∧ caught t := by
  obtain ⟨g,mem,_,eq⟩ := h
  let u := n/period g.depth
  refine ⟨_,?_,index_hit mem u⟩
  have rep : site g+period g.depth*u=n := by rw [←eq];exact Nat.mod_add_div ..
  conv_lhs => rw [←rep]
  unfold site start period
  ring

theorem separate_clock (h : paid d n) : ¬tag d n := by
  obtain ⟨t,rfl,_⟩ := paid_route h
  rintro ⟨k,v,_,_,_,eq⟩
  unfold Climbs.Home.root start at eq
  omega

noncomputable def clearCells (d : ℕ) := (grid d).filter (paid d)
noncomputable def remainingCells (d : ℕ) := net d \ clearCells d

theorem clean_subset (d : ℕ) : clearCells d ⊆ net d := by
  intro n yes
  obtain ⟨ok,go⟩ := mem_filter.mp yes
  exact keep.mpr ⟨ok,separate_clock go⟩

theorem membership :
    n∈remainingCells d ↔ n∈net d ∧ ¬paid d n := by
  rw [remainingCells,clearCells,mem_sdiff,mem_filter,keep]
  tauto

theorem coverage : CollatzTarget ↔
    ∀ a<4478976, key a∈live → ∀ t, ∃ d, start a (t%2^d)∉remainingCells d := by
  constructor
  · intro all a small ok t
    obtain ⟨d,no⟩ := checkpoint_target.mp all a small ok t
    exact ⟨d,fun yes => no (membership.mp yes).1⟩
  intro exitAll
  apply SievePath.conclude
  intro a small t cand unit
  by_cases old : covered (start a t)
  · exact .inr (LocalFloor.smaller old)
  have yes := (read _).mpr ⟨cand,old⟩
  rw [fixed] at yes
  obtain ⟨d,no⟩ := exitAll a small yes t
  rw [membership] at no
  by_cases hit : paid d (start a (t%2^d))
  · have same : start a (t%2^d)=start a t%period d := by
      have le : start a (t%2^d)<period d := by
        have h := Nat.mul_le_mul_left 4478976 (Nat.mod_lt t (Nat.two_pow_pos d))
        change 4478976*(t%2^d+1)≤_ at h
        unfold start period;omega
      have eq : start a (t%2^d)+period d*(t/2^d)=start a t := by
        unfold start period
        rw [Nat.add_assoc,Nat.mul_assoc,←Nat.mul_add,Nat.mod_add_div]
      rw [←eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt le]
    rw [same,paid_period] at hit
    obtain ⟨j,eq,h⟩ := paid_route hit
    rw [eq];exact .inr (wins h)
  exact escapes small yes unit (fun e => no ⟨e,hit⟩)

end CollatzMarks.ClockGap
