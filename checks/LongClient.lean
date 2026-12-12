import CollatzMarks.LongReturn.Screen

/-! Check the promised shape using the ordinary step, including
the actual exponent of two and the distinct roles of the clocks. -/
namespace LongClient
open CollatzMarks CollatzMarks.LongReturn CollatzMarks.Mirror
open CollatzMarks.Reverse

theorem all_lengths (r e B : ℕ) (hr : 0<r) (two : 2≤e) (le : r≤e) :
    ∃ n p a b j, B<n ∧ 0<a ∧ 0<b ∧ j≤10*r+133 ∧ ∀ i,
      let x := n+a*i
      let y := p+b*i
      x%6561=6193 ∧ 2^e∣(collatzStep^[18]) x+1 ∧
      ¬2^(e+1)∣(collatzStep^[18]) x+1 ∧ y<x ∧ y%12=5 ∧
      oddMoves y j=18*r/5+54 ∧ fresh x y (17+2*r) j := by
  obtain ⟨v,p,a,big,_,rows⟩ := family r e B hr le two
  let g := 3*2^(prefixLen r+(a+(e-r+4))+2)
  refine ⟨start v,p,4096*stride e (prefixLen r),g,duration r a,big,?_,?_,(rows 0).2.2.time,?_⟩
  · unfold stride;positivity
  · unfold g;positivity
  intro i
  let w := v+stride e (prefixLen r)*i
  have eq : start v+4096*stride e (prefixLen r)*i=start w := by unfold start w;ring
  obtain ⟨lo,len,hit⟩ := rows i
  dsimp only
  rw [eq,(at_eighteen w).1]
  exact ⟨terminal lo,len.divides le_rfl,len.next,hit.less,hit.mark,hit.price,hit.fresh⟩

theorem sample (B : ℕ) :
    ∃ l : LongReturn.Line 17 18, ∀ i, B<l.original i ∧
      Survives 131 51 (l.original i) ∧ 2^(17+131+51)∣raised (l.parameter i)+1 :=
  beyond 17 131 51 B (by decide)

#print axioms all_lengths
#print axioms sample
#print axioms LongReturn.within
#print axioms LongReturn.partner_target
#print axioms LongReturn.remaining
#print axioms LongReturn.Line.complete
#print axioms LongReturn.Line.refine_index

end LongClient
