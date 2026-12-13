import CollatzMarks.Spare.Ten

/-! A tenth ternary digit can distinguish a second visitor
even when it cannot change existence of the first. -/
namespace CollatzMarks.Spare
open Reverse Entrance Halving
variable {n p r s j : ℕ}

def other (n : ℕ) := (2*source n-1)/3

def doubleTags : List ℕ := [34137,36213,49822,51667,58587]

theorem lift_tag (tag : n%19683∈tags) :
    source n%3=2 ↔ n%59049∈doubleTags := by
  let u := n%59049
  have lo : u%19683=n%19683 := Nat.mod_mod_of_dvd _ (by decide)
  have eq : u=n%19683+19683*(u/19683) := by rw [←lo];exact (Nat.mod_add_div ..).symm
  have small : u/19683<3 := by have : u<59049 := Nat.mod_lt _ (by decide);omega
  have ge : 2≤u := by
    have bound : ∀ x∈tags, 2≤x := by decide
    exact (bound _ tag).trans (lo.symm.le.trans (Nat.mod_le _ _))
  have form : 16384*(n+1)=16384*(u+1)+19683*(49152*(n/59049)) := by
    have h : n=u+59049*(n/59049) := (Nat.mod_add_div ..).symm
    omega
  have stay : source n%3=source u%3 := by
    rw [source,source,form,Nat.add_mul_div_left _ _ (by decide : 0<19683)]
    have high : 1≤16384*(u+1)/19683 := by omega
    rw [show 16384*(u+1)/19683+49152*(n/59049)-1=
      16384*(u+1)/19683-1+3*(16384*(n/59049)) by omega,Nat.add_mul_mod_self_left]
  have all : ∀ a∈tags, ∀ b∈List.range 3,
      source (a+19683*b)%3=2 ↔ (a+19683*b)%59049∈doubleTags := by decide +kernel
  have test := all _ tag _ (List.mem_range.mpr small)
  rw [←eq] at test
  change source u%3=2 ↔ (n%59049)%59049∈doubleTags at test
  rw [Nat.mod_mod] at test
  rwa [stay]

def Additional (n r s p j : ℕ) := 0<p ∧ p<n ∧
  (collatzStep^[j]) p=Second.peak n r s/2 ∧ oddMoves p j=r+s+10

theorem additional (q : Stage n r s) (high : 4≤r) (long : 7≤r+s)
    (gain : Gain n r s) (both : Double n r s) (p j : ℕ) :
    Additional n r s p j ↔ n%59049∈doubleTags ∧ p=other n ∧ j=time r s+1+25 := by
  rw [←lift_tag gain.member]
  constructor
  · rintro ⟨pos,lt,hit,cost⟩
    obtain ⟨odd,eq,clock⟩ := extra_pair q high long gain both pos lt hit cost
    exact ⟨by omega,by unfold other;omega,clock⟩
  rintro ⟨res,eq,clock⟩
  subst p j
  have ok := (unique q high long gain both (source n) (time r s+1+23)).mpr ⟨rfl,rfl⟩
  have fee := (forced q high long gain both ok).2.2
  obtain ⟨pos,lt,hit,_⟩ := ok
  have odd : other n%2=1 := by unfold other;omega
  have atOne : collatzStep (other n)=2*source n := by
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
    unfold other;omega
  have atTwo : (collatzStep^[2]) (other n)=source n := by
    change collatzStep (collatzStep (other n))=_
    rw [atOne];simp [collatzStep]
  have one : oddMoves (other n) 2=1 := by simp [oddMoves,oddUpdate,atOne,odd]
  refine ⟨by unfold other;omega,by unfold other;omega,?_,?_⟩
  · rw [show time r s+1+25=time r s+1+23+2 by omega,Function.iterate_add_apply,atTwo,hit]
  rw [show time r s+1+25=2+(time r s+1+23) by omega,oddMoves_add,atTwo,one,fee];omega

theorem through_ten (q : Stage n r s) (high : 4≤r) (long : 7≤r+s)
    (gain : Gain n r s) (both : Double n r s) (p j : ℕ) :
    (0<p ∧ p<n ∧ (collatzStep^[j]) p=Second.peak n r s/2 ∧ oddMoves p j≤r+s+10) ↔
    (p=source n ∧ j=time r s+1+23) ∨
    (n%59049∈doubleTags ∧ p=other n ∧ j=time r s+1+25) := by
  rw [←unique q high long gain both,←additional q high long gain both,Arrives,Additional]
  constructor
  · rintro ⟨pos,low,go,fee⟩
    by_cases cheap : oddMoves p j≤r+s+9
    · exact .inl ⟨pos,low,go,cheap⟩
    exact .inr ⟨pos,low,go,by omega⟩
  rintro (⟨pos,low,go,fee⟩|⟨pos,low,go,fee⟩) <;> exact ⟨pos,low,go,by omega⟩

end CollatzMarks.Spare
