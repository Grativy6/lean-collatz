import CollatzMarks.Mirror.At53.Extra


/-! Run six comparisons on the unit gap. -/
namespace CollatzMarks.Mirror.At53
open Reverse Seventeen Finset

def extra (q : ℕ) :=
  test false 13 5 q || test false 12 5 (2*q+1) ||
  test false 11 5 (4*q+1) || test false 11 5 (4*q+3) ||
  test false 10 5 (8*q+5) || test false 10 5 (8*q+7)

private theorem join {j y z : ℕ} (go : (collatzStep^[112+z]) y=target j)
    (ct : oddMoves y (112+z)=48) (le : z≤3) (lead : Pre false (13-z) 5 y) :
    Extra j := by
  obtain ⟨x,i,res,limit,hit,paid⟩ := lead
  change x%9%3≠0 at res
  rw [Nat.mod_mod_of_dvd _ (by decide : 3∣9)] at res
  refine ⟨x,i+(112+z),res,by omega,?_,?_⟩
  · rw [Nat.add_comm,Function.iterate_add_apply,hit,go]
  rw [oddMoves_add,hit,paid,ct]

theorem extra_test (j : ℕ) : extra (partner j)=true ↔ Extra j := by
  simp only [extra,Bool.or_eq_true,correct]
  constructor
  · rintro (((((one|two)|three)|four)|five)|six)
    · have h := lift_entry (j:=j) (t:=112) (x:=partner j) (.inl ⟨rfl,rfl⟩)
      exact join (z:=0) h.1 h.2 (by decide) one
    · have h := lift_entry (j:=j) (t:=113) (x:=2*partner j+1) (.inr (.inl ⟨rfl,rfl⟩))
      exact join (z:=1) h.1 h.2 (by decide) two
    · have h := lift_entry (j:=j) (t:=114) (x:=4*partner j+1) (.inr (.inr ⟨rfl,.inl rfl⟩))
      exact join (z:=2) h.1 h.2 (by decide) three
    · have h := lift_entry (j:=j) (t:=114) (x:=4*partner j+3) (.inr (.inr ⟨rfl,.inr rfl⟩))
      exact join (z:=2) h.1 h.2 (by decide) four
    · have h := lift_more (j:=j) (x:=8*partner j+5) (.inl rfl)
      exact join (z:=3) h.1 h.2 (by decide) five
    have h := lift_more (j:=j) (x:=8*partner j+7) (.inr rfl)
    exact join (z:=3) h.1 h.2 (by decide) six
  rintro ⟨y,t,res,le,go,bill⟩
  obtain ⟨i,u,parts,odd,cost⟩ := odd_suffix (by decide : 0<48) (by omega : 48≤oddMoves y t)
  rw [parts,Nat.add_comm,Function.iterate_add_apply] at go
  rw [parts,oddMoves_add,cost] at bill
  have paid : oddMoves y i=5 := by omega
  have lo := Alternates.spacing_end odd paid
  have unit : Accept false (y%9) := by
    change y%9%3≠0
    rwa [Nat.mod_mod_of_dvd _ (by decide : 3∣9)]
  by_cases short : u≤114
  · rcases entries odd go cost short with ⟨time,hit⟩|⟨time,hit⟩|⟨time,hit|hit⟩
    · exact .inl (.inl (.inl (.inl (.inl ⟨y,i,unit,by omega,hit,paid⟩))))
    · exact .inl (.inl (.inl (.inl (.inr ⟨y,i,unit,by omega,hit,paid⟩))))
    · exact .inl (.inl (.inl (.inr ⟨y,i,unit,by omega,hit,paid⟩)))
    exact .inl (.inl (.inr ⟨y,i,unit,by omega,hit,paid⟩))
  have endTime : u=115 := by omega
  subst u
  rcases more odd go cost with first|second
  · exact .inl (.inr ⟨y,i,unit,by omega,first,paid⟩)
  exact .inr ⟨y,i,unit,by omega,second,paid⟩

theorem periodic_extra (j : ℕ) : extra (partner j)=extra (partner (j%729)) := by
  have same : j ≡ j%729 [MOD 729] := (Nat.mod_mod _ _).symm
  have corr : partner j ≡ partner (j%729) [MOD 2*3^(5+1)] := by
    have scale := (same.mul_left' (2^66)).add_left 20580775643620311039
    exact scale.of_dvd (Nat.mul_dvd_mul (dvd_pow_self 2 (by decide : 66≠0)) (dvd_refl 729))
  unfold extra
  rw [stable false _ 5 corr,stable false _ 5 ((corr.mul_left 2).add_right 1),
    stable false _ 5 ((corr.mul_left 4).add_right 1),stable false _ 5 ((corr.mul_left 4).add_right 3),
    stable false _ 5 ((corr.mul_left 8).add_right 5),stable false _ 5 ((corr.mul_left 8).add_right 7)]

end CollatzMarks.Mirror.At53
