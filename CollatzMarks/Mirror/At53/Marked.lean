import CollatzMarks.Mirror.At53.Bounds


/-! Four small prefix tests, one for each possible entry. -/
namespace CollatzMarks.Mirror.At53
open Reverse Seventeen

def check (e q : ℕ) :=
  let f := 2*e+spare e
  test true f e q || test true (f-1) e (2*q+1) ||
    test true (f-2) e (4*q+1) || test true (f-2) e (4*q+3)

private theorem glue {e j y z : ℕ} (pos : 1≤e)
    (route : entry j (112+z) y) (le : z≤2)
    (lead : Pre true (2*e+spare e-z) e y) : Route j e := by
  obtain ⟨x,i,res,limit,go,ct⟩ := lead
  obtain ⟨endAt,price⟩ := lift_entry route
  refine ⟨x,i+(112+z),res,by omega,?_,?_⟩
  · rw [Nat.add_comm,Function.iterate_add_apply,go,endAt]
  rw [oddMoves_add,go,ct,price,Nat.add_comm]

theorem check_iff {e j : ℕ} (pos : 1≤e) (cap : e≤4) :
    check e (partner j)=true ↔ Route j e := by
  simp only [check,Bool.or_eq_true,correct]
  constructor
  · rintro (((one|two)|three)|four)
    · exact glue (z:=0) pos (.inl ⟨rfl,rfl⟩) (by decide) one
    · exact glue (z:=1) pos (.inr (.inl ⟨rfl,rfl⟩)) (by decide) two
    · exact glue (z:=2) pos (.inr (.inr ⟨rfl,.inl rfl⟩)) (by decide) three
    exact glue (z:=2) pos (.inr (.inr ⟨rfl,.inr rfl⟩)) (by decide) four
  rintro ⟨y,t,res,le,go,bill⟩
  obtain ⟨i,u,parts,odd,cost⟩ := odd_suffix (by decide : 0<48) (by omega : 48≤oddMoves y t)
  rw [parts,Nat.add_comm,Function.iterate_add_apply] at go
  rw [parts,oddMoves_add,cost] at bill
  have paid : oddMoves y i=e := by omega
  have lo := Alternates.spacing_end odd paid
  have enough : u≤114 := by unfold spare at le;omega
  rcases entries odd go cost enough with ⟨time,hit⟩|⟨time,hit⟩|⟨time,hit|hit⟩
  · exact .inl (.inl (.inl ⟨y,i,res,by omega,hit,paid⟩))
  · exact .inl (.inl (.inr ⟨y,i,res,by omega,hit,paid⟩))
  · exact .inl (.inr ⟨y,i,res,by omega,hit,paid⟩)
  exact .inr ⟨y,i,res,by omega,hit,paid⟩

def row (j : ℕ) := check 1 (partner j) || check 2 (partner j) ||
  check 3 (partner j) || check 4 (partner j)

theorem row_iff (j : ℕ) : row j=true ↔ AtMost true 17 (source j) 53 := by
  simp only [row,Bool.or_eq_true,check_iff (by decide : 1≤1) (by decide),check_iff (by decide : 1≤2) (by decide),
    check_iff (by decide : 1≤3) (by decide),check_iff (by decide : 1≤4) (by decide)]
  constructor
  · rintro (((h|h)|h)|h) <;> exact (from_route (by decide) (by decide) h).mono (by decide)
  intro ok
  obtain ⟨e,low,high,route⟩ := to_route le_rfl ok
  have cap : e≤4 := by omega
  interval_cases e
  · exact .inl (.inl (.inl route))
  · exact .inl (.inl (.inr route))
  · exact .inl (.inr route)
  exact .inr route

private theorem same_check {e j k : ℕ} (le : e≤4)
    (same : j ≡ k [MOD 729]) : check e (partner j)=check e (partner k) := by
  have corr : partner j ≡ partner k [MOD 2*3^(e+2)] := by
    have scale := (same.mul_left' (2^66)).add_left 20580775643620311039
    exact scale.of_dvd (Nat.mul_dvd_mul (dvd_pow_self 2 (by decide : 66 ≠ 0))
      (pow_dvd_pow 3 (by omega : e+2≤6)))
  unfold check
  dsimp only
  rw [stable true _ e corr,stable true _ e ((corr.mul_left 2).add_right 1),
    stable true _ e ((corr.mul_left 4).add_right 1),stable true _ e ((corr.mul_left 4).add_right 3)]

theorem periodic (j : ℕ) : row j=row (j%729) := by
  have same : j ≡ j%729 [MOD 729] := (Nat.mod_mod _ _).symm
  unfold row
  rw [same_check (by decide : 1≤4) same,same_check (by decide : 2≤4) same,
    same_check (by decide : 3≤4) same,same_check (by decide : 4≤4) same]

end CollatzMarks.Mirror.At53
