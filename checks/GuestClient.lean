import CollatzMarks.FourGuests.Minimum

/-! A client that also handles the case where one spare odd step
already admits a visitor at tick zero. -/
namespace GuestClient
open CollatzMarks FourGuests Beyond Reverse
open private one from CollatzMarks.FourGuests.Extra
variable {n k u v p t a d : ℕ}

def present (n d i p t a : ℕ) :=
  0<p ∧ p<n ∧ (collatzStep^[t]) p=(collatzStep^[i]) n ∧
    oddMoves p t=a ∧ a≤oddMoves n i+d

theorem instant (c : Row n k u v) (trit : n%3=2) :
    present n 1 0 p t a ↔ (p,t,a)=((2*n-1)/3,2,1) := by
  have big := c.large.1
  have par := MinusFive.startOdd (by have := c.big;omega) c.source
  rw [present,Function.iterate_zero_apply,oddMoves,zero_add]
  constructor
  · rintro ⟨_,low,go,paid,price⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by
      intro h;rw [h,Function.iterate_zero_apply] at go;omega)
    change oddMoves p (j+1)=a at paid
    obtain ⟨prev,fee⟩ := Spare.previous par go
    have bound := (one (by omega : oddMoves p j≤1)).2
    have jval : j=1 := by omega
    subst j
    rw [Function.iterate_one,collatzStep] at prev
    split at prev
    · omega
    rename_i h
    rw [Nat.even_iff] at h
    rw [oddMoves,oddUpdate,Function.iterate_zero_apply,if_neg h,oddMoves] at fee
    exact Prod.ext (by change p=(2*n-1)/3;omega) (Prod.ext rfl (by change a=1;omega))
  simp only [Prod.mk.injEq]
  rintro ⟨eq,rfl,rfl⟩
  have step : collatzStep p=2*n := by
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)];omega
  refine ⟨by omega,by omega,?_,?_,le_rfl⟩
  · change collatzStep (collatzStep p)=n
    rw [step];simp [collatzStep]
  simp [oddMoves,oddUpdate,show p%2≠0 by omega,step]

def exactReport (n d tick : ℕ) (xs : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ i, Clear n d i ↔ i<tick) ∧ (xs.map Prod.fst).Nodup ∧
  ∀ p t a, present n d tick p t a ↔ (p,t,a)∈xs

theorem late (c : Row n k u v) (lim : d≤1) (tag : n%3^d≤1) :
    exactReport n d (5*k+4) (allVisits n k v d) :=
  ⟨c.first tag,c.nodup d,fun _ _ _ => c.all lim tag⟩

theorem early (c : Row n k u v) (tag : n%3=2) :
    exactReport n 1 0 [((2*n-1)/3,2,1)] := by
  refine ⟨?_,by simp,?_⟩
  · intro i
    exact iff_of_false (fun clear => c.early tag le_rfl (clear.earlier (Nat.zero_le _))) (by omega)
  intro p t a
  rw [List.mem_singleton,instant c tag]

theorem example18 :
    exactReport 270215977642229755 1 94
      (roster 270215977642229755 18 1) ∧ (roster 270215977642229755 18 1).length=5 := by
  obtain ⟨v,c⟩ := row (n:=270215977642229755) (k:=18) (u:=15) (by decide) (by decide) (by decide)
  have cert := late c (d:=1) le_rfl (by decide)
  rw [allVisits,quick] at cert
  exact ⟨by simpa using cert,by decide⟩

#print axioms CollatzMarks.FourGuests.Row.excluded
#print axioms CollatzMarks.FourGuests.delayed
#print axioms CollatzMarks.FourGuests.no_binary_count
#print axioms GuestClient.late
#print axioms GuestClient.early

end GuestClient
