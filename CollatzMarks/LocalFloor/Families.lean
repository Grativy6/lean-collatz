import CollatzMarks.LocalFloor.Transfer

/-! Short fixed routes get us either to a smaller checkpoint
or to an entry for the two-length construction. The binary
conditions are independent of the number of factors of three. -/
namespace CollatzMarks.LocalFloor
open Route
variable {n a b r k : ℕ}

private theorem via {x : ℕ} {cs : String} (low : n%a=r)
    (path : walk ⟨a,r⟩ cs.toList=some ⟨b,k⟩)
    (eq : x=b*(n/a)+k) : Meet n x := by
  have h := walk_sound path (n/a)
  change Meet (a*(n/a)+r) (b*(n/a)+k) at h
  rw [←eq,←low,Nat.div_add_mod] at h
  exact h

private theorem immediate {cs : String} (low : n%a=r)
    (path : walk ⟨a,r⟩ cs.toList=some ⟨b,k⟩)
    (pass : b≤a ∧ k<r ∧ b%12=0 ∧ k%12=5) : Return n := by
  have h := smaller_of_walk path pass.1 pass.2.1 pass.2.2.1 pass.2.2.2 (n/a)
  simp only [Line.value,←low,Nat.div_add_mod] at h
  exact h

/-- Routes which are already useful without any extra ternary information. -/
theorem direct (hit : n%4096=337 ∨ n%8192=5881 ∨ n%8192=1785) :
    Return n := by
  rcases hit with m|m|m
  · exact immediate (cs:="FFFFFFFFFFFFOEO") (b:=1944) (k:=161) m (by decide +kernel) (by decide)
  · exact immediate (cs:="FFFFFFFFFFFFFEEO") (b:=1944) (k:=1397) m (by decide +kernel) (by decide)
  exact immediate (cs:="FFFFFFFFFFFFFOOEEEEO") (b:=1152) (k:=245) m (by decide +kernel) (by decide)

theorem four_route (hit : n%512=217 ∨ n%1024=257 ∨ n%4096=3833) :
    Meet n (3*(n+4)-1) := by
  rcases hit with m|m|m
  · exact via (cs:="FFFFFFFFFEEEEOEOOE") (b:=1536) (k:=662) m (by decide +kernel) (by omega)
  · exact via (cs:="FFFFFFFFFFEEEEOEOOOE") (b:=3072) (k:=782) m (by decide +kernel) (by omega)
  exact via (cs:="FFFFFFFFFFFFEEEEOEOOEOOE") (b:=12288) (k:=11510) m
    (by decide +kernel) (by omega)

theorem four (hit : n%512=217 ∨ n%1024=257 ∨ n%4096=3833)
    (trit : n%2187=2183) : Return n := by
  let u := (n+4)/2187
  have src : 3*(n+4)=3^8*u := by unfold u;omega
  exact reduce (r:=7) src (by omega) (by omega) (four_route hit)

theorem five_route (low : n%4096=2385) :
    Meet n (2*n+5-1) :=
  via (cs:="FFFFFFFFFFFFEEOOOOOOEEOOE") (b:=8192) (k:=4774) low (by decide +kernel) (by omega)

theorem five (low : n%4096=2385) (trit : n%2187=1091) : Return n := by
  let u := (2*n+5)/2187
  have src : 2*n+5=3^7*u := by unfold u;omega
  exact reduce (r:=6) src (by omega) (by omega) (five_route low)

def covered (n : ℕ) : Prop :=
  (n%2187=2183 ∧ (n%2048=217 ∨ n%2048=1281 ∨ n%2048=1785)) ∨
  (n%2187=1091 ∧ n%2048=337)

instance : Decidable (covered n) := by unfold covered;infer_instance

theorem smaller (c : covered n) : Return n := by
  rcases c with ⟨t,a|b|e⟩|⟨t,l⟩
  · exact four (.inl (by omega)) t
  · exact four (.inr (.inl (by omega))) t
  · by_cases ok : n%4096=3833
    · exact four (.inr (.inr ok)) t
    exact direct (.inr (by clear t;omega))
  by_cases ok : n%4096=2385
  · exact five ok t
  exact direct (.inl (by clear t;omega))

theorem excludes (c : covered n) : ¬LeastFailingReturn n := by
  obtain ⟨p,lt,rem,meet⟩ := smaller c
  exact fun fail => fail.no_smaller_meeting lt rem meet

end CollatzMarks.LocalFloor
