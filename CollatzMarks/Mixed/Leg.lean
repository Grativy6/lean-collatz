import CollatzMarks.Mixed.Once

/-! Write each uniform meeting as a run of U letters, then a string
of E and O letters. A run of n forward shortcuts spends n powers
of two from the stride of its starting line. -/
namespace CollatzMarks.Uniform
open Mixed

def travel (k : Ray) : Ray → List Char → Option Ray
  | x, [] => some x
  | x, c::cs => (move k x c).bind (fun y => travel k y cs)

def Leads (k x y : Ray) (w : List Char) := travel k x w=some y
def Reverse (w : List Char) := ∀ c ∈ w, c='E' ∨ c='O'
def Leg (k x y : Ray) (w : List Char) :=
  Leads k x y w ∧ Link x y ∧ ∃ i b, w=List.replicate i 'U' ++ b ∧ Reverse b ∧
    2^i∣x.a ∧ 2^b.length∣y.a

variable {k x y z : Ray} {w v : List Char} {i : ℕ} {c : Char}

theorem Leads.nil (k x : Ray) : Leads k x x [] := rfl

theorem Leads.letter (h : move k x c=some y) : Leads k x y [c] := by
  simp [Leads,travel,h]

theorem Leads.append (a : Leads k x y w) (b : Leads k y z v) : Leads k x z (w++v) := by
  induction w generalizing x with
  | nil => cases Option.some.inj a; exact b
  | cons c w ih =>
    simp only [Leads,List.cons_append,travel] at a ⊢
    cases h : move k x c with
    | none => simp [h] at a
    | some m => rw [h] at a;exact ih a

theorem Leads.use (a : Leads k x y w) (v : List Char) : follows k x (w++v)=follows k y v := by
  induction w generalizing x with
  | nil => cases Option.some.inj a; rfl
  | cons c w ih =>
    rw [List.cons_append,follows]
    unfold Leads at a
    rw [travel] at a
    cases h : move k x c with
    | none => simp [h] at a
    | some m => rw [h] at a;exact ih a

theorem Edge.positive (h : Edge x y) : 0<x.a ↔ 0<y.a := by
  cases h <;> simp [odd,even,sw]

theorem positive_up (h : Up x y) : 0<x.a ↔ 0<y.a := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ e ih => exact ih.trans e.positive

theorem Link.positive (h : Link x y) : 0<x.a ↔ 0<y.a := by
  obtain ⟨_,a,b⟩ := h
  exact (positive_up a).trans (positive_up b).symm

theorem strip (h : 2^i∣(sw x).a) : 2^i∣x.a :=
  ((by decide : Nat.Coprime 2 3).pow_left _).dvd_of_dvd_mul_left h

theorem Edge.spend (h : Edge x y) (d : 2^i∣y.a) : 2^(i+1)∣x.a := by
  rw [pow_succ']
  cases h with
  | halve p => exact Nat.mul_dvd_mul_left _ d
  | turn p => exact Nat.mul_dvd_mul_left _ (strip d)

theorem letters (k : Ray) (h : Up x y) :
    ∃ n, ∃ b : List Char, 2^n∣x.a ∧ b.length=n ∧ Reverse b ∧
      Leads k x y (List.replicate n 'U') ∧ Leads k y x b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0,[],by simp,rfl,by simp [Reverse],.nil k _,.nil k _⟩
  | head e _ ih =>
    obtain ⟨n,b,d,count,alphabet,upwards,downwards⟩ := ih
    obtain ⟨c,valid,back⟩ := e.inverse k
    refine ⟨n+1,b++[c],e.spend d,by simp [count],?_,?_,downwards.append (.letter back)⟩
    · intro j hit
      simp only [List.mem_append,List.mem_singleton] at hit
      rcases hit with hit | rfl
      · exact alphabet j hit
      · exact valid
    · rw [List.replicate_succ]
      exact (Leads.letter (e.forward k)).append upwards

theorem Link.write (k : Ray) (h : Link x y) : ∃ w, Leg k x y w := by
  obtain ⟨z,a,b⟩ := h
  obtain ⟨i,_,dx,_,_,go,_⟩ := letters k a
  obtain ⟨j,r,dy,len,alphabet,_,ret⟩ := letters k b
  exact ⟨_,go.append ret,⟨z,a,b⟩,i,r,rfl,alphabet,dx,by rwa [len]⟩

theorem Leg.plain (h : Leg k x y w) : w.count 'T'=0 := by
  obtain ⟨_,_,n,b,rfl,ok,_⟩ := h
  rw [List.count_eq_zero]
  simp only [List.mem_append,List.mem_replicate]
  rintro (⟨_,bad⟩|bad)
  · contradiction
  rcases ok _ bad with eq|eq <;> contradiction

end CollatzMarks.Uniform
