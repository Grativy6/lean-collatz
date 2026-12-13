import CollatzMarks.FirstCheckpoint.Walk

/-! Split only the remaining trits of an incoming branch. The
returned residues are obligations. A separate witness is needed
before any one of them can be called a hit. -/
namespace CollatzMarks.FirstCheckpoint
open AfterTurn Route

def origin (q : ℕ) := 4*3^7*q+7

def search (test : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ
  | 0,s,r => if test s r then [] else [0]
  | d+1,s,r =>
    if test s r then [] else
    (List.range 3).flatMap fun a =>
      (search test d (s*3) (r+s*a)).map fun t => 3*t+a

theorem survive {test : ℕ → ℕ → Bool} {P : ℕ → Prop}
    (ok : ∀ s r, test s r=true → ∀ t, P (r+s*t))
    {s r q : ℕ} (miss : ¬P (r+s*q)) (d : ℕ) :
    q%3^d∈search test d s r := by
  induction d generalizing s r q with
  | zero =>
    have no : test s r≠true := fun yes => miss (ok s r yes q)
    simp [search,no,Nat.mod_one]
  | succ d ih =>
    have no : test s r≠true := fun yes => miss (ok s r yes q)
    rw [search,if_neg no,List.mem_flatMap]
    refine ⟨q%3,List.mem_range.mpr (Nat.mod_lt _ (by decide)),List.mem_map.mpr
      ⟨q/3%3^d,ih ?_,?_⟩⟩
    · have eq : r+s*(q%3)+s*3*(q/3)=r+s*q := by
        rw [Nat.add_assoc,Nat.mul_assoc s 3,←Nat.mul_add,Nat.mod_add_div]
      rwa [eq]
    rw [pow_succ',←Nat.mod_mul_right_div_self,
      show q%3=q%(3*3^d)%3 by rw [Nat.mod_mod_of_dvd _ (dvd_mul_right ..)]]
    exact Nat.div_add_mod ..

def marked (T h s r : ℕ) :=
  let n : Line := ⟨4*3^7*s,origin r⟩
  pass true n (bound n) T h

def plain (T h s r : ℕ) :=
  let n : Line := ⟨4*3^7*s,origin r⟩
  pass false n n T h

theorem places_marked {T h q : ℕ} (miss : ¬MarkedClear (origin q) T (h+4)) (d : ℕ) :
    q%3^d ∈ search (marked T h) d 1 0 := by
  apply survive (P:=fun t => MarkedClear (origin t) T (h+4)) _ (by simpa using miss)
  intro s r yes t
  let n : Line := ⟨4*3^7*s,origin r⟩
  have eq : origin (r+s*t)=n.value t := by unfold n Line.value origin;dsimp;ring
  rw [eq]
  exact checkpoint (by norm_num [n,origin];omega) (by norm_num [n];omega) yes t

theorem places_plain {T h q : ℕ} (miss : ¬Clear (origin q) T (h+1)) (d : ℕ) :
    q%3^d ∈ search (plain T h) d 1 0 := by
  apply survive (P:=fun t => Clear (origin t) T (h+1)) _ (by simpa using miss)
  intro s r yes t
  have eq : origin (r+s*t)=(Line.mk (4*3^7*s) (origin r)).value t := by
    unfold Line.value origin;dsimp;ring
  rw [eq]
  exact ordinary yes t

end CollatzMarks.FirstCheckpoint
