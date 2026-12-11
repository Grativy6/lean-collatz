import CollatzMarks.Shortcut

/-! Replay forward and inverse shortcut moves on whole arithmetic progressions.
An accepted route gives each member a smaller checkpoint with the same eventual tail. -/

namespace CollatzMarks

theorem Meet.trans {x y z : ℕ} (h : Meet x y) (g : Meet y z) : Meet x z := by
  obtain ⟨i, j, hxy⟩ := h
  obtain ⟨k, l, hyz⟩ := g
  refine ⟨k + i, j + l, ?_⟩
  calc
    (collatzStep^[k+i]) x = (collatzStep^[k]) ((collatzStep^[j]) y) := by rw [Function.iterate_add_apply, hxy]
    _ = (collatzStep^[j]) ((collatzStep^[k]) y) := by
      rw [← Function.iterate_add_apply, Nat.add_comm k j, Function.iterate_add_apply]
    _ = (collatzStep^[j+l]) z := by rw [hyz, Function.iterate_add_apply]

theorem Meet.symm {x y : ℕ} (h : Meet x y) : Meet y x := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,i,e.symm⟩

namespace Route

structure Line where
  stride : ℕ
  start : ℕ
deriving DecidableEq, Repr

def Line.value (l : Line) (q : ℕ) : ℕ := l.stride * q + l.start

inductive Move | forward | evenParent | oddParent
deriving DecidableEq

def readMove : Char → Option Move
  | 'F' => some .forward
  | 'E' => some .evenParent
  | 'O' => some .oddParent
  | _ => none

/-- F takes one shortcut. E takes its even preimage. O takes its odd
preimage when the whole line is two modulo three. -/
def advance (l : Line) : Move → Option Line
  | .forward => if l.stride % 2 = 0 then
      some ⟨shortcutGain l.start * (l.stride / 2), shortcut l.start⟩ else none
  | .evenParent => some ⟨2 * l.stride, 2 * l.start⟩
  | .oddParent => if l.stride % 3 = 0 ∧ l.start % 3 = 2 then
      some ⟨2 * (l.stride / 3), 2 * (l.start / 3) + 1⟩ else none

theorem advance_sound {l m : Line} {move : Move} (h : advance l move = some m) (q : ℕ) :
    Meet (l.value q) (m.value q) := by
  cases move with
  | forward =>
    simp only [advance] at h
    split at h
    · next he =>
      cases h
      obtain ⟨i, hi⟩ := visits_shortcut (l.value q)
      refine ⟨i, 0, hi.trans ?_⟩
      change shortcut (l.stride * q + l.start) = shortcutGain l.start * (l.stride / 2) * q + shortcut l.start
      conv_lhs => rw [show l.stride = 2 * (l.stride / 2) by omega]
      exact shortcut_affine _ _ _
    · contradiction
  | evenParent =>
    cases h
    refine ⟨0, 1, ?_⟩
    change l.value q = collatzStep (2 * l.stride * q + 2 * l.start)
    rw [show 2 * l.stride * q + 2 * l.start = 2 * l.value q by unfold Line.value; ring]
    simp [collatzStep]
  | oddParent =>
    simp only [advance] at h
    split at h
    · next hok =>
      cases h
      let p := 2 * (l.stride / 3) * q + (2 * (l.start / 3) + 1)
      obtain ⟨i, hi⟩ := visits_shortcut p
      refine ⟨0, i, (hi.trans ?_).symm⟩
      change shortcut p = l.stride * q + l.start
      have hs : l.stride = 3 * (l.stride / 3) := by omega
      have hb : l.start = 3 * (l.start / 3) + 2 := by omega
      conv_rhs => rw [hs, hb, Nat.mul_assoc]
      dsimp [p]
      rw [shortcut_affine]
      have ho : (2 * (l.start / 3) + 1) % 2 ≠ 0 := by omega
      simp only [shortcutGain, shortcut, if_neg ho, Nat.mul_assoc]
      omega
    · contradiction

def walk (l : Line) : List Char → Option Line
  | [] => some l
  | c :: cs => do
    let move ← readMove c
    let next ← advance l move
    walk next cs

theorem walk_sound {l m : Line} {cs : List Char} (h : walk l cs = some m) (q : ℕ) :
    Meet (l.value q) (m.value q) := by
  induction cs generalizing l with
  | nil =>
    cases h
    exact ⟨0,0,rfl⟩
  | cons c cs ih =>
    cases hc : readMove c with
    | none => simp [walk, hc] at h
    | some op =>
      cases hn : advance l op with
      | none => simp [walk, hc, hn] at h
      | some line =>
        have he : walk line cs = some m := by simpa [walk, hc, hn] using h
        exact (advance_sound hn q).trans (ih he)

/-- A source address modulo two coprime factors and an explicit route to a smaller checkpoint. -/
structure Family where
  binary : ℕ
  ternary : ℕ
  residue : ℕ
  moves : String
deriving Repr

def Family.modulus (f : Family) : ℕ := f.binary * f.ternary

def Family.destination (f : Family) : Option Line := walk ⟨f.modulus, f.residue⟩ f.moves.toList

def Family.valid (f : Family) : Prop :=
  f.binary ∣ 2048 ∧ f.ternary ∣ 2187 ∧ Nat.Coprime f.binary f.ternary ∧ f.residue < f.modulus ∧
  match f.destination with
  | none => False
  | some d => d.stride ≤ f.modulus ∧ d.start < f.residue ∧ d.stride % 12 = 0 ∧ d.start % 12 = 5

instance (f : Family) : Decidable f.valid := by
  unfold Family.valid
  cases f.destination <;> infer_instance

/-- A verified affine walk into a smaller checkpoint works at every index. -/
theorem smaller_of_walk {l d : Line} {cs : List Char} (route : walk l cs = some d)
    (hscale : d.stride ≤ l.stride) (hbase : d.start < l.start)
    (hd : d.stride % 12 = 0) (hb : d.start % 12 = 5) (q : ℕ) :
    ∃ p < l.value q, p % 12 = 5 ∧ Meet (l.value q) p := by
  have hm := walk_sound route q
  have hmul := Nat.mul_le_mul_right q hscale
  exact ⟨d.value q, by change d.stride*q+d.start < l.stride*q+l.start; omega,
    by simp [Line.value, Nat.add_mod, Nat.mul_mod, hd, hb], hm⟩

theorem Family.smaller_checkpoint {f : Family} (h : f.valid) (q : ℕ) :
    let n := f.modulus * q + f.residue
    ∃ p < n, p % 12 = 5 ∧ Meet n p := by
  obtain ⟨_, _, _, _, hs⟩ := h
  cases he : f.destination with
  | none => rw [he] at hs; exact hs.elim
  | some d =>
    rw [he] at hs
    obtain ⟨hscale, hbase, hd, hb⟩ := hs
    exact smaller_of_walk (show walk ⟨f.modulus, f.residue⟩ f.moves.toList = some d from he)
      hscale hbase hd hb q

/-- A matching residue in each coordinate identifies the same source family. -/
theorem Family.excludes {f : Family} (h : f.valid) {n : ℕ}
    (hb : n % 2048 % f.binary = f.residue % f.binary)
    (ht : n % 2187 % f.ternary = f.residue % f.ternary) : ¬LeastFailingReturn n := by
  intro hf
  rw [Nat.mod_mod_of_dvd _ h.1] at hb
  rw [Nat.mod_mod_of_dvd _ h.2.1] at ht
  have hm : n ≡ f.residue [MOD f.modulus] :=
    (Nat.modEq_and_modEq_iff_modEq_mul h.2.2.1).mp ⟨hb, ht⟩
  have hr := Nat.mod_eq_of_lt h.2.2.2.1
  have ha : n % f.modulus = f.residue := (show n % f.modulus = f.residue % f.modulus from hm).trans hr
  have he : f.modulus * (n / f.modulus) + f.residue = n := by
    have hdiv := Nat.mod_add_div n f.modulus
    omega
  obtain ⟨p,hp,h5,hmeet⟩ := f.smaller_checkpoint h (n / f.modulus)
  exact hf.no_smaller_meeting (he ▸ hp) h5 (he ▸ hmeet)

end Route
end CollatzMarks
