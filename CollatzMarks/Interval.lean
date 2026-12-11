import CollatzMarks.Shortcut

/-! Finite Collatz certificates by splitting affine families of positive starts.
The checker uses the ordinary map for its semantics and takes one halving per
shortcut step. Its soundness holds for arbitrary bounds and search budgets. -/

namespace CollatzMarks

namespace Interval

private def Drops (bound x : ℕ) : Prop :=
  ∃ y : ℕ, 0 < y ∧ y < bound ∧ Visits x y

private theorem Drops.prepend {bound x y : ℕ} (h : Visits x y) (g : Drops bound y) : Drops bound x := by
  obtain ⟨z, hpos, hlt, hz⟩ := g
  exact ⟨z, hpos, hlt, h.trans hz⟩

/-- Each 16-bit entry packs the endpoint in its low byte and the slope
in its high byte for a five-shortcut jump. The specification checks every entry. -/
private def jumpCell (r : ℕ) : ℕ :=
  let table := 0xf3f251501b1a1b1a514709081b1609081b141b14030203021b111b110905030251281b0d090409041b0a0301511a03015114090209020902090109011b020100
  (table >>> (16 * r)) % 65536

private theorem jumpCell_spec : ∀ r : Fin 32,
    let p := shortcutProfile 5 r.val
    jumpCell r.val / 256 = 3^p.1 ∧ jumpCell r.val % 256 = p.2 := by decide +kernel

private def jump (x : ℕ) : ℕ :=
  let e := jumpCell (x % 32)
  e / 256 * (x / 32) + e % 256

private theorem visits_jump (x : ℕ) : Visits x (jump x) := by
  have h := jumpCell_spec ⟨x % 32, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have hp := ordinary_profile 5 (x / 32) (x % 32)
  rw [show 2^5 * (x / 32) + x % 32 = x by omega] at hp
  exact ⟨_, hp.trans (by simp only [jump, h.1, h.2])⟩

private def scalarDrop (bound : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (0 < x ∧ x < bound)
  | fuel + 1, x => if 0 < x ∧ x < bound then true else scalarDrop bound fuel (jump x)

private theorem scalarDrop_sound {bound fuel x : ℕ} (h : scalarDrop bound fuel x = true) :
    Drops bound x := by
  induction fuel generalizing x with
  | zero =>
    have hh := of_decide_eq_true h
    exact ⟨x, hh.1, hh.2, 0, rfl⟩
  | succ k ih =>
    simp only [scalarDrop] at h
    split at h
    · next hh => exact ⟨x, hh.1, hh.2, 0, rfl⟩
    · exact (ih h).prepend (visits_jump x)

/-- The starts in a tile are `stride*q + first`; their current ordinary
orbit points are `slope*q + current`. Splitting the parity of `q` keeps
both lines exact. A singleton can use the remaining scalar search budget. -/
private def tile (limit tail : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | depth + 1, stride, first, slope, current =>
    if limit < first then true
    else if 0 < current ∧ current < first ∧ slope ≤ stride then true
    else if limit < first + stride then scalarDrop first tail current
    else
      let oddBase := current + slope
      tile limit tail depth (2 * stride) first (shortcutGain current * slope) (shortcut current) &&
      tile limit tail depth (2 * stride) (first + stride) (shortcutGain oddBase * slope) (shortcut oddBase)

private theorem tile_sound {limit tail depth stride first slope current : ℕ}
    (h : tile limit tail depth stride first slope current = true) (q : ℕ)
    (hn : stride * q + first ≤ limit) : Drops (stride * q + first) (slope * q + current) := by
  induction depth generalizing stride first slope current q with
  | zero => simp [tile] at h
  | succ d ih =>
    simp only [tile] at h
    split at h
    · omega
    split at h
    · next hlow =>
        have hs := Nat.mul_le_mul_right q hlow.2.2
        exact ⟨slope * q + current, by omega, by omega, 0, rfl⟩
    split at h
    · next hlast =>
        have hq : q = 0 := by
          by_contra! hpos
          have hs : stride ≤ stride * q := Nat.le_mul_of_pos_right stride (by omega)
          omega
        subst q
        simpa using scalarDrop_sound h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨p, hp | hp⟩ : ∃ p, q = 2 * p ∨ q = 2 * p + 1 := ⟨q/2, by omega⟩
      · subst q
        rw [show stride * (2 * p) + first = 2 * stride * p + first by ring] at hn ⊢
        rw [show slope * (2 * p) + current = 2 * slope * p + current by ring]
        apply Drops.prepend (visits_shortcut _)
        rw [shortcut_affine]
        exact ih h.1 p hn
      · subst q
        rw [show stride * (2 * p + 1) + first = 2 * stride * p + (first + stride) by ring] at hn ⊢
        rw [show slope * (2 * p + 1) + current = 2 * slope * p + (current + slope) by ring]
        apply Drops.prepend (visits_shortcut _)
        rw [shortcut_affine]
        exact ih h.2 p hn

/-- Check the starts from `max 2 (width*i+1)` through `width*(i+1)`.
Separate blocks can be replayed with bounded kernel memory. -/
def checkBlock (width depth tail i : ℕ) : Bool :=
  let first := max 2 (width * i + 1)
  tile (width * (i+1)) tail depth 1 first 1 first

/-- Strong induction turns the certified descents in consecutive blocks into
ordinary hitting times. Trajectories may leave the verified interval. -/
theorem reaches_one_of_blocks {width count depth tail : ℕ} (hw : 0 < width)
    (checks : ∀ i : Fin count, checkBlock width depth tail i.val = true) :
    ∀ n : ℕ, 0 < n → n ≤ width * count → ReachesOne n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hpos hlim
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    let i := (n-1)/width
    have hi : i < count := by
      apply (Nat.div_lt_iff_lt_mul hw).mpr
      rw [Nat.mul_comm]; omega
    have hsum := Nat.mod_add_div (n-1) width
    have hrem := Nat.mod_lt (n-1) hw
    let first := max 2 (width * i + 1)
    have hf : first ≤ n := by dsimp [first, i]; omega
    have hn : n ≤ width * (i+1) := by dsimp [i]; rw [Nat.mul_succ]; omega
    have he : 1 * (n-first) + first = n := by omega
    obtain ⟨m, hm0, hmn, hv⟩ : Drops n n := by
      have ha : tile (width * (i+1)) tail depth 1 first 1 first = true := checks ⟨i, hi⟩
      have hdrop := tile_sound ha (n-first) (by rwa [he])
      rwa [he] at hdrop
    exact hv.trans (ih m hmn hm0 (hmn.le.trans hlim))

end Interval
end CollatzMarks
