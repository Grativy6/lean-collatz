import CollatzMarks.Mixed.Rows

/-! Price a family of proposals once per list of trit tests. Clocks
and proof words no longer enter after the proposals pass validation.
This file concerns the test results alone. -/
namespace CollatzMarks.Mixed.Sheet

abbrev Tag := ℕ × ℕ
abbrev Key := ℕ × List Tag

def tag : Hint → Tag
  | .affine v => (v.e,v.t)
  | .path v => (v.e,v.t)

def key (w : Block) : Key := (w.cap,w.routes.map tag)
def keys (ws : List Block) := (ws.map key).eraseDups
def keep (w : Block) (t : ℕ) := w.routes.all fun h => !h.accepts t
def reads (p : Tag) (t : ℕ) := t%3^p.1 == p.2
def keepAt (e : Key) (t : ℕ) := e.2.all fun p => !reads p t

def exactPrice (ts : List ℕ) (e : Key) := (ts.filter (keepAt e)).length=e.1

instance (ts : List ℕ) (e : Key) : Decidable (exactPrice ts e) := by
  unfold exactPrice;infer_instance

theorem read (h : Hint) (t : ℕ) : reads (tag h) t=h.accepts t := by
  cases h <;> rfl

theorem restore (w : Block) : keepAt (key w)=keep w := by
  funext t
  simp [keepAt,key,keep,List.all_map,Function.comp_def,read]

variable {ws : List Block} {ts : List ℕ}

theorem exact_of_key (ok : ∀ e ∈ keys ws, exactPrice ts e) :
    ∀ w ∈ ws, (w.left ts).length=w.cap := by
  intro w hw
  have h := ok (key w) (List.mem_eraseDups.mpr (List.mem_map_of_mem hw))
  rw [exactPrice,restore] at h
  exact h

end CollatzMarks.Mixed.Sheet
