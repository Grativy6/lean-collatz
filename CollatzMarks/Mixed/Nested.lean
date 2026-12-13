import CollatzMarks.Mixed.Sheet
import CollatzMarks.Mixed.Split

/-! A parent row can answer a conditional question. If exactly one
child is still open, which one is it? A single direction works on
that whole row whenever the sets of trit tests are nested. -/
namespace CollatzMarks.Mixed.Split
open Sheet

structure Row where
  r : ℕ
  low : Block
  high : Block

def table : List ℕ → List Block → List Row
  | r::rs, lo::hi::ws => ⟨r,lo,hi⟩::table rs ws
  | _,_ => []

/-- A hit on tag b implies one on tag a. -/
def covers (a b : Tag) := decide (a.1≤b.1) && reads a b.2

def dominates (a b : Block) :=
  b.routes.all fun y => a.routes.any fun x => covers (tag x) (tag y)

theorem cover_hit {a b : Tag} (h : covers a b=true) {t : ℕ} (hit : reads b t=true) :
    reads a t=true := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq,reads,beq_iff_eq] at *
  rw [←Nat.mod_mod_of_dvd t (pow_dvd_pow 3 h.1),hit,h.2]

/-- If a rules out at least as many tags by inclusion as b, every tag
surviving a survives b. This checks all tags, even outside the grid. -/
theorem nested {a b : Block} (h : dominates a b=true) (t : ℕ)
    (ok : keep a t=true) : keep b t=true := by
  rw [dominates,List.all_eq_true] at h
  simp only [keep,List.all_eq_true,Bool.not_eq_true'] at ok ⊢
  intro y hy
  obtain ⟨x,hx,cover⟩ := List.any_eq_true.mp (h y hy)
  apply Bool.eq_false_iff.mpr
  intro hit
  rw [←read] at hit
  have bad := cover_hit cover hit
  rw [read,ok x hx] at bad
  contradiction

def exception (r : ℕ) := r==20123 || r==76539 || r==236199

/-- The high lift adds an odd power of three after b shortcuts.
Usually the child removed by a one-sided decision has an even output.
The exception list is a proposed correction for b=18. -/
def dropHigh (b r : ℕ) :=
  ((shortcutProfile b r).2%2 == 1) != exception r

def priority (b : ℕ) (row : Row) :=
  if dropHigh b row.r then dominates row.high row.low else dominates row.low row.high

variable {row : Row} {b d inv k : ℕ} {rs : List ℕ} {ws : List Block}

/-- Given a one-sided result, predict the bit removed, with no
dependence on which ternary tag produced that result. -/
theorem direction (h : priority b row=true) (t : ℕ)
    (one : keep row.low t≠keep row.high t) :
    (keep row.low t=dropHigh b row.r) ∧ (keep row.high t=(!dropHigh b row.r)) := by
  unfold priority at h
  cases bit : dropHigh b row.r with
  | false =>
    rw [bit,if_neg (by decide)] at h
    have f := nested h t
    cases a : keep row.low t <;> cases c : keep row.high t <;>
      simp_all
  | true =>
    rw [bit,if_pos rfl] at h
    have f := nested h t
    cases a : keep row.low t <;> cases c : keep row.high t <;>
      simp_all

theorem row_checks (ok : aligned (b+1) d inv (both b rs) ws=true)
    (mem : row ∈ table rs ws) :
    row.low.fits (b+1) d inv row.r=true ∧
    row.high.fits (b+1) d inv (2^b+row.r)=true := by
  induction rs generalizing ws with
  | nil => simp [table] at mem
  | cons r rs ih =>
    match ws with
    | [] => simp [table] at mem
    | [_] => simp [table] at mem
    | l::u::ws =>
      have eq : both b (r::rs)=r::(2^b+r)::both b rs := rfl
      rw [eq,aligned,aligned,Bool.and_eq_true,Bool.and_eq_true] at ok
      rw [table,List.mem_cons] at mem
      rcases mem with rfl|tail
      · exact ⟨ok.1,ok.2.1⟩
      · exact ih ok.2.2 tail

theorem row_survives (bad : IntervalMap.Minimum k) {w : Block}
    (valid : w.fits b d inv (k%2^b)=true) : keep w (k%3^d)=true := by
  rw [Block.fits,List.all_eq_true] at valid
  apply List.all_eq_true.mpr
  intro h mem
  rw [h.misses bad (valid h mem)];rfl

theorem forced_bit (bad : IntervalMap.Minimum k)
    (ok : aligned (b+1) d inv (both b rs) ws=true)
    (mem : row ∈ table rs ws) (h : priority b row=true)
    (known : k%2^b=row.r)
    (affected : keep row.low (k%3^d)≠keep row.high (k%3^d)) :
    k%2^(b+1)=if dropHigh b row.r then row.r else 2^b+row.r := by
  obtain ⟨l,u⟩ := row_checks ok mem
  obtain ⟨dl,du⟩ := direction h _ affected
  have lift := Split.lift (b:=b) (rs:=[row.r]) (k:=k) (by simp [known])
  simp only [both,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.mem_cons,List.not_mem_nil,or_false] at lift
  rcases lift with lo|hi
  · have live := row_survives bad (lo.symm ▸ l : row.low.fits (b+1) d inv (k%2^(b+1))=true)
    rw [←dl,live,if_pos rfl,lo]
  · rw [←hi] at u
    have live := row_survives bad u
    rw [live] at du
    rw [if_neg (by simp_all),hi]

end CollatzMarks.Mixed.Split
