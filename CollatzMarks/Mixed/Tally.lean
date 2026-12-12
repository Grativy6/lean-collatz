import CollatzMarks.Mixed.Nested

/-! Count actual decisions by the two children. Once one blocking
test covers the other, the joint survivor count is the smaller price.
The difference is exactly the cost of the partial rows. -/
namespace CollatzMarks.Mixed.Split
open Sheet

structure Counts where
  openBoth : ℕ
  lowHit : ℕ
  highHit : ℕ
  reversed : ℕ
deriving DecidableEq, Repr

def together (ts : List ℕ) (a b : Block) :=
  (ts.filter fun t => keep a t && keep b t).length
def only (ts : List ℕ) (a b : Block) :=
  (ts.filter fun t => !keep a t && keep b t).length

def make (r n l h : ℕ) : Counts :=
  ⟨n,l,h,if exception r then l+h else 0⟩

def observe (ts : List ℕ) (e : Row) : Counts :=
  make e.r (together ts e.low e.high) (only ts e.low e.high) (only ts e.high e.low)

def charge (e : Row) : Counts :=
  let n := min e.low.cap e.high.cap
  make e.r n (e.high.cap-n) (e.low.cap-n)

def totals (cost : Row → Counts) : List Row → Counts
  | [] => ⟨0,0,0,0⟩
  | e::es =>
    let a := cost e
    let b := totals cost es
    ⟨a.openBoth+b.openBoth,a.lowHit+b.lowHit,a.highHit+b.highHit,a.reversed+b.reversed⟩

variable {rs : List ℕ} {ws : List Block} {ts : List ℕ} {e : Row} {b : ℕ}

theorem partition (ts : List ℕ) (a b : Block) :
    (b.left ts).length=together ts a b+only ts a b := by
  have h := List.length_eq_length_filter_add (l:=ts.filter (keep b)) (keep a)
  rw [List.filter_filter,List.filter_filter] at h
  exact h

theorem swap (ts : List ℕ) (a b : Block) :
    together ts a b=together ts b a := by
  unfold together
  simp only [Bool.and_comm]

theorem subcount {a b : Block} (ts : List ℕ) (h : dominates a b=true) :
    together ts a b=(a.left ts).length := by
  have q : (fun t => keep a t && keep b t)=keep a := by
    funext t
    cases bit : keep a t with
    | true => simp [nested h t bit]
    | false => simp
  unfold together
  rw [q];rfl

theorem exact_row (orient : priority b e=true)
    (lo : (e.low.left ts).length=e.low.cap)
    (hi : (e.high.left ts).length=e.high.cap) :
    observe ts e=charge e := by
  have l := partition ts e.high e.low
  have h := partition ts e.low e.high
  rw [swap,lo] at l
  rw [hi] at h
  have eq : together ts e.low e.high=min e.low.cap e.high.cap := by
    unfold priority at orient
    split at orient
    · have := (swap ts e.low e.high).trans ((subcount ts orient).trans hi)
      omega
    · have := (subcount ts orient).trans lo
      omega
  unfold observe charge
  dsimp only
  rw [←eq,show e.high.cap-together ts e.low e.high=only ts e.low e.high by omega,
    show e.low.cap-together ts e.low e.high=only ts e.high e.low by omega]

theorem count_decisions
    (orientation : ∀ e ∈ table rs ws, priority b e=true)
    (prices : ∀ w ∈ ws, (w.left ts).length=w.cap) :
    totals (observe ts) (table rs ws) = totals charge (table rs ws) := by
  induction rs generalizing ws with
  | nil => rfl
  | cons r rs ih =>
    match ws with
    | [] => rfl
    | [_] => rfl
    | l::h::ws =>
      rw [table] at orientation ⊢
      have first := exact_row (orientation _ List.mem_cons_self)
        (prices l List.mem_cons_self) (prices h (by simp))
      have more := ih (ws:=ws) (fun e he => orientation e (List.mem_cons_of_mem _ he))
        (fun w hw => prices w (by simp [hw]))
      simp only [totals,first,more]

end CollatzMarks.Mixed.Split
