import CollatzMarks.Seventh.Table

/-! Subtract the earlier tree before counting, so previously checked
columns can be reused without charging a second visit. -/
namespace CollatzMarks.Seventh
open Finset Across LocalFloor MovingCut

def invert : Tree → Tree
  | .none => .all
  | .all => .none
  | .node a b c => .node (invert a) (invert b) (invert c)

def subtract : Tree → Tree → Tree
  | .none,_ => .none
  | .all,t => invert t
  | .node a b c,t => .node (subtract a (t.next 0)) (subtract b (t.next 1)) (subtract c (t.next 2))

theorem opposite (t : Tree) (q : ℕ) : (invert t).read q = !t.read q := by
  induction t generalizing q with
  | none | all => rfl
  | node a b c ha hb hc =>
    simp only [invert,Tree.read]
    split_ifs <;> first | exact ha _ | exact hb _ | exact hc _

theorem difference (t w : Tree) (q : ℕ) :
    (subtract t w).read q = (t.read q && !w.read q) := by
  induction t generalizing q w with
  | none => rfl
  | all => simpa only [subtract,Tree.read,Bool.true_and] using opposite w q
  | node a b c ha hb hc =>
    have back (j : ℕ) (lo : j<3) (digit : q%3=j) :
        (w.next j).read (q/3)=w.read q := by
      rw [Tree.next_read w lo,←digit,Nat.mod_add_div]
    rw [subtract,Tree.read,Tree.read]
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
    · simp [h,ha,back 0 (by decide) h]
    · simp [h,hb,back 1 (by decide) h]
    simp [h,hc,back 2 (by decide) h]

def delta (k : Arm) := subtract (extra k) (earlier k)

theorem plus (k : Arm) (q : ℕ) :
    ((seen k).read q).toNat =
      ((earlier k).read q).toNat + ((delta k).read q).toNat := by
  rw [delta,difference,seen,Tree.both]
  cases (earlier k).read q <;> cases (extra k).read q <;> rfl

theorem extra_period {x y : ℕ} (k : Arm) (same : x ≡ y [MOD 3^12]) :
    (extra k).read x=(extra k).read y := by
  cases k <;> simp only [extra,one,other,narrow,Fifth.extra5,Fifth.extra6,
    branches,Tree.both,period (by decide : 0+12=12) same,Tree.read]

theorem stored {n : ℕ} (mark : n%12=5) :
    (seen (arm n)).read (Fifth.word (label n)) = (seen (arm n)).read (n/12) := by
  rw [Fifth.word_label mark,seen,Tree.both,Tree.both]
  have same : Fifth.code n ≡ n/12 [MOD 3^12] := Nat.mod_mod ..
  rw [extra_period _ same]
  cases arm n <;> simp only [earlier,Fourth.periodic same,both_period same]

def cell (p : Label × ℕ) := (seen (arm p.1.1)).read (Fifth.word p)

theorem storedArm (n : ℕ) : arm (n%2048) = arm n := by
  simp only [arm,Nat.mod_mod,Nat.mod_mod_of_dvd n (by decide : 32 ∣ 2048),
    Nat.mod_mod_of_dvd n (by decide : 128 ∣ 2048),Nat.mod_mod_of_dvd n (by decide : 16 ∣ 2048)]

theorem correct {n : ℕ} (ok : key n ∈ live) : cell (label n)=true ↔ By n 7 := by
  have mark := marked ok
  have eq : 5+12*(n/12)=n := by omega
  have proof := table (q:=n/12) (by rwa [eq])
  rw [eq] at proof
  change (seen (arm (n%2048))).read (Fifth.word (label n))=true ↔ _
  rw [storedArm,stored mark,proof]

end CollatzMarks.Seventh
