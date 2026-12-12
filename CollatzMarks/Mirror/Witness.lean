import CollatzMarks.Mirror.Sharp

/-! Affine witnesses. The two origins are sampled by the ordinary
clock throughout. A single marked path supplies the cheaper path as
a suffix beginning five steps later. -/
namespace CollatzMarks.Mirror
open ClockCheck Reverse

inductive Domain where
  | full
  | kept

def clock : Domain → ℕ | .full => 154 | .kept => 180
def price : Domain → ℕ | .full => 65 | .kept => 75
def original : Domain → Line
  | .full => ⟨2^27*3^41,3090835092802387538922835047⟩
  | .kept => ⟨2^27*3^51,271809883885237192208694825323623⟩
def marked : Domain → Line
  | .full => ⟨2^90*3,2344851654414114732976548521⟩
  | .kept => ⟨2^106*3,228861197753045889889444897139369⟩
def partner : Domain → Line
  | .full => ⟨2^87*27,2637958111215879074598617087⟩
  | .kept => ⟨2^103*27,257468847472176626125625509281791⟩
def meeting : Domain → Line
  | .full => ⟨2*3^66,39023598548742544589107035789628⟩
  | .kept => ⟨2*3^76,3431758560985116880874794012343935840⟩

private def doubleLine (y : Line) : Line := ⟨2*y.a,2*y.b⟩
private def oddParent (y : Line) : Line := ⟨y.a/3,(y.b-1)/3⟩

private def bill : ℕ → Line → ℕ
  | 0,_ => 0
  | t+1,x => oddUpdate x.b + bill t (Line.step false x)

/-- Reuse the earlier rectangle test to charge odd moves.
Readiness is exactly the parity agreement needed at each step. -/
private theorem billed {x p y : Line} {t a : ℕ} (ok : check false p y t a x=true) (z : ℕ) :
    oddMoves (x.eval z) (t+1)=bill (t+1) x := by
  induction t generalizing a x with
  | zero =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have ready : Line.ready false x := ok.1.1
    have e := dvd_mul_of_dvd_left (show 2∣x.a from ready) z
    have eq : x.eval z%2=x.b%2 := by unfold Line.eval;omega
    simp [bill,oddMoves,oddUpdate,eq]
  | succ t ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have e := dvd_mul_of_dvd_left (show 2∣x.a from ok.1.1) z
    have eq : x.eval z%2=x.b%2 := by unfold Line.eval;omega
    have step : collatzStep (x.eval z)=(Line.step false x).eval z := (Line.times ok.1.1 z).1
    rw [bill,Nat.add_comm (t+1) 1,oddMoves_add,Function.iterate_one,step,ih ok.2.2]
    simp [oddMoves,oddUpdate,eq]

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem left (f : Domain) :
    check false (oddParent (meeting f)) (meeting f) 50 51 (original f)=true := by
  cases f <;> decide +kernel

private theorem right (f : Domain) :
    check false (doubleLine (meeting f)) (meeting f) (clock f-1) (clock f) (marked f)=true := by
  cases f <;> decide +kernel

theorem witnessed (f : Domain) (z : ℕ) :
    fresh ((original f).eval z) ((marked f).eval z) 51 (clock f) ∧
    (collatzStep^[51]) ((original f).eval z)=(meeting f).eval z ∧
    oddMoves ((marked f).eval z) (clock f)=price f := by
  have h := ClockGap.certify (left f) (right f) (by cases f <;> decide +kernel) z
  have count := billed (right f) z
  have billEq : bill (clock f-1+1) (marked f)=price f := by cases f <;> decide +kernel
  have e : clock f-1+1=clock f := by cases f <;> decide
  rw [billEq,e] at count
  rw [e] at h
  refine ⟨⟨h.pointX.trans h.pointY.symm,?_⟩,h.pointX,count⟩
  intro a lt b le eq
  exact lt.ne ((h.unique a lt.le b le).mp eq).1

theorem link (f : Domain) (z : ℕ) :
    (collatzStep^[5]) ((marked f).eval z)=(partner f).eval z ∧
    oddMoves ((marked f).eval z) 5=2 := by
  have h : check false (doubleLine (partner f)) (partner f) 4 5 (marked f)=true :=
    by cases f <;> decide +kernel
  have e : bill 5 (marked f)=2 := by cases f <;> decide +kernel
  exact ⟨(sound h z).2.1,(billed h z).trans e⟩

theorem shorter (f : Domain) (z : ℕ) :
    fresh ((original f).eval z) ((partner f).eval z) 51 (clock f-5) ∧
    oddMoves ((partner f).eval z) (clock f-5)=price f-2 := by
  obtain ⟨⟨hit,none⟩,_,ct⟩ := witnessed f z
  obtain ⟨join,paid⟩ := link f z
  have e : clock f=5+(clock f-5) := by cases f <;> decide
  rw [e,Nat.add_comm,Function.iterate_add_apply,join] at hit
  rw [e,oddMoves_add,paid,join] at ct
  refine ⟨⟨hit,?_⟩,by omega⟩
  intro a lt b le
  rw [←join,←Function.iterate_add_apply]
  exact none a lt (b+5) (by omega)

end CollatzMarks.Mirror
