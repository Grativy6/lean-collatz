import CollatzMarks.ShortReturn.Alert
import CollatzMarks.ShortReturn.Before
import CollatzMarks.ShortReturn.Intervals
import CollatzMarks.Cluster.Early

/-! A common ordinary meeting before an arbitrarily long grouped step. -/
namespace CollatzMarks.ShortReturn
open Cluster Cluster.Repeated Reverse
open private stays stays_ok initial from CollatzMarks.Cluster.Early

def power : Family → ℕ | .small => 25 | .large => 31
def rises : Family → ℕ | .small => 16 | .large => 20
def residue : Family → ℕ | .small => 63605863 | .large => 197164135
def offset : Family → ℕ | .small => 40799736 | .large => 160063812

def start (f : Family) (z : ℕ) := 2^(power f+1)*z+residue f
def param (f : Family) (z : ℕ) := match f with
  | .small => 1062882*z+1007400
  | .large => 86093442*z+3952192
def mate (f : Family) (z : ℕ) := 48*param f z+41
def sample (f : Family) (z : ℕ) := 81*param f z+71

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem rectangle (f : Family) (z : ℕ) :
    ClockGap.Reading false (start f z) (mate f z) (time f) 6 (time f) 6 (2*sample f z) := by
  cases f
  · rw [show 2*sample .small z=172186884*z+163198942 by simp only [sample,param];omega,
        show mate .small z=51018336*z+48355241 by simp only [mate,param];omega]
    exact ClockGap.certify (g:=false) (x:=⟨67108864,63605863⟩) (y:=⟨51018336,48355241⟩)
      (p:=⟨344373768,326397884⟩) (q:=⟨57395628,54399647⟩) (w:=⟨172186884,163198942⟩)
      (i:=39) (j:=5) (a:=40) (b:=6) (by decide +kernel) (by decide +kernel) (by decide) z
  · rw [show 2*sample .large z=13947137604*z+640255246 by simp only [sample,param];omega,
        show mate .large z=4132485216*z+189705257 by simp only [mate,param];omega]
    exact ClockGap.certify (g:=false) (x:=⟨4294967296,197164135⟩) (y:=⟨4132485216,189705257⟩)
      (p:=⟨27894275208,1280510492⟩) (q:=⟨4649045868,213418415⟩) (w:=⟨13947137604,640255246⟩)
      (i:=49) (j:=5) (a:=50) (b:=6) (by decide +kernel) (by decide +kernel) (by decide) z

theorem bounds (f : Family) (z : ℕ) :
    mate f z<start f z ∧ start f z≤sample f z ∧ sample f z%2=1 := by
  cases f <;> norm_num [mate,param,start,sample,power,residue] <;> omega

theorem meeting (f : Family) (z : ℕ) :
    mate f z<start f z ∧ mate f z%12=5 ∧ (collatzStep^[time f]) (start f z)=2*sample f z ∧
      (collatzStep^[6]) (mate f z)=2*sample f z ∧ oddMoves (mate f z) 6=3 ∧
      (collatzStep^[time f+1]) (start f z)=sample f z ∧
      jump (jump (mate f z))=jump (sample f z) := by
  have h := three (param f z)
  have a : (collatzStep^[time f]) (start f z)=2*sample f z := (rectangle f z).pointX
  refine ⟨(bounds f z).1,h.1,a,h.2.1,h.2.2.2.1,?_,h.2.2.2.2⟩
  rw [Function.iterate_succ_apply',a]
  simp [collatzStep]

theorem only (f : Family) (z p t : ℕ) :
    hits (start f z) (sample f z) p t ↔ p=mate f z ∧ t=7 := by
  obtain ⟨lt,hi,odd⟩ := bounds f z
  rw [ShortReturn.exact odd hi]
  unfold optionTwo optionThree sample mate
  unfold mate at lt
  omega

theorem no_dip {f : Family} {z d : ℕ} (h : 2^d ∣ sample f z+1) :
    ∀ i≤time f+1+2*d, start f z≤(collatzStep^[i]) (start f z) := by
  intro i hi
  by_cases low : i≤time f+1
  · exact stays_ok (c:=2^(power f+1)) (d:=residue f) (t:=time f+1)
      (a:=2^(power f+1)) (b:=residue f) (by cases f <;> decide +kernel) z i low
  obtain ⟨u,eq⟩ := h
  rw [←Nat.sub_add_cancel (by omega : time f+1 ≤ i),Function.iterate_add_apply,
    (meeting f z).2.2.2.2.2.1]
  exact le_trans (bounds f z).2.1 (initial eq _ (by omega))

end CollatzMarks.ShortReturn
