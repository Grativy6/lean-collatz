import CollatzMarks.Neighbor.Floor
import CollatzMarks.RouteData

/-! A finite witness for a meeting even when the time spent at
the fork has no prescribed bound. The two arms can use different
words. Both are measured against the same original checkpoint. -/
namespace CollatzMarks.Neighbor
open Route

def low (x : Line) : Line := ⟨x.stride/2,x.start/2⟩
def high (x : Line) : Line := ⟨2*x.stride,2*x.start+1⟩

theorem choice (x : Line) (even : x.stride%2=0) (q : ℕ) :
    Meet (x.value q) ((low x).value q) ∨ Meet (x.value q) ((high x).value q) := by
  rcases Mixed.fork (x.value q) with a|b
  · have eq : (low x).value q=x.value q/2 := by
      change x.stride/2*q+x.start/2=(x.stride*q+x.start)/2
      have h : x.stride*q=2*(x.stride/2*q) := by
        rw [←Nat.mul_assoc,show 2*(x.stride/2)=x.stride by omega]
      omega
    exact .inl (eq.symm ▸ a)
  have e : (high x).value q=2*x.value q+1 := by simp [high,Line.value];ring
  have step : Meet ((high x).value q) (3*x.value q+2) := by
    rw [e]
    exact ⟨_,0,(ordinary_shortcut _).trans (PairArrival.head _)⟩
  exact .inr (b.trans step.symm)

def succeeds (origin : Line) (finish : Option Line) : Bool :=
  match finish with
  | none => false
  | some d => decide (d.stride ≤ origin.stride ∧ d.start < origin.start ∧
      d.stride%12=0 ∧ d.start%12=5)

theorem end_ok {l u : Line} {word : List Char} {q : ℕ}
    (arrival : Meet (l.value q) (u.value q))
    (check : succeeds l (walk u word)=true) :
    ∃ p<l.value q, p%12=5 ∧ Meet (l.value q) p := by
  cases eq : walk u word with
  | none => simp [eq,succeeds] at check
  | some d =>
    rw [eq,succeeds,decide_eq_true_eq] at check
    obtain ⟨sl,lo,st,tag⟩ := check
    have := Nat.mul_le_mul_right q sl
    exact ⟨d.value q,by unfold Line.value;omega,by simp [Line.value,Nat.add_mod,Nat.mul_mod,st,tag],
      arrival.trans (walk_sound eq q)⟩

structure Plan where
  binary : ℕ
  ternary : ℕ
  residue : ℕ
  stem : String
  leftWord : String
  rightWord : String
deriving DecidableEq, Repr

namespace Plan

def origin (p : Plan) : Line := ⟨p.binary*p.ternary,p.residue⟩

def verify (p : Plan) : Bool :=
  match walk p.origin p.stem.toList with
  | none => false
  | some x => decide (x.stride%2=0) &&
      succeeds p.origin (walk (low x) p.leftWord.toList) &&
      succeeds p.origin (walk (high x) p.rightWord.toList)

def Valid (p : Plan) :=
  p.binary ∣ 2048 ∧ p.ternary ∣ 2187 ∧ Nat.Coprime p.binary p.ternary ∧
    p.residue < p.binary*p.ternary ∧ p.verify=true

instance (p : Plan) : Decidable p.Valid := by unfold Valid;infer_instance

theorem sound {p : Plan} (ok : p.Valid) (q : ℕ) :
    ∃ m<p.origin.value q, m%12=5 ∧ Meet (p.origin.value q) m := by
  obtain ⟨_,_,_,_,pass⟩ := ok
  cases e : walk p.origin p.stem.toList with
  | none => simp [verify,e] at pass
  | some x =>
    simp only [verify,e,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨even,a⟩,b⟩ := pass
    have here := walk_sound e q
    rcases choice x even q with h|h
    · exact end_ok (here.trans h) a
    exact end_ok (here.trans h) b

theorem selects {p : Plan} (ok : p.Valid) {n : ℕ}
    (hb : n%2048%p.binary=p.residue%p.binary)
    (ht : n%2187%p.ternary=p.residue%p.ternary) :
    ∃ m<n, m%12=5 ∧ Meet n m := by
  rw [Nat.mod_mod_of_dvd _ ok.1] at hb
  rw [Nat.mod_mod_of_dvd _ ok.2.1] at ht
  have eq : n % (p.binary*p.ternary) = p.residue :=
    Eq.trans (show n % (p.binary*p.ternary)=p.residue % (p.binary*p.ternary) from
      (Nat.modEq_and_modEq_iff_modEq_mul ok.2.2.1).mp ⟨hb,ht⟩) (Nat.mod_eq_of_lt ok.2.2.2.1)
  have form : p.origin.value (n/(p.binary*p.ternary))=n := by
    change p.binary*p.ternary*(n/(p.binary*p.ternary))+p.residue=n
    rw [Nat.add_comm,←eq,Nat.mod_add_div]
  have h := sound ok (n/(p.binary*p.ternary))
  rwa [form] at h

end Plan
end CollatzMarks.Neighbor
