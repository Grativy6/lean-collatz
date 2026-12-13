import CollatzMarks.Mixed.Word

/-! The forward walk on a positive stride has a terminal line.
The next shortcut would need a parity decision that varies with
the parameter. Every meeting can be continued to this line. -/
namespace CollatzMarks.Uniform
open Mixed

def stop : ℕ → Ray → Ray
  | 0,x => x
  | n+1,x =>
    match move x x 'U' with
    | some y => stop n y
    | none => x

def terminal (x : Ray) := stop x.a.log2 x
def Ends (x z : Ray) := Up x z ∧ z.a%2=1

variable {k x y z t : Ray}

theorem fixed (h : x.a%2=0) : ∃ y, Edge x y := by
  rcases branch h with ⟨p,rfl⟩|⟨p,rfl⟩
  · exact ⟨_,.halve p⟩
  · exact ⟨_,.turn p⟩

private theorem stops (n : ℕ) (h : ¬2^(n+1)∣x.a) : Ends x (stop n x) := by
  induction n generalizing x with
  | zero => exact ⟨.refl,by change ¬2∣x.a at h;rw [stop];omega⟩
  | succ n ih =>
    rw [stop]
    by_cases even : x.a%2=0
    · obtain ⟨y,e⟩ := fixed even
      rw [e.forward]
      have tail := ih (x:=y) (fun d => h (e.spend d))
      exact ⟨tail.1.head e,tail.2⟩
    rw [show move x x 'U'=none by simp [move,even]]
    exact ⟨.refl,show x.a%2=1 by omega⟩

theorem closed (pos : 0<x.a) : Ends x (terminal x) :=
  stops _ (fun d => (Nat.not_succ_le_self _) ((Nat.le_log2 pos.ne').mpr (Nat.le_of_dvd pos d)))

theorem Ends.only (h : Ends x z) (g : Up z t) : z=t := by
  rcases g.cases_head with eq|⟨_,e,_⟩
  · exact eq
  have bad := h.2
  cases e <;> simp [even,odd] at bad

theorem Ends.extend (h : Ends x z) (hit : Link x y) : Up y z := by
  obtain ⟨u,a,b⟩ := hit
  rcases Relation.ReflTransGen.total_of_right_unique Edge.unique h.1 a with next|next
  · rwa [h.only next]
  · exact b.trans next

theorem Ends.agree (h : Ends x z) (g : Ends y t) (hit : Link x y) : z=t :=
  h.only (g.extend ((Link.of_up h.1).symm.trans hit).symm)

theorem Ends.meeting (h : Ends x z) : Link x y ↔ Up y z :=
  ⟨h.extend,fun b => ⟨_,h.1,b⟩⟩

/-- The full component has one exact address. -/
theorem equal_terminal (a : 0<x.a) (b : 0<y.a) :
    Link x y ↔ terminal x=terminal y := by
  refine ⟨(closed a).agree (closed b),fun eq => ?_⟩
  rw [(closed a).meeting,eq]
  exact (closed b).1

end CollatzMarks.Uniform
