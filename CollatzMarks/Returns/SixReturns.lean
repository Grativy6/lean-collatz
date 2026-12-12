import CollatzMarks.Wide
import CollatzMarks.Front

/-! Room B. A collision of six returns in the wider relation. Both
senders survive the original depth-six checks and the stronger guard.
The counters b and h are those of Wide.Path, with elapsed time b+h. -/
namespace CollatzMarks.SixReturns
open Roll Wide

def first (z : ℕ) := 112347695126051 + 2^50 * (3^8*z)
def second (z : ℕ) := 112347695119395 + 2^50 * (3^8*z)
def target (z : ℕ) := 1043784234 + 3^29*z

private theorem certified {i : Fin 6} {a s w : ℕ}
    (e : (shape i).Lands a s w) :
    Edge ((shape i).start a) ((shape i).k+s+2) ((shape i).h+s+1) w := edge e

private theorem route_one : Path 112347695126051 6 50 21 1043784234 := by
  have e0 : Edge 112347695126051 9 4 17773756455488 :=
    certified (i:=4) (a:=877716368172) (s:=0) (w:=17773756455488) (by unfold Shape.Lands;decide +kernel)
  have e1 : Edge 17773756455488 10 4 1405931907123 :=
    certified (i:=3) (a:=138857472308) (s:=1) (w:=1405931907123) (by unfold Shape.Lands;decide +kernel)
  have e2 : Edge 1405931907123 9 5 667268463732 :=
    certified (i:=1) (a:=43935372097) (s:=2) (w:=667268463732) (by unfold Shape.Lands;decide +kernel)
  have e3 : Edge 667268463732 7 3 140751941568 :=
    certified (i:=0) (a:=41704278983) (s:=1) (w:=140751941568) (by unfold Shape.Lands;decide +kernel)
  have e4 : Edge 140751941568 9 3 7422465668 :=
    certified (i:=3) (a:=1099624543) (s:=0) (w:=7422465668) (by unfold Shape.Lands;decide +kernel)
  have e5 : Edge 7422465668 6 2 1043784234 :=
    certified (i:=0) (a:=463904104) (s:=0) (w:=1043784234) (by unfold Shape.Lands;decide +kernel)
  exact .step e0 (.step e1 (.step e2 (.step e3 (.step e4 (.step e5 (.stop _))))))

private theorem route_two : Path 112347695119395 6 50 21 1043784234 := by
  have e0 : Edge 112347695119395 9 4 17773756454435 :=
    certified (i:=4) (a:=877716368120) (s:=0) (w:=17773756454435) (by unfold Shape.Lands;decide +kernel)
  have e1 : Edge 17773756454435 9 4 2811863814080 :=
    certified (i:=4) (a:=138857472300) (s:=0) (w:=2811863814080) (by unfold Shape.Lands;decide +kernel)
  have e2 : Edge 2811863814080 9 3 148281880820 :=
    certified (i:=3) (a:=21967686047) (s:=0) (w:=148281880820) (by unfold Shape.Lands;decide +kernel)
  have e3 : Edge 148281880820 7 3 31278209235 :=
    certified (i:=0) (a:=9267617551) (s:=1) (w:=31278209235) (by unfold Shape.Lands;decide +kernel)
  have e4 : Edge 31278209235 7 3 6597747260 :=
    certified (i:=1) (a:=977444038) (s:=0) (w:=6597747260) (by unfold Shape.Lands;decide +kernel)
  have e5 : Edge 6597747260 9 4 1043784234 :=
    certified (i:=2) (a:=103089800) (s:=1) (w:=1043784234) (by unfold Shape.Lands;decide +kernel)
  exact .step e0 (.step e1 (.step e2 (.step e3 (.step e4 (.step e5 (.stop _))))))

theorem same_path_data (z : ℕ) :
    Path (first z) 6 50 21 (target z) ∧ Path (second z) 6 50 21 (target z) := by
  have dest : target z=1043784234 + 3^21*(3^8*z) := by unfold target;ring
  rw [dest]
  exact ⟨route_one.lift _,route_two.lift _⟩

/-- The ninth place agrees. The tenth distinguishes the two senders. -/
theorem input_bits (z : ℕ) :
    first z%512=35 ∧ second z%512=35 ∧
    first z%1024=547 ∧ second z%1024=35 ∧ first z=second z+6656 := by
  unfold first second
  norm_num
  omega

/-- Verify the endpoint using the two actual ordinary Collatz clocks. -/
theorem both_sides (z : ℕ) :
    (atLeft (first z) 71,atRight (first z) 71) =
      (left (target z),right (target z)) ∧
    (atLeft (second z) 71,atRight (second z) 71) =
      (left (target z),right (target z)) := by
  obtain ⟨a,b⟩ := same_path_data z
  exact ⟨a.output,b.output⟩

/-- Screening is on the original decoded n, not on a later parameter. -/
def Checked (q : ℕ) : Prop :=
  Exit.start q = 16*q+11 ∧ Exit.excess q = 0 ∧ Front.retained 6 q ∧
  ¬Exit.Pass 7 q ∧ Exit.start q%8192=571

private def Profile (s : ℕ) : Prop :=
  let n := 16*s+11
  Origin.phase n ∧ n%27 ∈ Guards.ternary ∧ PairGate.active s ∧
    TernaryPrice.extra n=false ∧ s%512=35

private instance (s : ℕ) : Decidable (Profile s) := by
  unfold Profile Origin.phase
  infer_instance

private theorem check {q s : ℕ} (high : 4478976<q) (pr : Profile s)
    (eq : q ≡ s [MOD 3359232]) : Checked q := by
  obtain ⟨phase,ternary,prior,old,smallbit⟩ := pr
  let n := 16*q+11
  have ne : n ≡ 16*s+11 [MOD 16*3359232] := (eq.mul_left' 16).add_right 11
  have low : q%512=35 := Eq.trans (eq.of_dvd (by decide : 512 ∣ 3359232)) smallbit
  have small : n%8192=571 := by
    have e : n ≡ 16*35+11 [MOD 16*512] :=
      ((show q ≡ 35 [MOD 512] from low).mul_left' 16).add_right 11
    exact e
  have h : Origin.Source q n 0 := by
    have a : n%12=(16*s+11)%12 := ne.of_dvd (by decide)
    have b : n%36=(16*s+11)%36 := ne.of_dvd (by decide)
    refine ⟨?_,4*q+3,by simp,?_⟩
    · rwa [Origin.phase,a,b]
    · unfold n
      ring
  have dec := Origin.unique h
  have start : Exit.start q=n := by unfold Exit.start;rw [dec];rfl
  have run : Exit.excess q=0 := by unfold Exit.excess;rw [dec];rfl
  have active : PairGate.active q := by
    rw [PairGate.active_period q,
      show q%10368=s%10368 from eq.of_dvd (by decide),←PairGate.active_period]
    exact prior
  have ok : Trade.hold q 0 := by
    unfold Trade.hold
    exact ⟨fun bad => False.elim (by omega),fun bad => False.elim (by omega)⟩
  have col : n%27 ∈ Guards.ternary := by
    rwa [show n%27=(16*s+11)%27 from ne.of_dvd (by decide)]
  have guard (d : ℕ) (le : d≤13) : Guards.read 8 n d=Guards.read 8 571 d := by
    have congr : n ≡ 571 [MOD 2^13] := small
    exact Guards.read_equal 8 (congr.of_dvd (pow_dvd_pow _ le))
  have admitted : Exit.Pass 6 q := by
    rw [Exit.Pass,start,run]
    exact ⟨active,by unfold n;omega,ok,col,by rw [guard 6 (by decide)];decide +kernel⟩
  have next : ¬Exit.Pass 7 q := by
    intro pass
    have no := pass.2.2.2.2
    rw [start,guard 7 (by decide)] at no
    exact no (by decide +kernel)
  have additional : TernaryPrice.extra n=false := by
    rw [←TernaryPrice.extra_mod,show n%6561=(16*s+11)%6561 from ne.of_dvd (by decide),
      TernaryPrice.extra_mod]
    exact old
  have rewind : Rewind.unresolved q 0 := by unfold Rewind.unresolved;omega
  have test : Front.test q 0 :=
    ⟨fun bad => False.elim (by omega),fun bad => False.elim (by omega)⟩
  have skip : ¬ LateSwap.Scheduled q := by
    rintro ⟨k,u,_,e⟩
    have even : 2 ∣ 55*q+36 := e.symm ▸
      (show 2 ∣ 2^(6*k+5)*u from dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    omega
  refine ⟨start,run,⟨⟨admitted,by rw [start];exact additional⟩,?_,?_,skip⟩,
    next,by rw [start];exact small⟩
  · rwa [run]
  · rwa [run]

theorem checked (z : ℕ) : Checked (first z) ∧ Checked (second z) := by
  have scale : (2:ℕ)^50*3^8=3359232*2^41 := by decide
  have lifted (x : ℕ) : x+2^50*(3^8*z) ≡ x [MOD 3359232] := by
    rw [←Nat.mul_assoc,scale,Nat.mul_assoc]
    exact Nat.add_mul_mod_self_left _ _ _
  exact ⟨check (s:=112347695126051) (by unfold first;omega) (by decide +kernel) (lifted _),
    check (s:=112347695119395) (by unfold second;omega) (by decide +kernel) (lifted _)⟩

private def time : ℕ → ℕ → Bool
  | 0,x => x == 1
  | t+1,x => x != 1 && time t (collatzStep x)

def FirstOne (x t : ℕ) := (collatzStep^[t]) x=1 ∧ ∀ i<t, (collatzStep^[i]) x≠1

private theorem time_sound {x t : ℕ} (yes : time t x=true) : FirstOne x t := by
  induction t generalizing x with
  | zero => exact ⟨eq_of_beq yes,fun _ h => False.elim (by omega)⟩
  | succ t ih =>
    rw [time,Bool.and_eq_true] at yes
    obtain ⟨last,prior⟩ := ih yes.2
    refine ⟨?_,fun i hi => ?_⟩
    · rwa [Function.iterate_succ_apply]
    cases i with
    | zero => simpa [ne_eq] using yes.1
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact prior _ (by omega)

theorem base_clocks (q : ℕ) (chosen : q=first 0 ∨ q=second 0) :
    FirstOne (left q) 162 ∧ FirstOne (right q) 162 ∧
    FirstOne (Exit.start q) 167 ∧ FirstOne (RunPair.partner (Exit.start q)) 164 := by
  rcases chosen with rfl|rfl <;> refine ⟨time_sound ?_,time_sound ?_,time_sound ?_,time_sound ?_⟩ <;>
    decide +kernel

theorem outside {q : ℕ} (low : q%512=35) :
    Outside q ∧ ∀ d w, ¬Return q d w := by
  refine ⟨by unfold Outside;omega,?_⟩
  intro d w edge
  cases edge <;> omega

/-- Both first edges are of the new kind, at ordinary time 13.
No original Roll.Return starts at either input. -/
theorem original_boundary (z : ℕ) :
    (∀ d w, ¬Return (first z) d w) ∧ (∀ d w, ¬Return (second z) d w) :=
  ⟨(outside (input_bits z).1).2,(outside (input_bits z).2.1).2⟩

/-- Sender, common destination, and both separate totals. The receiver
also knows the nine low bits of q and thirteen low bits of its origin. -/
def Candidate (w q : ℕ) := Path q 6 50 21 w ∧ Checked q ∧ q%512=35

theorem candidates (z : ℕ) :
    Candidate (target z) (first z) ∧ Candidate (target z) (second z) ∧
    first z%1024 ≠ second z%1024 := by
  obtain ⟨p,q⟩ := same_path_data z
  obtain ⟨x,y⟩ := checked z
  obtain ⟨fl,sl,fh,sh,_⟩ := input_bits z
  exact ⟨⟨p,x,fl⟩,⟨q,y,sl⟩,by omega⟩

theorem no_decoder (read : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    ¬∀ w q, Candidate w q →
      read w 6 71 50 21 (q%512) (Exit.start q%8192)=q := by
  intro claimed
  obtain ⟨f,s,_⟩ := candidates 0
  have a := claimed _ _ f
  have b := claimed _ _ s
  rw [f.2.2,f.2.1.2.2.2.2] at a
  rw [s.2.2,s.2.1.2.2.2.2] at b
  exact (by decide : first 0 ≠ second 0) (a.symm.trans b)

/-- The statement is deliberately about multiplicity on the displayed
family. Other incoming paths to the same destination are allowed. -/
theorem many (B : ℕ) :
    ∃ w ≥ B, ∃ q ≥ B, ∃ p ≥ B, Candidate w q ∧ Candidate w p ∧
      q=p+6656 ∧ q%1024≠p%1024 := by
  obtain ⟨a,b,c⟩ := candidates B
  refine ⟨target B,?_,first B,?_,second B,?_,a,b,(input_bits B).2.2.2.2,c⟩
  all_goals (norm_num [target,first,second];omega)


end CollatzMarks.SixReturns
