import CollatzMarks.FirstCheckpoint.Negative

/-! Actual ordinary paths for the residues left by the independent
backward test. Each one is proved on all high parts of q. -/
namespace CollatzMarks.FirstCheckpoint
open Reverse
open private shift from CollatzMarks.Mirror.At53.Entries

variable {q T J : ℕ}

private theorem at_zero (u : ℕ) : AnyHit (origin (19683*u+13566)) 0 41 := by
  let p := 2^27*u+92506111
  have seen := (shift (x:=92506111) (t:=41) (k:=16) (z:=origin 13566)
    (by decide +kernel) (by decide +kernel) (2*u)).1
  refine ⟨p,?_,0,le_rfl,41,le_rfl,?_⟩
  · norm_num [p,origin];omega
  rw [show p=92506111+2^(41-16)*(2*(2*u)) by unfold p;ring,seen,
      Function.iterate_zero_apply]
  unfold origin;ring

def parent37 (u : ℕ) := 2^24*u+7487231

theorem at_one (u : ℕ) :
    parent37 u<origin (2187*u+976) ∧
    (collatzStep^[1]) (origin (2187*u+976))=(collatzStep^[37]) (parent37 u) := by
  have seen := (shift (x:=7487231) (t:=37) (k:=15) (z:=3*origin 976+1)
    (by decide +kernel) (by decide +kernel) (2*u)).1
  have odd : ∀ q, collatzStep (origin q)=3*origin q+1 := by
    intro q;rw [collatzStep,if_neg (by rw [Nat.even_iff];norm_num [origin];omega)]
  constructor
  · norm_num [parent37,origin];omega
  rw [Function.iterate_one,odd,show parent37 u=7487231+2^(37-15)*(2*(2*u)) by unfold parent37;ring,seen]
  unfold origin;ring

private theorem via42 {r p : ℕ} (low : p<origin r)
    (hit : (collatzStep^[42]) p=3*origin r+1) (count : oddMoves p 42=17) (u : ℕ) :
    2^27*u+p < origin (19683*u+r) ∧
    (collatzStep^[1]) (origin (19683*u+r))=(collatzStep^[42]) (2^27*u+p) := by
  have seen := (shift hit count (2*u)).1
  constructor
  · norm_num [origin] at low ⊢;omega
  rw [show 2^27*u+p=p+2^(42-17)*(2*(2*u)) by ring,seen,Function.iterate_one,
    collatzStep,if_neg (by rw [Nat.even_iff];norm_num [origin];omega)]
  unfold origin;ring

private def senders : List ℕ :=
  [95226879,84268799,24882415,11626343,78459039,24698303,33597055,73310719]

private theorem extra_hit {r : ℕ} (mem : r∈extra) (u : ℕ) :
    AnyHit (origin (19683*u+r)) 1 42 := by
  have checks : ∀ a ∈ extra, ∃ p ∈ senders,
      p<origin a ∧ (collatzStep^[42]) p=3*origin a+1 ∧ oddMoves p 42=17 := by
    decide +kernel
  obtain ⟨p,_,le,path,ct⟩ := checks r mem
  have pair := via42 le path ct u
  exact ⟨_,pair.1,1,le_rfl,42,le_rfl,pair.2⟩

theorem sufficient (yes : earlyAny q T J) : AnyHit (origin q) T J := by
  rcases yes with ⟨eq,le⟩|⟨pos,⟨eq,le⟩|⟨mem,le⟩⟩
  · rw [show q=19683*(q/19683)+13566 by omega]
    exact (at_zero _).extend (Nat.zero_le _) le
  · rw [show q=2187*(q/2187)+976 by omega]
    obtain ⟨small,hit⟩ := at_one (q/2187)
    exact ⟨_,small,1,pos,37,le,hit⟩
  have ok := extra_hit mem (q/19683)
  rw [Nat.div_add_mod] at ok
  exact ok.extend pos le

theorem sufficient_five (yes : earlyFive q T J) : FiveHit (origin q) T J := by
  obtain ⟨eq,pos,cap⟩ := yes
  obtain ⟨u,rfl⟩ : ∃ u, q=59049*u+53464 := ⟨q/59049,by omega⟩
  have pair := via42 (by decide : 96133801<origin 14098)
    (by decide +kernel) (by decide +kernel) (3*u+2)
  rw [show 19683*(3*u+2)+14098=59049*u+53464 by ring] at pair
  exact ⟨_,pair.1,by norm_num;omega,1,pos,42,cap,pair.2⟩

theorem early_iff (time : T≤1) (cap : J≤45) :
    AnyHit (origin q) T J ↔ earlyAny q T J := ⟨necessary time cap,sufficient⟩

theorem early_five_iff (time : T≤1) (cap : J≤43) :
    FiveHit (origin q) T J ↔ earlyFive q T J := ⟨necessary_five time cap,sufficient_five⟩

end CollatzMarks.FirstCheckpoint
