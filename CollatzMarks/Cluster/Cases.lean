import CollatzMarks.Cluster.Early
import CollatzMarks.Cluster.Terminal
import CollatzMarks.Cluster.Delay
import CollatzMarks.Returns.FiveClocks

/-! Independent effects on one infinite roster. Both assignments and
the new grouped reading refer to the same starts. -/
namespace CollatzMarks.Cluster
open NineReturns
open private stays stays_ok from CollatzMarks.Cluster.Early

/-- Both starts pass the prior tests at depth 23. The extra
comparison on family F cuts the lower start immediately. -/
theorem contrast (z : ℕ) :
    ShiftPrice.kept 23 (low z) ∧ Wide.retained 23 (low z) ∧
    (∀ d, ¬retained d (low z)) ∧ retained 23 (high z) := by
  obtain ⟨hi,lo,eh,el⟩ := origins z
  have lw := (low_through z 23).1.mpr (by decide)
  have hg := (high_through z 23).1.mpr le_rfl
  have bits : low z%128=103 := by norm_num [low,liftIndex];omega
  have more : high z%128=51 := by norm_num [high,liftIndex];omega
  refine ⟨⟨lw.1,?_,by omega⟩,lw,?_,⟨⟨hg.1,?_,by omega⟩,hg.2,?_⟩⟩
  · rw [lo,←ShiftPrice.cut_mod,show startL z%6561=4663 by norm_num [startL];omega]
    unfold ShiftPrice.cut ShiftPrice.mirror4 ShiftPrice.mirror6
    decide
  · intro d inside
    have := inside.2.2.1 (.inr (.inr bits))
    omega
  · rw [hi,←ShiftPrice.cut_mod,show startH z%6561=1031 by norm_num [startH];omega]
    unfold ShiftPrice.cut ShiftPrice.mirror4 ShiftPrice.mirror6
    decide
  · unfold enough
    omega

/-- The lower row's exit has the larger modulus required by fifth. -/
theorem early (z : ℕ) :
    ∃ y < startL z, y%3≠0 ∧
      best ((jump^[5]) (startL z))=y ∧
      (collatzStep^[36]) (startL z)=(collatzStep^[7]) y ∧
      ∀ i≤36, startL z ≤ (collatzStep^[i]) (startL z) := by
  obtain ⟨a,e⟩ : ∃ a, low z=1024*a+103 :=
    ⟨low z/1024,by norm_num [low,liftIndex];omega⟩
  have src := (sources z).2
  rw [e] at src
  obtain ⟨p,b,lt,u,hit⟩ := fifth src
  exact ⟨_,lt,u,by rw [p,b],hit,no_dip src⟩

def FirstDrop (n t : ℕ) := (collatzStep^[t]) n<n ∧ ∀ i<t, n≤(collatzStep^[i]) n

/-- First ordinary dips on the same two starts. -/
theorem drops (z : ℕ) : FirstDrop (startH z) 39 ∧ FirstDrop (startL z) 44 := by
  let a := 32488498391005519934452616134656
  let hi := 45010621221571219563230641151
  let lo := 45010621221571219563230329855
  have e : startH z=a*z+hi := by unfold a hi startH;ring
  have f : startL z=a*z+lo := by unfold a lo startL;ring
  rw [e,f]
  have x := ordinary_profile 24 (2^68*3^8*z) hi
  have y := ordinary_profile 27 (2^65*3^8*z) lo
  rw [show shortcutProfile 24 hi=(15,38495851631197442018352573481) by decide +kernel,
    show 2^24*(2^68*3^8*z)=a*z by unfold a;ring] at x
  rw [show shortcutProfile 27 lo=(17,43307833085097122270646345647) by decide +kernel,
    show 2^27*(2^65*3^8*z)=a*z by unfold a;ring] at y
  have l := stays_ok (t:=38) (a:=a) (b:=hi) (c:=a) (d:=hi) (by decide +kernel) z
  have r := stays_ok (t:=43) (a:=a) (b:=lo) (c:=a) (d:=lo) (by decide +kernel) z
  refine ⟨⟨?_,fun i h => l i (by omega)⟩,⟨?_,fun i h => r i (by omega)⟩⟩
  · change (collatzStep^[39]) _ = 3^15*(2^68*3^8*z)+_ at x
    rw [x];norm_num [a,hi];omega
  · change (collatzStep^[44]) _ = 3^17*(2^65*3^8*z)+_ at y
    rw [y];norm_num [a,lo];omega

/-- The lower row need not have passed *any* filter to serve as
a witness against the larger one. -/
theorem competitor (z : ℕ) (d : ℕ) (h : 9≤d) :
    Receiver.read (arrival z) 1 d < startH z ∧
    Meet (startH z) (Receiver.read (arrival z) 1 d) := by
  obtain ⟨a,b,_⟩ := NineReturns.both z
  obtain ⟨x,y⟩ := sources z
  have lo := (Receiver.stable y b (k:=1) (by decide) h).1
  have lt := (readings z).2.2.2.1
  exact ⟨by omega,(Receiver.stable x a (k:=1) (by decide) h).2⟩

theorem example_clocks :
    collatzStep 7=22 ∧ collatzStep 44=22 ∧
    jump 7=20 ∧ jump 44=11 ∧ jump 11=20 ∧
    index 7=7 ∧ index 44=0 ∧ index 11=5 ∧
    (fibre 20).card=9 ∧ least 20=7 ∧ best 20=7 := by decide +kernel

end CollatzMarks.Cluster
