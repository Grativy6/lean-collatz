import CollatzMarks.Full158.Groups
import CollatzMarks.Full158.Offer

/-! At the preceding tick each new first meeting still lacks
a smaller partner, even with unrestricted ordinary time. -/
namespace CollatzMarks.Full158
open Route Reverse Entrance Allowance
variable {t r h b : ℕ}

def two : Line := ⟨13436928,1279484⟩
def eighteen : Line := ⟨57395628,5465312⟩

theorem at_two (t : ℕ) :
    (collatzStep^[2]) (Side.home t)=two.value t ∧ oddMoves (Side.home t) 2=1 := by
  have a := path (s:=1) (x:=852989) (a:=1) (y:=1279484) (by decide +kernel) (4478976*t)
  rw [show 2^1*(4478976*t)+852989=Side.home t by unfold Side.home; ring,
    show 3^1*(4478976*t)+1279484=two.value t by unfold two Line.value;dsimp;ring] at a
  exact a

theorem at_eighteen (t : ℕ) :
    (collatzStep^[18]) (Side.home t)=eighteen.value t ∧ oddMoves (Side.home t) 18=8 := by
  have a := path (s:=10) (x:=852989) (a:=8) (y:=5465312) (by decide +kernel) (8748*t)
  rw [show 2^10*(8748*t)+852989=Side.home t by unfold Side.home; ring,
    show 3^8*(8748*t)+5465312=eighteen.value t by unfold eighteen Line.value; dsimp; ring] at a
  exact a

def gate (target : Line) (b r : ℕ) :=
  Side.priceTree (along source ⟨729,r⟩) 52 (b+12) (along target ⟨729,r⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
set_option Elab.async false in
theorem gates :
    (∀ r ∈ at3, gate two 1 r=true) ∧ (∀ r ∈ at19, gate eighteen 8 r=true) :=
  by constructor <;> as_aux_lemma => decide +kernel

theorem gate_ok {target : Line} (valid : gate target b (t%729)=true)
    (eq : (collatzStep^[h]) (Side.home t)=target.value t ∧ oddMoves (Side.home t) h=b) :
    ¬Side.By t 12 h := by
  rintro ⟨p,lt,mark,seen⟩
  rw [at_last,eq.1,eq.2] at seen
  have same (l : Line) : (along l ⟨729,t%729⟩).value (t/729)=l.value t := by
    rw [read_along,show (Line.mk 729 (t%729)).value (t/729)=t from Nat.div_add_mod t 729]
  rw [show Side.home t=source.value t by unfold Side.home source Line.value;dsimp;omega,
      ←same source] at lt
  rw [←same target] at seen
  exact Side.priceTree_ok valid lt mark seen

end CollatzMarks.Full158
