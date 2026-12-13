import CollatzMarks.Spare.Slack

/-! Six prefix targets. Each destination L(n+1)-w also reads
L((n-1)+1)+(L-w). This permits the same row checker to run on
either sign of the original correction. Row labels address n-1. -/
namespace CollatzMarks.Spare
open Entrance
open Second (Row)
variable {n r s i d L w : ℕ} {rows : List Row}

def formatOK (L e t : ℕ) := decide (Form e t L)
def valid (L w : ℕ) (rows : List Row) :=
  Second.validFrom 7 4 (formatOK L) L (L-w) rows

def line16_7 : List Row :=
  [⟨7,1912,7,1791⟩,⟨9,12118,10,10087⟩,⟨9,13819,10,11503⟩,⟨9,14953,10,12447⟩,
   ⟨9,9148,10,7615⟩,⟨9,11839,10,9855⟩,⟨9,7072,10,5887⟩,⟨9,10455,10,8703⟩]

def line16_5 : List Row :=
  [⟨7,545,7,511⟩,⟨9,19499,10,16231⟩,⟨9,1517,10,1263⟩,⟨9,2651,10,2207⟩,
   ⟨9,16529,10,13759⟩,⟨9,19220,10,15999⟩,⟨9,14453,10,12031⟩,⟨9,17836,10,14847⟩]

def line32_13 : List Row :=
  [⟨9,17221,9,14335⟩]

def line32_9 : List Row :=
  [⟨9,4919,9,4095⟩]

def line32_7 : List Row :=
  [⟨9,18451,9,15359⟩]

def line32_5 : List Row :=
  [⟨9,12300,9,10239⟩]

set_option maxRecDepth 6000 in
theorem checked :
    valid 16 7 line16_7=true ∧
    valid 16 5 line16_5=true ∧
    valid 32 13 line32_13=true ∧
    valid 32 9 line32_9=true ∧
    valid 32 7 line32_7=true ∧
    valid 32 5 line32_5=true := by
  decide +kernel

def paid (n d : ℕ) (rows : List Row) := rows.any (Row.matches (n-1) d)=true

theorem sender (table : valid L w rows=true) (many : L=16 ∨ L=32) (odd : w%2=1)
    (short : w<L) (high : 31≤n) (cap : d≤10) :
    Sender n (L*(n+1)-w) d ↔ paid n d rows := by
  have eq : L*(n+1)-w=L*(n-1+1)+(L-w) := by
    rw [Nat.sub_add_cancel (by omega : 1≤n),Nat.mul_succ];omega
  rw [eq]
  constructor
  · rintro ⟨p,_,lt,j,hit,price⟩
    have out : (L*(n-1+1)+(L-w))%2=1 := by rcases many with rfl|rfl <;> omega
    have low : L*n≤L*(n-1+1)+(L-w) := by rw [Nat.sub_add_cancel (by omega)];omega
    obtain ⟨t,_,go,bill,form⟩ := access lt high many low out hit (price.trans cap)
    apply Second.tagged (show Second.validFrom 7 4 (formatOK L) L (L-w) rows=true from table)
      (by rcases many with rfl|rfl <;> decide) (decide_eq_true form)
      (by unfold Form at form;omega) (by omega) (by unfold Form at form;omega) price go bill
  intro yes
  obtain ⟨z,mem,ok⟩ := List.any_eq_true.mp yes
  rw [valid,Second.validFrom,Bool.and_eq_true] at table
  obtain ⟨p,pos,lt,hit⟩ := Row.route (List.all_eq_true.mp table.1 z mem) ok
  exact ⟨p,pos,by omega,hit⟩

end CollatzMarks.Spare
