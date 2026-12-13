import CollatzMarks.Mixed.Beyond

namespace EntranceClient
open CollatzMarks CollatzMarks.Entrance CollatzMarks.IntervalMap

theorem ninth :
    Seen 183295 220203 9 7 ∧ ¬Fixed 183295 220203 9 ∧ Quick 220203 9 :=
  ⟨gained,lost,154655,by decide,by decide,alternate⟩

theorem pair :
    (collatzStep^[3]) 5805109179=26122991308 ∧
    (collatzStep^[31]) 4295230911=26122991308 ∧
    Reverse.oddMoves 5805109179 3=2 ∧ Reverse.oddMoves 4295230911 31=13 := by
  decide +kernel

theorem same_ten :
    5805109179%59049=5806053963%59049 ∧ Has 5805109179 2 11 ∧
      ¬Has 5806053963 2 11 := by
  have a : Turn 5805109179 2 := ⟨1451277295,by decide,by decide,by decide +kernel⟩
  have b : Turn 5806053963 2 := ⟨1451513491,by decide,by decide,by decide +kernel⟩
  rw [last_trit a le_rfl (by decide) (by decide),last_trit b le_rfl (by decide) (by decide)]
  decide

theorem new_price (d : ℕ) : Has 5805109179 2 d ↔ 11≤d :=
  exact_price (by decide : 5805109179%177147=1989)
    (by decide : (1989,1471)∈samples)
    ⟨1451277295,by decide,by decide,by decide +kernel⟩ le_rfl (by decide)

theorem ruled_out {k : ℕ} (bad : Minimum k) :
    k%177147≠1989 ∧ k%177147≠160020 ∧ k%177147≠88227 ∧
      k%177147≠158463 ∧ k%177147≠157771 :=
  ⟨necessary bad (b:=1471) (by decide),necessary bad (b:=118399) (by decide),
    necessary bad (b:=65279) (by decide),necessary bad (b:=117247) (by decide),
    necessary bad (b:=116735) (by decide)⟩

#print axioms ninth
#print axioms same_ten
#print axioms pair
#print axioms new_price
#print axioms ruled_out
#print axioms uniform
#print axioms same_answer
#print axioms exact_width
#print axioms exact_modulus
#print axioms every_rise
#print axioms seven

end EntranceClient
