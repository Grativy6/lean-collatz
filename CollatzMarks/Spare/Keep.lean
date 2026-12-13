import CollatzMarks.Spare.Carry

/-! If the low digits and the two climb lengths agree, the
earlier answer and the existence of the alternate incoming
route agree separately. A bounded binary prefix also suffices. -/
namespace CollatzMarks.Spare
open Halving Entrance PairArrival
open private short from CollatzMarks.Spare.Carry
variable {n x y r s u v i b c d a w : ℕ}

private theorem transfer (p : Stage x r s) (q : Stage y u v)
    (large : 6^d<x) (big : 6^d<y) (same : Same x r s y u v d)
    (tag : x ≡ y [MOD 3^d]) (ready : Ready x r s d) : Ready y u v d := by
  rcases ready with near|low|⟨high,j,pos,lt,z,live,small,path⟩
  · obtain ⟨a,b⟩ := short p q same near
    exact .inl (by omega)
  · have order : u=r :=
      same.elim (fun e => e.1.symm) (fun bits => Second.length_eq p.turn q.turn (by omega) bits)
    exact .inr (.inl (by omega))
  have lane : Lane x r s j := ⟨p,high,pos,lt⟩
  obtain ⟨b,c,a,w,ok,pay,go⟩ := lane.extract small path
  have first := ok.first high pay
  have second := ok.second pos pay
  have order : u=r :=
    same.elim (fun e => e.1.symm) (fun bits => Second.length_eq p.turn q.turn (by omega) bits)
  subst u
  have room : j<v := by
    rcases same with eq|bits
    · exact lt_of_lt_of_eq lt eq.2
    by_contra! away
    have same_bits := Second.second_bits (i:=v+1) p.turn q.turn p.long
      (bits.of_dvd (pow_dvd_pow 2 (by omega)))
    have whole := (pow_dvd_pow 2 (by omega : v+1≤s)).trans p.run
    exact q.stop (Nat.dvd_of_mod_eq_zero ((show (halfway y r+1)%2^(v+1)=
      (halfway x r+1)%2^(v+1) from same_bits.symm.add_right 1).trans
      (Nat.mod_eq_zero_of_dvd whole)))
  have atX : Sender x (gate x b c a w) d := ⟨z,live,small,go⟩
  rw [ok.meter p high large,ok.same high tag,←ok.meter q high big] at atX
  obtain ⟨p',pos',low',hit⟩ := atX
  have other : Lane y r v j := ⟨q,high,pos,room⟩
  exact .inr (.inr ⟨high,j,pos,room,p',pos',low',
    (other.factor low').mpr ⟨b,c,a,w,ok,pay,hit⟩⟩)

theorem ready (p : Stage x r s) (q : Stage y u v)
    (large : 6^d<x) (big : 6^d<y) (same : Same x r s y u v d)
    (tag : x ≡ y [MOD 3^d]) : Ready x r s d ↔ Ready y u v d :=
  ⟨transfer p q large big same tag,transfer q p big large same.swap tag.symm⟩

theorem read (p : Stage x r s) (q : Stage y u v)
    (large : 6^d<x) (big : 6^d<y) (same : Same x r s y u v d)
    (tag : x ≡ y [MOD 3^d]) (bit : Double x r s ↔ Double y u v) :
    Extra x r s d ↔ Extra y u v d := by
  rw [view p,view q,prior p q large big same tag,ready p q large big same tag,bit]

end CollatzMarks.Spare
