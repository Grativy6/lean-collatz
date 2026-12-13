import CollatzMarks.Mixed.Return
import CollatzMarks.Mixed.Split

/-! Five more 19-bit labels where checking both 20th-bit
children removes the entire parent. The full binary family at
337919 is handled by the transported proof in Return. -/
namespace CollatzMarks.Quarter.Refit
open Mixed

structure Twin where
  r : ℕ
  t : ℕ
  low : List Char
  high : List Char

def Twin.ok (w : Twin) :=
  decide (w.t<2187) &&
    Relay.valid 20 7 1897 w.r ⟨7,w.t,w.low⟩ &&
    Relay.valid 20 7 1897 (524288+w.r) ⟨7,w.t,w.high⟩

def offers : List Twin :=
  [⟨372735,684,"UUUUUUUUUUUUUUUUUUUUOEOEOOEEEOOEOOEOOEOEEOOEOOOOOOO".toList,"UUUUUUUUUUUUUUUUUUUUEEOOOEOEOOOOOOO".toList⟩,
   ⟨372735,1230,"UUUUUUUUUUUUUUUUUUUUOEEEOOEEOEOOEOOEOOEOOEOEOOOOOOO".toList,"UUUUUUUUUUUUUUUUUUUUEEOOOEOEOOOOOOO".toList⟩,
   ⟨372735,1846,"UUUUUUUUUUUUUUUUUUUUOEOEOOEEEOOEOOEOOEOOEOEOEOOOOOO".toList,"UUUUUUUUUUUUUUUUUUUUEEOOOEOEOOOOOOO".toList⟩,
   ⟨375807,478,"UUUUUUUUUUUUUUUUUUUUOEEEOEEOOEOEOOEOOEOOEOOOEOOOOOO".toList,"UUUUUUUUUUUUUUUUUUUUEEOOOEOOOEOOOOO".toList⟩,
   ⟨375807,1230,"UUUUUUUUUUUUUUUUUUUUOEOEEEEEOOOOEOOEOOEOOEOEOOOOOOO".toList,"UUUUUUUUUUUUUUUUUUUUEEOOOEOOOEOOOOO".toList⟩]

theorem validated : offers.all Twin.ok=true := by decide +kernel

def keep (r t : ℕ) := r != 337919 && !(offers.any fun x => x.r==r && x.t==t)

private theorem deny {k : ℕ} (bad : IntervalMap.Minimum k) (word : List Char)
    {r t : ℕ} (row : k%1048576=r) (trit : k%2187=t)
    (ok : Relay.valid 20 7 1897 r ⟨7,t,word⟩=true) : False := by
  rw [←row] at ok
  have test : Relay.accepts ⟨7,t,word⟩ (k%3^7)=true := by
    change (k%2187%2187==t)=true
    rw [Nat.mod_mod,trit];simp
  obtain ⟨p,pos,small,hit⟩ := Relay.visit (b:=20) (d:=7) (inv:=1897) (k:=k)
    (l:=⟨7,t,word⟩) ok test
  exact small.not_ge (bad.floor pos hit)

theorem necessary {k : ℕ} (bad : IntervalMap.Minimum k) :
    keep (k%524288) (k%2187)=true := by
  rw [keep,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true']
  refine ⟨Return.no_minimum bad,Bool.eq_false_iff.mpr ?_⟩
  intro hit
  obtain ⟨w,mem,same⟩ := List.any_eq_true.mp hit
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at same
  have h := List.all_eq_true.mp validated w mem
  rw [Twin.ok,Bool.and_eq_true,Bool.and_eq_true] at h
  have width := Split.lift (k:=k) (b:=19) (rs:=[w.r])
    (show k%524288 ∈ [w.r] by simp [same.1])
  change k%1048576 ∈ [w.r,524288+w.r] at width
  rcases List.mem_cons.mp width with lo|hi
  · exact deny bad _ lo same.2.symm h.1.2
  · exact deny bad _ (List.mem_singleton.mp hi) same.2.symm h.2

end CollatzMarks.Quarter.Refit
