import CollatzMarks.APath.Prescribe

/-! A certified way to skip the initial A returns. The orientation
must travel with the price. -/
namespace CollatzMarks.APath
open Wide Receiver Cluster Origin

theorem singleton {q p : ℕ} (has : ∃ b h, Edge p b h q)
    (only : ∀ {v b h}, Edge v b h q → v=p) (o d : ℕ) :
    read q o (d+1)=min (priceAt o q) (read p (o+1) d) := by
  obtain ⟨a,z,e⟩ := has
  apply Nat.le_antisymm
  · apply le_min
    · exact cheapest_offer ((options ..).mpr ⟨0,Nat.zero_le _,_,_,_,.stop _,rfl⟩)
    · obtain ⟨j,le,x,b,h,part,eq⟩ := (options ..).mp (available p (o+1) d)
      apply cheapest_offer
      refine (options ..).mpr ⟨j+1,by omega,x,_,_,part.trans (.step e (.stop _)),?_⟩
      rwa [show o+(j+1)=o+1+j by omega]
  · obtain ⟨j,le,x,b,h,path,eq⟩ := (options ..).mp (available q o (d+1))
    rw [←eq]
    cases j with
    | zero =>
      cases path
      exact min_le_left _ _
    | succ j =>
      obtain ⟨w,i,l,u,t,s,h⟩ := last path
      obtain rfl := only h
      apply le_trans (min_le_right _ _)
      apply cheapest_offer
      exact (options ..).mpr ⟨j,by omega,x,i,l,s,by rw [show o+1+j=o+j.succ by omega]⟩

theorem closed {q : ℕ} (none : ∀ {v b h}, ¬Edge v b h q) (o d : ℕ) :
    read q o d=priceAt o q := by
  obtain ⟨j,_,x,_,_,path,eq⟩ := (options ..).mp (available q o d)
  cases j with
  | zero => cases path;exact eq.symm
  | succ j =>
    obtain ⟨_,_,_,_,_,_,hit⟩ := last path
    exact (none hit).elim

/-- Skip exactly k applications of the forced recurrence. The
readout left at the end is compared with the original bound. -/
theorem block {q r n k : ℕ} (src : Source q n r) (bits : n%8=7)
    (div : 3^(3*k+1) ∣ key n) :
    ∃ w m t, Source w m t ∧ t=(if k=0 then r else 2) ∧
      m%8=7 ∧ n≤m ∧ 27^k*key m=128^k*key n ∧
      ∀ o B, B≤n → B≤priceAt o q → ∀ d,
        min B (read q o (k+d))=min B (read w (o+k) d) := by
  induction k generalizing q r n with
  | zero => exact ⟨q,n,r,src,by simp,bits,le_rfl,by simp,by simp⟩
  | succ k ih =>
    have raw : 81∣key n :=
      (show 3^4 ∣ 3^(3*(k+1)+1) from pow_dvd_pow 3 (by omega)).trans div
    have lane : n%81=37 := by unfold key at raw;omega
    obtain ⟨mid,form,le,_,eq⟩ := advance bits lane
    have next : 3^(3*k+1)∣key (further n) := by
      rw [show 3*(k+1)+1=3+(3*k+1) by omega,pow_add,show (3:ℕ)^3=27 by decide] at div
      have h : 27*3^(3*k+1) ∣ 27*key (further n) :=
        eq.symm ▸ dvd_mul_of_dvd_right div 128
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<27) h
    obtain ⟨w,m,t,endpt,rank,low,size,link,rest⟩ := ih mid form next
    refine ⟨w,m,t,endpt,?_,low,le.trans size,?_,?_⟩
    · simpa using rank
    · rw [pow_succ' 27,Nat.mul_assoc,link,pow_succ 128]
      rw [←Nat.mul_assoc,Nat.mul_comm 27,Nat.mul_assoc,eq,Nat.mul_assoc]
    · intro o B small floor d
      have has := a_edge src bits (by omega)
      have one := singleton has (fun h => forced src lane h) o (k+d)
      rw [show k.succ+d=k+d+1 by omega,one,←min_assoc,min_eq_left floor,
        rest _ _ (small.trans le) (small.trans (dear bits lane _)) d,
        show o+1+k=o+k.succ by omega]

end CollatzMarks.APath
