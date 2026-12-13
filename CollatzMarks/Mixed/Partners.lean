import CollatzMarks.Mixed.Eight

/-! Both the shortcut allowance and the choice of partners matter.
With just the half and quarter the fourteenth step saves no width. -/
namespace CollatzMarks.Spectrum

theorem Limited.extend {t c w t' c' w' : ℕ} (old : Limited t c w)
    (time : t≤t') (cap : c≤c') (size : w≤w') : Limited t' c' w' := by
  intro u odd m big
  obtain ⟨r,lo,hi,side,h,pos,a,i,hi',j,hj,hit⟩ := old u odd m big
  exact ⟨r,lo,by omega,side,h,pos,by omega,i,by omega,j,by omega,hit⟩

set_option maxRecDepth 12000 in
private theorem ceiling :
    (List.range 127).all (fun i =>
      let r := 36+i
      (exitValue 8402501 r%4 != 2) ||
        ((atEnd 8402501 14 r != atEnd 8402501 14 (r-1)) &&
         (atEnd 8402501 14 r != atEnd 8402501 14 (r-2))))=true := by
  decide +kernel

theorem close_limit {r : ℕ} (lo : 36≤r) (hi : r<163) :
    ¬Within 8402501 14 2 r := by
  rintro ⟨side,h,pos,cap,i,a,j,b,hit⟩
  have no := List.all_eq_true.mp ceiling (r-36) (List.mem_range.mpr (by omega))
  rw [show 36+(r-36)=r by omega] at no
  have cut := drop_bits (u:=8402501) (r:=r) (k:=r-h) (by decide) (by omega)
  rw [show r-(r-h)=h by omega] at cut
  rw [cut] at hit
  have same := equal_corners (by decide : 3^14≤8402501) a b hit
  rcases show h=1 ∨ h=2 by omega with rfl|rfl <;> simp [side,same] at no

/-- Exact minimum length on the entire range up to fourteen.
Time counts shortcuts. cap counts the discarded binary digits. -/
theorem schedule {t cap w : ℕ} (small : t≤14) :
    Limited t cap w ↔ 9≤t ∧ 1≤cap ∧ (128≤w ∨ (t=14 ∧ 3≤cap ∧ 102≤w)) := by
  constructor
  · intro cert
    have g := cert.unrestricted
    have nine : 9≤t := by
      by_contra! tiny
      exact below_nine (by omega) w g
    have one : 1≤cap := by
      obtain ⟨_,_,_,_,h,pos,ok,_⟩ := cert 1 (by decide) 4 le_rfl
      omega
    refine ⟨nine,one,?_⟩
    by_cases width : 128≤w
    · exact .inl width
    have full : t=14 := by
      by_contra! lt
      exact width ((exact_thirteen nine (by omega) w).mp g)
    have size : 3≤cap := by
      by_contra! tiny
      obtain ⟨r,lo,hi,hit⟩ := cert.extend small (show cap≤2 by omega) (le_refl w)
        8402501 (by decide) 36 (by decide)
      exact close_limit lo (by omega) hit
    exact .inr ⟨full,size,(exact_fourteen w).mp (g.extend small le_rfl)⟩
  · rintro ⟨a,b,c|⟨rfl,h,k⟩⟩
    · exact near_nine.extend a b c
    · exact near_fourteen.extend le_rfl h k

end CollatzMarks.Spectrum
