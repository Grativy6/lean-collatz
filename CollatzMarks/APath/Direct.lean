import CollatzMarks.APath.Closed
import CollatzMarks.OneOdd

/-! Strict improvements from a screened left exit are actual
ancestors of the original start, not just offers sharing its tail. -/
namespace CollatzMarks.APath
open Wide Roll Origin Cluster Receiver

private theorem right_bound {x w b h : ℕ} (e : Edge x b h w) :
    index (right x)+2≤8 := by
  obtain ⟨i,a,s,eq,_,_,_⟩ := e
  have hit : entered x := (families _).mpr ⟨i,a,eq.symm⟩
  obtain ⟨k,u,o,f⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : right x+1≠0)
  have val := (Cluster.decode f o).1
  unfold entered at hit
  unfold right at f
  have small : k≤3 := by
    by_contra! big
    have dv : 16 ∣ 3*x+2+1 := by
      rw [f]
      exact (show 2^4 ∣ 2^k from pow_dvd_pow _ big).trans (dvd_mul_right _ _)
    omega
  by_cases hi : k=3
  · subst k
    have charge : 3^3*u%4=1 := by norm_num at f ⊢;omega
    rw [val,extra,if_pos charge]
  · rw [val,extra]
    split <;> omega

private theorem middle {x b h w j : ℕ} (p : Path x (j+1) b h w) :
    ∃ t, (collatzStep^[t]) (priceAt (1+(j+1)) x)=right w := by
  have time := Wide.time (show Wide.Route x (j+1) (b+h) w from ⟨_,_,p,rfl⟩)
  have output := p.output
  have arrive : (collatzStep^[b+h]) (side (1+(j+1)) x)=right w := by
    unfold side
    split at output
    · rw [if_neg (by omega)]
      exact (Prod.mk.inj output).2
    · rw [if_pos (by omega)]
      exact (Prod.mk.inj output).1
  have rlim : index (right x)+2≤8 := by
    cases p with
    | step init _ => exact right_bound init
  have step : ∃ i≤b+h, (collatzStep^[i]) (side (1+(j+1)) x) =
      jump (priceAt (1+(j+1)) x) := by
    unfold side priceAt
    split
    · refine ⟨2,by omega,?_⟩
      rw [best_jump]
      change collatzStep (collatzStep (18*x+13))=_
      simp only [collatzStep,Nat.even_iff]
      split_ifs <;> omega
    · exact ⟨_,by show index (right x)+2≤b+h;omega,(clock _).trans (best_jump _).symm⟩
  obtain ⟨i,hi,atJump⟩ := step
  refine ⟨(b+h-i)+(index (priceAt (1+(j+1)) x)+2),?_⟩
  rw [Function.iterate_add_apply,clock,←atJump,←Function.iterate_add_apply,
    Nat.sub_add_cancel hi,arrive]

private theorem last_to_original {n q r v j i x u t : ℕ} (src : Source q n r)
    (ok : Clean n) (a : Edge x j i v) (b : Edge v u t q) :
    ∃ d≤7, (collatzStep^[d]) (right v)=n := by
  obtain ⟨l,c,s,rfl,_,_,lastEdge⟩ := b
  have same := (inverse ..).mp lastEdge
  rw [Origin.unique src] at same
  have old := (Prod.mk.inj (Option.some.inj same)).1
  obtain ⟨j,p,k,_,_,_,prior⟩ := a
  have mid := (Origin.exact_source ..).mp ((inverse ..).mp prior)
  rw [old] at ok ⊢
  rcases (last_letter ok mid).1 with rfl|rfl
  · refine ⟨1,by decide,?_⟩
    change collatzStep (3*(16*c+4)+2)=24*c+7
    rw [show 3*(16*c+4)+2=2*(24*c+7) by ring]
    simp [collatzStep]
  · refine ⟨7,by decide,?_⟩
    have h := ordinary_profile 5 (12*c) 194
    rw [show shortcutProfile 5 194=(2,55) by decide +kernel] at h
    change (collatzStep^[7]) (2^5*(12*c)+194)=3^2*(12*c)+55 at h
    change (collatzStep^[7]) (3*(128*c+64)+2)=108*c+55
    rw [show 3*(128*c+64)+2=2^5*(12*c)+194 by ring,h];ring

/-- A successful search at *any* finite depth supplies a direct
ordinary ancestor, under the stated source and screening hypotheses. -/
theorem direct {n q r depth : ℕ} (src : Source q n r) (ok : Clean n)
    (gain : read q 0 depth<n) :
    ∃ t, (collatzStep^[t]) (read q 0 depth)=n := by
  obtain ⟨j,le,x,b,h,p,e⟩ := (options ..).mp (available q 0 depth)
  have many : 2≤j := by
    by_contra! few
    have old : read q 0 depth ∈ offers q 0 1 :=
      (options ..).mpr ⟨_,by omega,_,_,_,p,e⟩
    have hi := cheapest_offer old
    rw [one_minimum src ok.1] at hi
    omega
  obtain ⟨s,rfl⟩ : ∃ s, j=s+1+1 := ⟨j-2,by omega⟩
  obtain ⟨v,_,_,_,_,path,lastEdge⟩ := last p
  obtain ⟨_,_,_,_,_,_,prior⟩ := last path
  obtain ⟨k,g⟩ := middle path
  obtain ⟨d,_,f⟩ := last_to_original src ok prior lastEdge
  rw [←e,show 0+(s+1+1)=1+(s+1) by omega]
  exact ⟨d+k,by rw [Function.iterate_add_apply,g,f]⟩

theorem checkpoint {n q r depth : ℕ} (src : Source q n r) (ok : Clean n)
    (gain : 128*read q 0 depth≤3*n) :
    ∃ p<n, p%12=5 ∧ ∃ t, (collatzStep^[t]) p=n := by
  have large := ok.2.2
  obtain ⟨t,hit⟩ := direct src ok (show read q 0 depth<n by omega)
  obtain ⟨p,j,res,_,_,matchAt,lt⟩ := Reverse.OneOdd.parent (sound q 0 depth).1
  exact ⟨p,by omega,res,t+j,by rw [Function.iterate_add_apply,matchAt,hit]⟩

end CollatzMarks.APath
