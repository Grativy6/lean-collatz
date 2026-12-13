import CollatzMarks.FourGuests.Levels

/-! A list of visits can count the same start more than once.
Separate the starts by their affine scales before counting them. -/
namespace CollatzMarks.FourGuests
variable {n k u v p a r l c w d : ℕ}

private def longRates : List (ℕ × ℕ × ℕ) := [(4,0,3),(32,0,27),(256,0,243),(1,2,1),(3,0,2)]
private def quickRates : List (ℕ × ℕ) := [(8,33),(4,13),(6,21)]

private theorem big_gap (lo : 10≤k) (hi : k<18)
    (left : (a,r,l)∈longRates) (right : (c,w)∈quickRates) :
    0<a*w+r*c ∧ (c*l*8^k≤a*9^k ∨ a*9^k+(a*w+r*c)<c*l*8^k) := by
  have table : ∀ i∈List.range 8, ∀ y∈longRates, ∀ z∈quickRates,
      0<y.1*z.2+y.2.1*z.1 ∧
      (z.1*y.2.2*8^(i+10)≤y.1*9^(i+10) ∨
      y.1*9^(i+10)+(y.1*z.2+y.2.1*z.1)<z.1*y.2.2*8^(i+10)) := by decide +kernel
  have h := table (k-10) (List.mem_range.mpr (by omega)) _ left _ right
  rwa [Nat.sub_add_cancel lo] at h

private theorem long_eq (q : Row n k u v) (mem : p∈(roster n k d).map Prod.fst) :
    ∃ a r l, (a,r,l)∈longRates ∧ a*(p+5)+r=l*(n+5) := by
  have hi := q.large.1
  have either : (d=1 ∧ n%3=1 ∧ p=(2*n-5)/3) ∨ p∈(base n k).map Prod.fst := by
    unfold roster at mem;split at mem
    · simp only [List.map_cons,List.mem_cons] at mem
      rcases mem with rfl|inBase
      · exact .inl (by simp;omega)
      exact .inr inBase
    exact .inr mem
  rcases either with ⟨_,modN,rfl⟩|some
  · exact ⟨3,0,2,by decide,by clear * - hi modN;omega⟩
  have x := q.number (by decide : 0≤2)
  have y := q.number (by decide : 1≤2)
  have z := q.number (by decide : 2≤2)
  norm_num at x y z
  simp [base] at some
  rcases some with rfl|rfl|rfl|rfl
  · exact ⟨4,0,3,by decide,by omega⟩
  · exact ⟨32,0,27,by decide,by omega⟩
  · exact ⟨256,0,243,by decide,by omega⟩
  exact ⟨1,2,1,by decide,by omega⟩

private theorem quick_eq (q : Row n k u v) (mem : p∈(quick k v).map Prod.fst) :
    k<18 ∧ ∃ c w, (c,w)∈quickRates ∧ c*(p+5)=9^k*u+w := by
  have eq := q.phase
  rw [pow_mul,show 3^2=9 by decide] at eq
  have := q.side_eq
  have h : k<18 ∧ (p=v ∨ p=2*v ∨ p=side v) := by
    unfold quick at mem
    split_ifs at mem <;> simp at mem <;> omega
  refine ⟨h.1,?_⟩
  rcases h.2 with rfl|rfl|rfl
  · exact ⟨8,33,by decide,by omega⟩
  · exact ⟨4,13,by decide,by omega⟩
  exact ⟨6,21,by decide,by omega⟩

theorem Row.separate (q : Row n k u v) (d : ℕ) :
    List.Disjoint ((roster n k d).map Prod.fst) ((quick k v).map Prod.fst) := by
  intro p normal short
  obtain ⟨a,r,l,left,h⟩ := long_eq q normal
  obtain ⟨hi,c,w,right,g⟩ := quick_eq q short
  have src := q.source
  rw [pow_mul,show 2^3=8 by decide] at src
  have eq : c*l*8^k*u=a*9^k*u+(a*w+r*c) := by
    calc
      _ = c*(l*(8^k*u)) := by ring
      _ = c*(a*(p+5)+r) := by rw [←src,h]
      _ = a*(c*(p+5))+r*c := by ring
      _ = _ := by rw [g];ring
  obtain ⟨pos,one|two⟩ := big_gap q.big hi left right
  · have := Nat.mul_le_mul_right u one
    omega
  have live : 0<u := by by_contra! no;rw [show u=0 by omega,Nat.mul_zero] at src;omega
  have h' := Nat.mul_lt_mul_of_pos_right two live
  rw [Nat.add_mul] at h'
  have := Nat.le_mul_of_pos_right (a*w+r*c) live
  omega

theorem Row.nodup (q : Row n k u v) (d : ℕ) : ((allVisits n k v d).map Prod.fst).Nodup := by
  rw [allVisits,List.map_append,List.nodup_append]
  refine ⟨distinct q.large.1 k d,?_,?_⟩
  case refine_2 =>
    rintro a left _ right rfl
    exact q.separate d left right
  have size := q.large
  have line := q.side_eq
  unfold quick
  split_ifs <;> simp <;> omega

end CollatzMarks.FourGuests
