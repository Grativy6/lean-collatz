import CollatzMarks.APath.Length
import CollatzMarks.APath.Existence

/-! A competing continuation with identical low readings can end
without ever reducing the original left price. -/
namespace CollatzMarks.APath
open Origin Wide Cluster Roll Receiver

private theorem no_edge {q : ℕ} (h : q%3=1) {x b t : ℕ} : ¬Edge x b t q := by
  rintro ⟨i,a,s,_,_,_,hops⟩
  have some := (inverse i a s q).mp hops
  rw [(no_source q).mpr h] at some
  contradiction

private theorem unique {q r n : ℕ} (src : Source q n r) (lane : n%9=7)
    {x b h : ℕ} (e : Edge x b h q) : x=parent n := by
  obtain ⟨i,a,s,rfl,_,_,lands⟩ := e
  have same := (inverse ..).mp lands
  rw [Origin.unique src] at same
  have eq := (Prod.mk.inj (Option.some.inj same)).1
  rw [eq] at lane ⊢
  fin_cases i <;> norm_num [shape,Shape.old,Shape.start,parent] at lane ⊢ <;> omega

open private peel_pow from CollatzMarks.Origin

private theorem high {m : ℕ} (bits : m%8=7) (lane : m%9=7) (o : ℕ) :
    m≤priceAt o (parent m) := by
  by_cases even : o%2=0
  · rw [priceAt,if_pos even,best_exit]
    have h : (4*parent m+3)%3=1 := by unfold parent;omega
    have p := peel_pow (by omega : (4*parent m+3)%3≠0) 0
    norm_num at p
    rw [p]
    norm_num
    unfold parent at *
    split <;> omega
  · have a : m=(shape 0).old (m/24) := by norm_num [shape,Shape.old];omega
    have ok : Clear m := by unfold Clear;omega
    have p : parent m=(shape 0).start (m/24) := by norm_num [parent,shape,Shape.start];omega
    have h := by_family 0 (m/24) (a ▸ ok)
    rw [←a,←p] at h
    rw [priceAt,if_neg even]
    exact h

theorem end_price {q n r : ℕ} (src : Source q n r) (bits : n%8=7) (lane : n%9=7)
    (o d : ℕ) : read q o (d+1)=min (priceAt o q) (priceAt (o+1) (parent n)) := by
  have h : parent n%3=1 := by unfold parent;omega
  rw [singleton (a_edge src bits (by omega)) (unique src lane),closed (no_edge h)]

private theorem end_mod {k n m : ℕ} (align : Aligned k 2 7 n)
    (link : 27^k*key m=128^k*key n) (bits : m%8=7) : m%9=7 := by
  unfold Aligned at align
  rw [←link,pow_add,←shift,show (3:ℕ)^2=9 by decide] at align
  have same : key m ≡ key 7 [MOD 9] :=
    Nat.ModEq.mul_left_cancel' (by positivity : 27^k≠0) align
  norm_num [key,Nat.ModEq] at same
  omega

theorem unchanged {q n r k : ℕ} (src : Source q n r) (bits : n%8=7)
    (align : Aligned k 2 7 n) (d : ℕ) : read q 0 d=n := by
  have div := shared align (by decide) (by decide)
  obtain ⟨w,m,t,mid,_,low,le,link,rest⟩ := block src bits div
  have lane := end_mod align link low
  have base : priceAt 0 q=n := by rw [priceAt,if_pos (by decide),recovered src]
  have pref := (segment src bits align (by decide) (by decide)).1
  have equal := same_price src pref
  have cost (i : ℕ) : read q 0 (k+i)=min n (read w k i) := by
    have h := rest 0 n le_rfl base.ge i
    have lhs := (Receiver.stable src (Path.stop q) (k:=0) rfl (Nat.zero_le (k+i))).1
    rwa [min_eq_right lhs,Nat.zero_add k] at h
  by_cases short : d≤k
  · exact same_price src (fun i a b => pref i a (b.trans short))
  have lo : n≤priceAt k w := by
    have cr := cost 0
    rw [Nat.add_zero] at cr
    rw [cr] at equal
    exact (le_min_iff.mp equal.ge).2.trans
      (cheapest_offer ((options ..).mpr ⟨0,le_rfl,_,_,_,.stop _,rfl⟩))
  obtain ⟨i,rfl⟩ : ∃ i, d=k+(i+1) := ⟨d-k-1,by omega⟩
  rw [cost,end_price mid low lane]
  exact min_eq_left (le_min lo (le.trans (high low lane _)))

end CollatzMarks.APath
