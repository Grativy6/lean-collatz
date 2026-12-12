import CollatzMarks.PairMap.Density
import CollatzMarks.Progression

/-! A finite family can be brought to one shared endpoint, with a
fixed ordinary clock per line. Every refinement preserves earlier hits. -/
namespace CollatzMarks.PairMap

/-- One common clock for the base line and one clock for each other
line. All clocks are chosen before the remaining digits t. -/
theorem together {A m : ℕ} (pos : 0<A) (x r : ℕ) (step : 0<m) (lines : List (ℕ × ℕ))
    (fit : ∀ l ∈ lines, Compatible l.1 A) :
    ∃ a h i : ℕ, ∀ l ∈ lines, ∃ j : ℕ, ∀ t : ℕ,
      (collatzStep^[i]) (A*(r+m*(a+2^h*t))+x) =
      (collatzStep^[j]) (l.1*(r+m*(a+2^h*t))+l.2) := by
  induction lines with
  | nil => exact ⟨0,0,0,by simp⟩
  | cons l tail ih =>
    obtain ⟨a,h,i,old⟩ := ih (fun v hv => fit v (List.mem_cons_of_mem _ hv))
    obtain ⟨b,k,j,s,front⟩ := (fit l List.mem_cons_self).inside pos l.2 x
      (r+m*a) (Nat.mul_pos step (Nat.two_pow_pos h))
    let q := fun t : ℕ => r+m*(a+2^h*b+2^(h+k)*t)
    have first (t : ℕ) : q t = r+m*a+m*2^h*(b+2^k*t) := by
      unfold q;rw [pow_add];ring
    have rest (t : ℕ) : q t = r+m*(a+2^h*(b+2^k*t)) := by
      unfold q;rw [pow_add];ring
    refine ⟨a+2^h*b,h+k,i+s,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|member
    · refine ⟨i+j,fun t => ?_⟩
      change (collatzStep^[i+s]) (A*q t+x)=(collatzStep^[i+j]) (v.1*q t+v.2)
      rw [first,Function.iterate_add_apply,Function.iterate_add_apply collatzStep i j,front]
    obtain ⟨u,go⟩ := old v member
    refine ⟨s+u,fun t => ?_⟩
    change (collatzStep^[i+s]) (A*q t+x)=(collatzStep^[s+u]) (v.1*q t+v.2)
    rw [rest,Nat.add_comm i,Function.iterate_add_apply,
      Function.iterate_add_apply collatzStep s u,go]

/-- Arbitrarily long blocks, at an arbitrary address, with an arbitrarily
large drop factor. For each t the entire block joins the same positive
5 mod 12 checkpoint. There is one clock per position, valid for all t.
This constructs block starts. It does not cover a supplied block start. -/
theorem blocks {m : ℕ} (step : 0<m) (r L D floor : ℕ) :
    ∃ n s p u i : ℕ, 0<s ∧ 0<u ∧ (∃ e : ℕ, u=m*3*2^e) ∧
    (∀ t : ℕ, n+s*t ≡ r [MOD m] ∧ floor<n+s*t ∧ (p+u*t)%12=5 ∧ D*(p+u*t)<n+s*t) ∧
    ∀ k<L, ∃ j : ℕ, ∀ t : ℕ, (collatzStep^[i]) (p+u*t)=(collatzStep^[j]) (n+s*t+k) := by
  let A := 12*m
  let B := 2^(D+1)*A
  let z := floor+5*D+1
  have pa : 0<A := by unfold A;omega
  have pb : 0<B := Nat.mul_pos (Nat.two_pow_pos _) pa
  have gt : D<2^(D+1) := by have := Nat.lt_two_pow_self (n:=D+1);omega
  let lines := (List.range L).map fun k => (B,r+k)
  have ok (l : ℕ × ℕ) (mem : l∈lines) : Compatible l.1 A := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨0,0,D+1,0,by simp [B]⟩
  obtain ⟨a,h,i,hit⟩ := together pa 5 z (by decide : 0<1) lines ok
  let w := z+a
  refine ⟨B*w+r,B*2^h,A*w+5,A*2^h,i,Nat.mul_pos pb (Nat.two_pow_pos _),
    Nat.mul_pos pa (Nat.two_pow_pos _),⟨2+h,by unfold A;rw [pow_add];ring⟩,?_,?_⟩
  · intro t
    let q := w+2^h*t
    have larger : z≤B*q :=
      le_trans (show z≤q by unfold q w;omega) (Nat.le_mul_of_pos_left _ pb)
    have diff : D*A+1≤B := Nat.mul_lt_mul_of_pos_right gt pa
    have tot := Nat.mul_le_mul_right q diff
    rw [Nat.add_mul,one_mul,Nat.mul_assoc] at tot
    have low : floor+5*D+1≤q := by unfold q w z;omega
    rw [show B*w+r+B*2^h*t=B*q+r by unfold q;ring,
        show A*w+5+A*2^h*t=A*q+5 by unfold q;ring]
    refine ⟨?_,by unfold z at larger;omega,?_,by rw [Nat.mul_add];omega⟩
    · change (B*q+r)%m=r%m
      rw [show B*q+r=r+m*(2^(D+1)*12*q) by unfold B A;ring,Nat.add_mul_mod_self_left]
    unfold A
    rw [Nat.mul_assoc];omega
  intro k hk
  obtain ⟨j,go⟩ := hit (B,r+k) (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)
  refine ⟨j,fun t => ?_⟩
  dsimp only at go
  unfold w
  convert go t using 2 <;> ring

/-- Every positive orbit component contains arbitrarily long consecutive
blocks. Their first entries may be prescribed modulo a product of powers
of two and three. The smaller checkpoint belongs to the same component. -/
theorem component_blocks {z : ℕ} (pos : 0<z) (a b r L D floor : ℕ) :
    ∃ n p, n ≡ r [MOD 2^a*3^b] ∧ floor<n ∧ p%12=5 ∧ D*p<n ∧ Meet p z ∧
      ∀ k<L, Meet (n+k) p := by
  obtain ⟨n,s,p,u,i,_,_,⟨e,eq⟩,address,hit⟩ :=
    blocks (show 0<2^a*3^b by positivity) r L D floor
  obtain ⟨t,_,_,same⟩ := Progression.meets_every_address pos (a+e) (b+1) p 0
  rw [show 2^(a+e)*3^(b+1)=u by rw [eq,pow_add,pow_succ 3 b];ring] at same
  obtain ⟨res,big,mark,small⟩ := address t
  refine ⟨n+s*t,p+u*t,res,big,mark,small,same,?_⟩
  intro k hk
  obtain ⟨j,go⟩ := hit k hk
  exact ⟨j,i,(go t).symm⟩

/-- A single bound on the gaps between convergent starts would suffice.
Even the tested block starts can be restricted to one address. -/
theorem gaps (a b r : ℕ) : CollatzTarget ↔
    ∃ L floor : ℕ, ∀ n>floor, n ≡ r [MOD 2^a*3^b] → ∃ k<L, ReachesOne (n+k) := by
  constructor
  · intro all
    exact ⟨1,0,fun n pos _ => ⟨0,by decide,all _ (by omega)⟩⟩
  rintro ⟨L,floor,rule⟩ z pos
  obtain ⟨n,p,res,big,_,_,same,hit⟩ := component_blocks pos a b r L 1 floor
  obtain ⟨k,lt,yes⟩ := rule n big res
  exact ((hit k lt).trans same).reachesOne_iff.mp yes

end CollatzMarks.PairMap
