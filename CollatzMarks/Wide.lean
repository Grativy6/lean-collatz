import CollatzMarks.Backtrack
import CollatzMarks.Offsets

/-! Six entry families for the pair of ordinary Collatz clocks.
The first two are Roll.Return. All six come from checking the
offset relation through the seventh halving on the right. -/

namespace CollatzMarks.Wide
open Roll Origin
open private affine from CollatzMarks.Roll.PairReturn
open private from_offset from CollatzMarks.Roll.Directed

/-- The entry uses k halvings on the right and k+1 on the left.
The left has h odd updates, the right h+2. The last three fields
identify the inverse progression. -/
structure Shape where
  k : ℕ
  h : ℕ
  q₀ : ℕ
  v₀ : ℕ
  stride : ℕ
  base : ℕ
  shift : ℕ
deriving Repr

def shape : Fin 6 → Shape
  | 0 => ⟨4,1,4,8,24,7,1⟩
  | 1 => ⟨5,2,19,50,108,67,0⟩
  | 2 => ⟨6,2,60,77,108,103,0⟩
  | 3 => ⟨7,2,64,41,108,55,0⟩
  | 4 => ⟨7,3,35,68,324,91,0⟩
  | 5 => ⟨7,3,103,197,216,175,1⟩

namespace Shape
def start (c : Shape) (a : ℕ) := 2^c.k*a+c.q₀
def value (c : Shape) (a : ℕ) := 3^c.h*(9*a)+c.v₀
def time (c : Shape) (s : ℕ) := c.k+c.h+3+2*s
def old (c : Shape) (a : ℕ) := c.stride*a+c.base
def Lands (c : Shape) (a s w : ℕ) :=
  3^s*(c.value a+1)=2^s*(12*w+9)
end Shape

private theorem profiles (i : Fin 6) :
    let c := shape i
    shortcutProfile (c.k+1) (left c.q₀)=(c.h,c.v₀) ∧
    shortcutProfile c.k (right c.q₀)=(c.h+2,3*c.v₀+2) ∧
    c.v₀%3=2 := by
  fin_cases i <;> decide +kernel

theorem entry (i : Fin 6) (a : ℕ) :
    let c := shape i
    Offset (c.start a) (c.k+1+c.h) (c.value a) := by
  intro c
  obtain ⟨l,r,rem⟩ := profiles i
  refine ⟨?_,?_,?_⟩
  · exact (affine (x:=left (c.start a)) (k:=c.k+1) (z:=9*a)
      (base:=left c.q₀) (by unfold Shape.start left;rw [pow_succ];ring) l)
  · rw [show c.k+1+c.h+1=c.k+(c.h+2) by omega]
    refine (affine (x:=right (c.start a)) (k:=c.k) (z:=3*a)
      (base:=right c.q₀) (by unfold Shape.start right;ring) r).trans ?_
    change 3^(c.h+2)*(3*a)+(3*c.v₀+2) = 3*c.value a+2
    unfold Shape.value;rw [pow_add];ring
  · unfold Shape.value
    rw [show 3^c.h*(9*a)=3*(3^c.h*(3*a)) by ring]
    change c.v₀%3=2 at rem
    omega

/-- The two powers encode the intervening odd run. There is no
cutoff on s. -/
theorem pair {i : Fin 6} {a s w : ℕ} (h : (shape i).Lands a s w) :
    Swap ((shape i).start a) ((shape i).time s) w := by
  let c := shape i
  change 3^s*(c.value a+1)=2^s*(12*w+9) at h
  have co : Nat.Coprime (2^s) (3^s) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨u,e⟩ := co.dvd_of_dvd_mul_left (show 2^s ∣ 3^s*(c.value a+1) from ⟨_,h⟩)
  rw [e,Nat.mul_left_comm] at h
  have f := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h
  change Swap (c.start a) (c.k+c.h+3+2*s) w
  rw [show c.k+c.h+3+2*s=c.k+1+c.h+2*s+2 by omega]
  exact from_offset (entry i a) e f

private theorem conversion (i : Fin 6) (a : ℕ) :
    let c := shape i
    phase (c.old a) ∧ 3^(c.shift+1)*(c.old a+1)=2^(c.shift+2)*(c.value a+1) := by
  fin_cases i <;> norm_num [Shape.old,Shape.value,shape,phase] <;> omega

private theorem criterion (q n r : ℕ) :
    Source q n r ↔ phase n ∧ 2^(r+2)*(4*q+3)=3^r*(n+1) := by
  constructor
  · rintro ⟨ph,u,eq,src⟩
    exact ⟨ph,by rw [eq,src];ring⟩
  · rintro ⟨ph,eq⟩
    have co : Nat.Coprime (3^r) (2^(r+2)) := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
    obtain ⟨u,e⟩ := co.dvd_of_dvd_mul_left (show 3^r ∣ 2^(r+2)*(4*q+3) from ⟨_,eq⟩)
    rw [e,Nat.mul_left_comm] at eq
    exact ⟨ph,u,e,Nat.eq_of_mul_eq_mul_left (by positivity) eq.symm⟩

theorem inverse (i : Fin 6) (a s w : ℕ) :
    let c := shape i
    c.Lands a s w ↔ decode w=some (c.old a,s+c.shift) := by
  intro c
  obtain ⟨ph,conv⟩ := conversion i a
  change 3^(c.shift+1)*(c.old a+1)=2^(c.shift+2)*(c.value a+1) at conv
  rw [exact_source,criterion,and_iff_right ph]
  have pos : 0 < 2^(c.shift+2) := Nat.two_pow_pos _
  rw [←Nat.mul_right_inj (show (3:ℕ)≠0 by decide)]
  unfold Shape.Lands
  have e1 : 3*(2^(s+c.shift+2)*(4*w+3)) = 2^(c.shift+2)*(2^s*(12*w+9)) := by
    rw [pow_add,pow_add 2 s,pow_add 2 c.shift];ring
  have e2 : 3*(3^(s+c.shift)*(c.old a+1)) = 2^(c.shift+2)*(3^s*(c.value a+1)) := by
    calc
      _ = 3^s*(3^(c.shift+1)*(c.old a+1)) := by rw [pow_add,pow_succ];ring
      _ = _ := by rw [conv];ring
  rw [e1,e2]
  exact ⟨fun h => congrArg _ h.symm,fun h => (Nat.eq_of_mul_eq_mul_left pos h).symm⟩

def Edge (q b h w : ℕ) :=
  ∃ (i : Fin 6) (a s : ℕ), let c := shape i
    c.start a=q ∧ c.k+s+2=b ∧ c.h+s+1=h ∧ c.Lands a s w

theorem edge {i : Fin 6} {a s w : ℕ} (h : (shape i).Lands a s w) :
    let c := shape i
    Edge (c.start a) (c.k+s+2) (c.h+s+1) w := by
  exact ⟨i,a,s,rfl,rfl,rfl,h⟩

theorem Edge.swap {q b h w : ℕ} (e : Edge q b h w) : Swap q (b+h) w := by
  obtain ⟨i,a,s,rfl,rfl,rfl,rev⟩ := e
  rw [show (shape i).k+s+2+((shape i).h+s+1)=(shape i).time s by unfold Shape.time;omega]
  exact pair rev

theorem Edge.advance {q b h w : ℕ} (e : Edge q b h w) : 8≤b+h := by
  obtain ⟨i,a,s,rfl,rfl,rfl,_⟩ := e
  fin_cases i <;> norm_num [shape] <;> omega

theorem Edge.lift {q b h w : ℕ} (e : Edge q b h w) (z : ℕ) :
    Edge (q+2^b*z) b h (w+3^h*z) := by
  obtain ⟨i,a,s,rfl,rfl,rfl,rev⟩ := e
  let c := shape i
  change 3^s*(3^c.h*(9*a)+c.v₀+1)=2^s*(12*w+9) at rev
  refine ⟨i,a+2^(s+2)*z,s,?_,rfl,rfl,?_⟩
  · unfold Shape.start
    rw [pow_add 2 (_+_) 2,pow_add 2 c.k,pow_add 2 s]
    ring
  · unfold Shape.Lands Shape.value
    change 3^s*(3^c.h*(9*(a+2^(s+2)*z))+c.v₀+1)=2^s*(12*(w+3^(c.h+s+1)*z)+9)
    calc
      _ = 3^s*(3^c.h*(9*a)+c.v₀+1) + 2^s*(12*(3^(c.h+s+1)*z)) := by
        rw [pow_add 2 s,pow_succ 3,pow_add 3];ring
      _ = _ := by rw [rev];ring

inductive Path : ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | stop (q : ℕ) : Path q 0 0 0 q
  | step {q b h w k u v z : ℕ} : Edge q b h w → Path w k u v z →
      Path q (k+1) (b+u) (h+v) z

def Route (q k t w : ℕ) := ∃ b h, Path q k b h w ∧ t=b+h

theorem Path.lift {q k b h w : ℕ} (path : Path q k b h w) (t : ℕ) :
    Path (q+2^b*t) k b h (w+3^h*t) := by
  induction path generalizing t with
  | stop => simp only [pow_zero,one_mul];exact .stop _
  | @step q b h w k u v z e _ ih =>
    rw [pow_add 2,pow_add 3,Nat.mul_assoc,Nat.mul_assoc (3^h)]
    have rest := ih (3^h*t)
    rw [Nat.mul_left_comm (2^u),Nat.mul_left_comm (3^v)] at rest
    exact .step (e.lift _) rest

theorem Path.trans {q k b h w l d f z : ℕ} (x : Path q k b h w) (y : Path w l d f z) :
    Path q (k+l) (b+d) (h+f) z := by
  induction x with
  | stop => simpa using y
  | step e _ ih => simpa only [Nat.succ_add,Nat.add_assoc,Nat.add_succ,Nat.add_zero] using Path.step e (ih y)

/-- The two clocks advance together. Each edge exchanges the two sides. -/
theorem Path.output {q k b h w : ℕ} (p : Path q k b h w) :
    (atLeft q (b+h),atRight q (b+h)) =
      if k%2=0 then (left w,right w) else (right w,left w) := by
  induction p with
  | stop => rfl
  | @step q b h w k u v z e _ ih =>
    obtain ⟨a,d⟩ := e.swap
    rw [show b+u+(h+v)=u+v+(b+h) by omega]
    unfold atLeft atRight at *
    simp only [Function.iterate_add_apply collatzStep (u+v) (b+h),a,d]
    split_ifs at ih ⊢ <;> first | omega | exact Prod.ext (Prod.mk.inj ih).2 (Prod.mk.inj ih).1

theorem Route.output {q k t w : ℕ} (m : Route q k t w) :
    (atLeft q t,atRight q t) =
      if k%2=0 then (left w,right w) else (right w,left w) := by
  obtain ⟨b,h,p,rfl⟩ := m
  exact p.output

theorem time {q k t w : ℕ} (m : Route q k t w) : 8*k≤t := by
  obtain ⟨b,h,p,rfl⟩ := m
  induction p with
  | stop => simp
  | step e _ ih => have := e.advance;omega

/-- Existing two-family certificates keep their original times. -/
theorem of_return {q d w : ℕ} (e : Return q d w) : Route q 1 d w := by
  cases e with
  | a x s u w hx hu =>
    have hit : (shape 0).Lands x s w := by
      change 3^s*(3^1*(9*x)+8+1)=2^s*(12*w+9)
      rw [show 3^1*(9*x)+8+1=27*x+9 by ring,hx,←hu];ring
    exact ⟨_,_,.step (edge hit) (.stop _),by simp [shape];omega⟩
  | b x s u w hx hu =>
    have hit : (shape 1).Lands x s w := by
      change 3^s*(3^2*(9*x)+50+1)=2^s*(12*w+9)
      rw [show 3^2*(9*x)+50+1=81*x+51 by ring,hx,←hu];ring
    exact ⟨_,_,.step (edge hit) (.stop _),by simp [shape];omega⟩

theorem compose {q k t w j u z : ℕ} (a : Route q k t w) (b : Route w j u z) :
    Route q (k+j) (t+u) z := by
  obtain ⟨_,_,one,rfl⟩ := a
  obtain ⟨_,_,two,rfl⟩ := b
  exact ⟨_,_,one.trans two,by omega⟩

theorem of_chain {q k t w : ℕ} (p : Chain q k t w) : Route q k t w := by
  induction p with
  | stay => exact ⟨0,0,.stop _,rfl⟩
  | @cons q v w d k u e _ ih =>
    rw [Nat.add_comm k 1]
    exact compose (of_return e) ih

end CollatzMarks.Wide
