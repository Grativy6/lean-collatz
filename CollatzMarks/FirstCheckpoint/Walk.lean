import CollatzMarks.FirstCheckpoint.Tree

/-! A finite certificate for every lift of one input line. The incoming
clock starts at zero. For a checkpoint it is split into three direct
comparisons and a search from its third iterate. -/
namespace CollatzMarks.FirstCheckpoint
open Route AfterTurn

def MarkedClear (n T J : ℕ) : Prop :=
  ∀ p<n, p%12=5 → ∀ i≤T, ∀ j≤J, (collatzStep^[i]) n≠(collatzStep^[j]) p

def bound (n : Line) : Line := ⟨3*(n.stride/4),(3*n.start-1)/4⟩

def first (n x : Line) :=
  below n x && ((x.stride%2==0 && x.start%2==1) ||
    (3*n.start≤x.start && 3*n.stride≤x.stride) ||
    (x.stride%36==0 && x.start%36!=16 && 3*n.start≤2*x.start && 3*n.stride≤2*x.stride))

def early (n x : ℕ) : Prop :=
  ∀ p<n, p%12=5 → ∀ j<3, (collatzStep^[j]) p≠x

variable {n l x : Line} {q T h : ℕ} {mark : Bool}

theorem first_ok (ok : first n x=true) : early (n.value q) (x.value q) := by
  intro p lt res j cap hit
  have one : collatzStep p=3*p+1 := by rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  have two : (collatzStep^[2]) p=(3*p+1)/2 := by
    change collatzStep (collatzStep p)=_
    rw [one,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
  rw [first,Bool.and_eq_true] at ok
  have lower := read_le ok.1 q
  have cond : x.value q%2=1 ∨ 3*n.value q≤x.value q ∨
      x.value q%36≠16 ∧ 3*n.value q≤2*x.value q := by
    have test := ok.2
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at test
    rcases test with (odd|⟨a,b⟩)|⟨⟨⟨m,r⟩,a⟩,b⟩
    · exact .inl ((flag odd.1 q).trans odd.2)
    · right;left
      have mul := Nat.mul_le_mul_right q b
      unfold Line.value
      rw [Nat.mul_add,←Nat.mul_assoc]
      omega
    right;right
    refine ⟨by rw [flag m];exact r,?_⟩
    have mul := Nat.mul_le_mul_right q b
    unfold Line.value
    rw [Nat.mul_add,Nat.mul_add 2,←Nat.mul_assoc,←Nat.mul_assoc 2];omega
  interval_cases j
  · rw [Function.iterate_zero_apply] at hit;omega
  · rw [Function.iterate_one,one] at hit;omega
  rw [two] at hit;omega

/-- Only the new incoming branch needs checking on a forward step. -/
def walk (mark : Bool) (n l : Line) (h : ℕ) : ℕ → Line → Bool
  | 0,_ => true
  | t+1,x => x.stride%2==0 && (!mark || first n (step x)) &&
      other mark l h x && walk mark n l h t (step x)

def pass (mark : Bool) (n l : Line) (T h : ℕ) :=
  (!mark || first n n) && tree mark l (h+1) n && walk mark n l h T n

theorem travel {J : ℕ} (cur : SafeAt mark l x q J)
    (limit : J≤h+1+(if mark then 3 else 0)) (small : mark=true → first n x=true)
    (ok : walk mark n l h T x=true) :
    ∀ i≤T, ∃ y : Line, SafeAt mark l y q J ∧ (mark=true → first n y=true) ∧
      ∀ q, (collatzStep^[i]) (x.value q)=y.value q := by
  induction T generalizing x with
  | zero =>
    intro i le
    exact ⟨x,cur,small,fun _ => by rw [show i=0 by omega];rfl⟩
  | succ t ih =>
    simp only [walk,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨even,prior⟩,test⟩,rest⟩ := ok
    have next := forward cur limit even test
    have yes : mark=true → first n (step x)=true := by intro e;simpa [e] using prior
    rintro (_|i) le
    · exact ⟨x,cur,small,fun _ => rfl⟩
    obtain ⟨y,good,checked,eq⟩ := ih next yes rest i (by omega)
    exact ⟨y,good,checked,fun q => by rw [Function.iterate_succ_apply,←read_step even,eq]⟩

theorem ordinary (ok : pass false n n T h=true) (q : ℕ) : Clear (n.value q) T (h+1) := by
  simp only [pass,Bool.and_eq_true] at ok
  intro p small i li j lj meet
  obtain ⟨y,safe,_,eq⟩ := travel (J:=h+1) (q:=q)
    (fun p lt yes j cap => tree_ok ok.1.2 q p lt yes j (by simpa using cap))
    (by simp) (by simp) ok.2 i li
  exact safe p small (by simp [accepts]) j (by simpa using lj) (meet.symm.trans (eq q))

theorem read_checkpoint {p j J : ℕ} (res : n.start%4=3) (step4 : n.stride%4=0)
    (safe : SafeAt true (bound n) x q J) (test : first n x=true)
    (small : p<n.value q) (digit : p%12=5) (lj : j≤J) (endpt : (collatzStep^[j]) p=x.value q) : False := by
  by_cases low : j<3
  · exact first_ok test p small digit j low endpt
  obtain ⟨a,rfl⟩ : ∃ a, p=12*a+5 := ⟨p/12,by omega⟩
  have third : (collatzStep^[3]) (12*a+5)=9*a+4 := by
    rw [show 12*a+5=4*(3*a+1)+1 by ring,three_steps_four_one];ring
  have less : 9*a+4<(bound n).value q := by
    have e : n.stride*q=4*(n.stride/4*q) := by
      rw [←Nat.mul_assoc,show 4*(n.stride/4)=n.stride by omega]
    unfold Line.value at small
    simp only [bound,Line.value,Nat.mul_assoc]
    omega
  apply safe _ less (by unfold accepts;omega) (j-3) (by simp;omega)
  rw [←third,←Function.iterate_add_apply,Nat.sub_add_cancel (by omega),endpt]

theorem checkpoint (res : n.start%4=3) (step4 : n.stride%4=0)
    (ok : pass true n (bound n) T h=true) (q : ℕ) :
    MarkedClear (n.value q) T (h+4) := by
  simp only [pass,Bool.and_eq_true] at ok
  intro p small digit i li j lj meet
  obtain ⟨y,safe,test,eq⟩ := travel (J:=h+4) (q:=q)
    (fun p lt yes j cap => tree_ok ok.1.2 q p lt yes j (by simp at cap;omega))
    (by simp) (by simpa using ok.1.1) ok.2 i li
  exact read_checkpoint res step4 safe (test rfl) small digit lj (meet.symm.trans (eq q))

end CollatzMarks.FirstCheckpoint
