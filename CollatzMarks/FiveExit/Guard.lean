import CollatzMarks.FiveExit.Route

/-! Each proof covers every smaller visitor, with arbitrary
halving count. The first two observations separate the immediate
one-step entries. The other guards cover both successor ticks. -/
namespace CollatzMarks.FiveExit.Fork
open Beyond Entrance
variable {n k m d : ℕ}

theorem stay_odd (c : Track n k m) (hi : 10≤k) (r : m%2=1) (b : Band n n d 8 12) :
    Clear n d (12*k+15) :=
  ((start c).pair (by omega)).guard c b 11 117973 229 6 10 hi
    (by norm_num [code];omega) (.inr (by omega)) (by decide +kernel)

theorem stay_even (c : Track n k m) (hi : 12≤k) (r : m%4=2) (b : Band n n d 8 12) :
    Clear n d (12*k+15) :=
  (((start c).half (by omega)).half (by omega)).guard c b 12 71 57 3 12 hi
    (by norm_num [code];omega) (.inr (by omega)) (by decide +kernel)

theorem zero (c : Track n k m) (hi : 10≤k) (r : m%4=0) (b : Band n n d 8 12) :
    Clear n d (12*k+16) :=
  (((start c).half (by omega)).pair (by omega)).guard c b 12 235733 116 3 10 hi
    (by norm_num [code];omega) (.inr (by omega)) (by decide +kernel)

theorem one (c : Track n k m) (hi : 10≤k) (r : m%4=1) (b : Band n n d 8 12) :
    Clear n d (12*k+16) := by
  have later := (((start c).pair (by omega)).pair (by omega)).guard c b 12 589439 336 8 10 hi
    (by norm_num [code];omega) (.inr (by omega)) (by decide +kernel)
  exact later.earlier (by omega)

theorem seven (c : Track n k m) (hi : 10≤k) (r : m%8=7) (b : Band n n d 8 12) :
    Clear n d (12*k+16) :=
  (((start c).pair (by omega)).half (by omega)).guard c b 12 117973 115 3 10 hi
    (by norm_num [code];omega) (.inl (by omega)) (by decide +kernel)

theorem three (c : Track n k m) (hi : 11≤k) (r : m%8=3) (b : Band n n d 8 12) :
    Clear n d (12*k+16) := by
  have p := ((start c).pair (by omega)).half (by omega)
  have later := (p.half (by omega)).guard c b 13 117973 83 3 11 hi
    (by norm_num [code];omega) (.inr (by omega)) (by decide +kernel)
  exact later.earlier (by omega)

theorem two (c : Track n k m) (hi : 12≤k) (r : m%8=2) (b : Band n n d 8 12) :
    Clear n d (12*k+16) := by
  have p := ((start c).half (by omega)).half (by omega)
  have later := (p.pair (by omega)).guard c b 13 471253 116 5 12 hi
    (by norm_num [code];omega) (.inr (by omega)) (by decide +kernel)
  exact later.earlier (by omega)

theorem six (c : Track n k m) (hi : 12≤k) (r : m%16=6) (b : Band n n d 8 12) :
    Clear n d (12*k+16) := by
  have p := ((start c).half (by omega)).half (by omega)
  exact (p.half (by omega)).guard c b 13 71 29 2 12 hi
    (by norm_num [code];omega) (.inl (by omega)) (by decide +kernel)

theorem fourteen (c : Track n k m) (hi : 15≤k) (r : m%16=14) (b : Band n n d 8 12) :
    Clear n d (12*k+16) := by
  have p := (((start c).half (by omega)).half (by omega)).half (by omega)
  have later := (p.half (by omega)).guard c b 14 71 149 5 15 hi
    (by norm_num [code];omega) (.inr (by omega)) (by decide +kernel)
  exact later.earlier (by omega)

end CollatzMarks.FiveExit.Fork
