import CollatzMarks.Returns.ClockCheck
import CollatzMarks.Returns.SharedPoint

/-! Keep grouped clocks and the ordinary steps they actually use.
All paired times are uniform over the full lift parameter. -/
namespace CollatzMarks.NineReturns

open ClockCheck

def rightJoin (z : ℕ) := 128*(arrival z/3)+28
def rightSample (z : ℕ) := 16*arrival z+11

private theorem left_ends (z : ℕ) :
    joint z = Line.eval ⟨155065965341440159174373784,214833426474187819775176⟩ z ∧
    Roll.right (arrival z) = Line.eval ⟨19383245667680019896796723,26854178309273477471897⟩ z := by
  constructor
  · norm_num [joint,point,arrival,liftIndex,Line.eval]
    ring
  · unfold Roll.right arrival liftIndex Line.eval
    ring

private theorem left_pair (x y : Line) (z a b c n : ℕ)
    (hx : check false ⟨310131930682880318348747568,429666852948375639550352⟩
      ⟨155065965341440159174373784,214833426474187819775176⟩ a (a+1) x = true)
    (hy : check false ⟨51688655113813386391457928,71611142158062606591725⟩
      ⟨155065965341440159174373784,214833426474187819775176⟩ a (a+1) y = true)
    (gx : check true ⟨77532982670720079587186892,107416713237093909887588⟩
      ⟨19383245667680019896796723,26854178309273477471897⟩ b n x = true)
    (gy : check true ⟨51688655113813386391457928,71611142158062606591725⟩
      ⟨19383245667680019896796723,26854178309273477471897⟩ c n y = true) :
    Sharp false (x.eval z) (y.eval z) (a+1) (a+1) (a+1) (joint z) ∧
    Sharp true (x.eval z) (y.eval z) (b+1) (c+1) n (Roll.right (arrival z)) := by
  rw [(left_ends z).1,(left_ends z).2]
  exact ⟨sharp hx hy (by decide) z,sharp gx gy (by decide) z⟩

private theorem right_ends (z : ℕ) :
    rightJoin z = Line.eval ⟨275672827273671394087775616,381926091509667235155868⟩ z ∧
    rightSample z = Line.eval ⟨103377310227626772782915856,143222284316125213183451⟩ z := by
  constructor
  · norm_num [rightJoin,arrival,liftIndex,Line.eval]
    omega
  · unfold rightSample arrival liftIndex Line.eval
    ring

private theorem right_pair (x y : Line) (z a b c n : ℕ)
    (hx : check false ⟨551345654547342788175551232,763852183019334470311736⟩
      ⟨275672827273671394087775616,381926091509667235155868⟩ a (a+1) x = true)
    (hy : check false ⟨91890942424557131362591872,127308697169889078385289⟩
      ⟨275672827273671394087775616,381926091509667235155868⟩ a (a+1) y = true)
    (gx : check true ⟨137836413636835697043887808,190963045754833617577934⟩
      ⟨103377310227626772782915856,143222284316125213183451⟩ b n x = true)
    (gy : check true ⟨61260628283038087575061248,84872464779926052256859⟩
      ⟨103377310227626772782915856,143222284316125213183451⟩ c n y = true) :
    Sharp false (x.eval z) (y.eval z) (a+1) (a+1) (a+1) (rightJoin z) ∧
    Sharp true (x.eval z) (y.eval z) (b+1) (c+1) n (rightSample z) := by
  rw [(right_ends z).1,(right_ends z).2]
  exact ⟨sharp hx hy (by decide) z,sharp gx gy (by decide) z⟩

theorem origins_clocks (z : ℕ) :
    Sharp false (startH z) (startL z) 134 134 134 (joint z) ∧
    Sharp true (startH z) (startL z) 31 30 137 (Roll.right (arrival z)) := by
  have x : startH z = Line.eval ⟨32488498391005519934452616134656,45010621221571219563230641151⟩ z := by
    norm_num [Line.eval,startH,startL]
    ring
  have y : startL z = Line.eval ⟨32488498391005519934452616134656,45010621221571219563230329855⟩ z := by
    norm_num [Line.eval,startH,startL]
    ring
  rw [x,y]
  exact left_pair _ _ z 133 30 29 137
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem partners_clocks (z : ℕ) :
    Sharp false (RunPair.partner (startH z)) (RunPair.partner (startL z)) 125 125 125 (rightJoin z) ∧
    Sharp true (RunPair.partner (startH z)) (RunPair.partner (startL z)) 29 28 129 (rightSample z) := by
  have x : RunPair.partner (startH z) = Line.eval ⟨24366373793254139950839462100992,33757965916178414672422980863⟩ z := by
    norm_num [Line.eval,RunPair.partner,startH,startL]
    omega
  have y : RunPair.partner (startL z) = Line.eval ⟨24366373793254139950839462100992,33757965916178414672422747391⟩ z := by
    norm_num [Line.eval,RunPair.partner,startH,startL]
    omega
  rw [x,y]
  exact right_pair _ _ z 124 28 27 129
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lefts_clocks (z : ℕ) :
    Sharp false (Roll.left (high z)) (Roll.left (low z)) 113 113 113 (joint z) ∧
    Sharp true (Roll.left (high z)) (Roll.left (low z)) 30 29 116 (Roll.right (arrival z)) := by
  have x : Roll.left (high z) = Line.eval ⟨936725264399650852836666274480128,1297769615484647921869729555363⟩ z := by
    norm_num [Line.eval,Roll.left,high,low,liftIndex]
    ring
  have y : Roll.left (low z) = Line.eval ⟨936725264399650852836666274480128,1297769615484647921869720579915⟩ z := by
    norm_num [Line.eval,Roll.left,high,low,liftIndex]
    ring
  rw [x,y]
  exact left_pair _ _ z 112 29 28 116
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem rights_clocks (z : ℕ) :
    Sharp false (Roll.right (high z)) (Roll.right (low z)) 107 107 107 (rightJoin z) ∧
    Sharp true (Roll.right (high z)) (Roll.right (low z)) 28 27 111 (rightSample z) := by
  have x : Roll.right (high z) = Line.eval ⟨156120877399941808806111045746688,216294935914107986978288259227⟩ z := by
    norm_num [Line.eval,Roll.right,high,low,liftIndex]
    ring
  have y : Roll.right (low z) = Line.eval ⟨156120877399941808806111045746688,216294935914107986978286763319⟩ z := by
    norm_num [Line.eval,Roll.right,high,low,liftIndex]
    ring
  rw [x,y]
  exact right_pair _ _ z 106 27 26 111
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem senders_clocks (z : ℕ) :
    Sharp false (high z) (low z) 108 108 108 (rightJoin z) ∧
    Sharp true (high z) (low z) 27 27 112 (rightSample z) := by
  have x : high z = Line.eval ⟨52040292466647269602037015248896,72098311971369328992762753075⟩ z := by
    norm_num [Line.eval,high,low,liftIndex]
    ring
  have y : low z = Line.eval ⟨52040292466647269602037015248896,72098311971369328992762254439⟩ z := by
    norm_num [Line.eval,high,low,liftIndex]
    ring
  rw [x,y]
  exact right_pair _ _ z 107 26 26 112
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)


end CollatzMarks.NineReturns
