import CollatzMarks.Mirror.Residue

/-! Partition the ordinary inverse calculation before asking the
kernel to decide the leaves. The split changes peak memory only. -/
namespace CollatzMarks.Mirror

private theorem fork {f b k : ℕ}
    (even : possible f (2*b) (k+1)=false)
    (odd : b%6=4 → possible f (b/3) k=false) :
    possible (f+1) b (k+1)=false := by
  rw [possible,if_neg (Nat.succ_ne_zero k)]
  split
  · rfl
  by_cases e : b%6=4
  · simp [e,odd e,even]
  simp [e,even]

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

private theorem part0 : possible 81 7126446290679517184 32=false := by decide +kernel
private theorem part1 : possible 81 1187741048446586197 31=false := by decide +kernel
private theorem part2 : possible 83 296935262111646549 31=false := by decide +kernel
private theorem part3 : possible 81 1187741048446586192 31=false := by decide +kernel
private theorem part4 : possible 77 3167309462524229840 30=false := by decide +kernel
private theorem part5 : possible 75 2111539641682819892 29=false := by decide +kernel
private theorem part6 : possible 71 5630772377820853040 28=false := by decide +kernel
private theorem part7 : possible 69 3753848251880568692 27=false := by decide +kernel
private theorem part8 : possible 69 625641375313428115 26=false := by decide +kernel
private theorem part9 : possible 73 234615515742535543 27=false := by decide +kernel
private theorem part10 : possible 76 1055769820841409944 29=false := by decide +kernel
private theorem part11 : possible 72 2815386188910426512 28=false := by decide +kernel
private theorem part12 : possible 72 469231031485071085 27=false := by decide +kernel
private theorem part13 : possible 74 117307757871267771 27=false := by decide +kernel
private theorem part14 : possible 76 6334618925048459648 30=false := by decide +kernel
private theorem part15 : possible 76 1055769820841409941 29=false := by decide +kernel
private theorem part16 : possible 78 263942455210352485 29=false := by decide +kernel
private theorem part17 : possible 80 65985613802588121 29=false := by decide +kernel
private theorem part18 : possible 80 2375482096893172352 31=false := by decide +kernel
private theorem part19 : possible 78 1583654731262114900 30=false := by decide +kernel
private theorem part20 : possible 74 4223079283365639728 29=false := by decide +kernel
private theorem part21 : possible 74 703846547227606621 28=false := by decide +kernel
private theorem part22 : possible 76 175961636806901655 28=false := by decide +kernel
private theorem part23 : possible 79 791827365631057448 30=false := by decide +kernel
private theorem part24 : possible 75 2111539641682819856 29=false := by decide +kernel
private theorem part25 : possible 75 351923273613803309 28=false := by decide +kernel
private theorem part26 : possible 74 703846547227606616 28=false := by decide +kernel
private theorem part27 : possible 69 3753848251880568608 27=false := by decide +kernel
private theorem part28 : possible 69 625641375313428101 26=false := by decide +kernel
private theorem part29 : possible 71 156410343828357025 26=false := by decide +kernel
private theorem part30 : possible 84 24744605175970545 30=false := by decide +kernel
private theorem part31 : possible 89 4639613470494477 31=false := by decide +kernel

theorem screened_blocked : possible 91 6959420205741716 32=false :=
  (fork (b:=6959420205741716) (fork (b:=13918840411483432) (fork (b:=27837680822966864) (fork (b:=55675361645933728) (fork (b:=111350723291867456) (fork (b:=222701446583734912) (fork (b:=445402893167469824) (fork (b:=890805786334939648) (fork (b:=1781611572669879296) (fork (b:=3563223145339758592) part0
                      (fun _ => part1))
                    (fun h => False.elim ((by decide : 1781611572669879296%6≠4) h)))
                  (fun _ => part2))
                (fun h => False.elim ((by decide : 445402893167469824%6≠4) h)))
              (fun _ => (fork (b:=74233815527911637) (fork (b:=148467631055823274) (fork (b:=296935262111646548) (fork (b:=593870524223293096) part3
                      (fun _ => (fork (b:=197956841407764365) (fork (b:=395913682815528730) (fork (b:=791827365631057460) (fork (b:=1583654731262114920) part4
                              (fun _ => (fork (b:=527884910420704973) (fork (b:=1055769820841409946) part5
                                  (fun _ => (fork (b:=351923273613803315) (fork (b:=703846547227606630) (fork (b:=1407693094455213260) (fork (b:=2815386188910426520) part6
                                          (fun _ => (fork (b:=938462062970142173) (fork (b:=1876924125940284346) part7
                                              (fun _ => part8))
                                            (fun h => False.elim ((by decide : 938462062970142173%6≠4) h)))))
                                        (fun h => False.elim ((by decide : 1407693094455213260%6≠4) h)))
                                      (fun _ => part9))
                                    (fun h => False.elim ((by decide : 351923273613803315%6≠4) h)))))
                                (fun h => False.elim ((by decide : 527884910420704973%6≠4) h)))))
                            (fun h => False.elim ((by decide : 791827365631057460%6≠4) h)))
                          (fun _ => (fork (b:=131971227605176243) (fork (b:=263942455210352486) (fork (b:=527884910420704972) part10
                                (fun _ => (fork (b:=175961636806901657) (fork (b:=351923273613803314) (fork (b:=703846547227606628) (fork (b:=1407693094455213256) part11
                                        (fun _ => part12))
                                      (fun h => False.elim ((by decide : 703846547227606628%6≠4) h)))
                                    (fun _ => part13))
                                  (fun h => False.elim ((by decide : 175961636806901657%6≠4) h)))))
                              (fun h => False.elim ((by decide : 263942455210352486%6≠4) h)))
                            (fun h => False.elim ((by decide : 131971227605176243%6≠4) h)))))
                        (fun h => False.elim ((by decide : 197956841407764365%6≠4) h)))))
                    (fun h => False.elim ((by decide : 296935262111646548%6≠4) h)))
                  (fun _ => (fork (b:=49489210351941091) (fork (b:=98978420703882182) (fork (b:=197956841407764364) (fork (b:=395913682815528728) (fork (b:=791827365631057456) (fork (b:=1583654731262114912) (fork (b:=3167309462524229824) part14
                                (fun _ => part15))
                              (fun h => False.elim ((by decide : 1583654731262114912%6≠4) h)))
                            (fun _ => part16))
                          (fun h => False.elim ((by decide : 395913682815528728%6≠4) h)))
                        (fun _ => part17))
                      (fun h => False.elim ((by decide : 98978420703882182%6≠4) h)))
                    (fun h => False.elim ((by decide : 49489210351941091%6≠4) h)))))
                (fun h => False.elim ((by decide : 74233815527911637%6≠4) h)))))
            (fun h => False.elim ((by decide : 111350723291867456%6≠4) h)))
          (fun _ => (fork (b:=18558453881977909) (fork (b:=37116907763955818) (fork (b:=74233815527911636) (fork (b:=148467631055823272) (fork (b:=296935262111646544) (fork (b:=593870524223293088) (fork (b:=1187741048446586176) part18
                        (fun _ => (fork (b:=395913682815528725) (fork (b:=791827365631057450) part19
                            (fun _ => (fork (b:=263942455210352483) (fork (b:=527884910420704966) (fork (b:=1055769820841409932) (fork (b:=2111539641682819864) part20
                                    (fun _ => part21))
                                  (fun h => False.elim ((by decide : 1055769820841409932%6≠4) h)))
                                (fun _ => part22))
                              (fun h => False.elim ((by decide : 263942455210352483%6≠4) h)))))
                          (fun h => False.elim ((by decide : 395913682815528725%6≠4) h)))))
                      (fun h => False.elim ((by decide : 593870524223293088%6≠4) h)))
                    (fun _ => (fork (b:=98978420703882181) (fork (b:=197956841407764362) (fork (b:=395913682815528724) part23
                          (fun _ => (fork (b:=131971227605176241) (fork (b:=263942455210352482) (fork (b:=527884910420704964) (fork (b:=1055769820841409928) part24
                                  (fun _ => part25))
                                (fun h => False.elim ((by decide : 527884910420704964%6≠4) h)))
                              (fun _ => (fork (b:=87980818403450827) (fork (b:=175961636806901654) (fork (b:=351923273613803308) part26
                                    (fun _ => (fork (b:=117307757871267769) (fork (b:=234615515742535538) (fork (b:=469231031485071076) (fork (b:=938462062970142152) (fork (b:=1876924125940284304) part27
                                              (fun _ => part28))
                                            (fun h => False.elim ((by decide : 938462062970142152%6≠4) h)))
                                          (fun _ => part29))
                                        (fun h => False.elim ((by decide : 234615515742535538%6≠4) h)))
                                      (fun h => False.elim ((by decide : 117307757871267769%6≠4) h)))))
                                  (fun h => False.elim ((by decide : 175961636806901654%6≠4) h)))
                                (fun h => False.elim ((by decide : 87980818403450827%6≠4) h)))))
                            (fun h => False.elim ((by decide : 131971227605176241%6≠4) h)))))
                        (fun h => False.elim ((by decide : 197956841407764362%6≠4) h)))
                      (fun h => False.elim ((by decide : 98978420703882181%6≠4) h)))))
                  (fun h => False.elim ((by decide : 148467631055823272%6≠4) h)))
                (fun _ => part30))
              (fun h => False.elim ((by decide : 37116907763955818%6≠4) h)))
            (fun h => False.elim ((by decide : 18558453881977909%6≠4) h)))))
        (fun h => False.elim ((by decide : 27837680822966864%6≠4) h)))
      (fun _ => part31))
    (fun h => False.elim ((by decide : 6959420205741716%6≠4) h)))

end CollatzMarks.Mirror
