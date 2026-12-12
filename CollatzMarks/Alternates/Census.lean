import CollatzMarks.Alternates.Roots

/-! Exact 92-step suffixes. The untrusted generator only chooses
where to split. Lean evaluates every leaf and recombines the results. -/
namespace CollatzMarks.Alternates

private theorem fork (t b k : ℕ) {l r : List ℕ}
    (valid : ¬(t+2<2*(k+1) ∨ b%3=0)) (test : b%6=4)
    (left : roots t (2*b) (k+1)=l) (right : roots t (b/3) k=r) :
    roots (t+1) b (k+1)=l++r := by
  rw [roots,if_neg (Nat.succ_ne_zero _),if_neg valid,if_pos test,Nat.add_sub_cancel,left,right]

private theorem single (t b k : ℕ) {l : List ℕ}
    (valid : ¬(t+2<2*(k+1) ∨ b%3=0)) (test : b%6≠4)
    (left : roots t (2*b) (k+1)=l) : roots (t+1) b (k+1)=l := by
  rw [roots,if_neg (Nat.succ_ne_zero _),if_neg valid,if_neg test,left,List.append_nil]

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
set_option Elab.async false

private theorem row0 : roots 82 7126446290679517184 32=[] := by decide +kernel
private theorem row1 : roots 79 9501928387572689576 31=[] := by decide +kernel
private theorem row2 : roots 79 1583654731262114929 30=[] := by decide +kernel
private theorem row3 : roots 84 296935262111646549 31=[] := by decide +kernel
private theorem row4 : roots 78 19003856775145379072 31=[] := by decide +kernel
private theorem row5 : roots 78 3167309462524229845 30=[] := by decide +kernel
private theorem row6 : roots 80 791827365631057461 30=[] := by decide +kernel
private theorem row7 : roots 78 3167309462524229840 30=[] := by decide +kernel
private theorem row8 : roots 76 2111539641682819892 29=[] := by decide +kernel
private theorem row9 : roots 72 5630772377820853040 28=[] := by decide +kernel
private theorem row10 : roots 70 3753848251880568692 27=[4330047380523476393] := by decide +kernel
private theorem row11 : roots 67 5005131002507424920 26=[] := by decide +kernel
private theorem row12 : roots 65 3336754001671616612 25=[] := by decide +kernel
private theorem row13 : roots 65 556125666945269435 24=[] := by decide +kernel
private theorem row14 : roots 74 234615515742535543 27=[] := by decide +kernel
private theorem row15 : roots 77 1055769820841409944 29=[] := by decide +kernel
private theorem row16 : roots 73 2815386188910426512 28=[] := by decide +kernel
private theorem row17 : roots 70 3753848251880568680 27=[] := by decide +kernel
private theorem row18 : roots 68 2502565501253712452 26=[4330047380523476383,4330047380523476379] := by decide +kernel
private theorem row19 : roots 68 417094250208952075 25=[] := by decide +kernel
private theorem row20 : roots 75 117307757871267771 27=[] := by decide +kernel
private theorem row21 : roots 77 6334618925048459648 30=[] := by decide +kernel
private theorem row22 : roots 75 4223079283365639764 29=[] := by decide +kernel
private theorem row23 : roots 75 703846547227606627 28=[] := by decide +kernel
private theorem row24 : roots 74 8446158566731279520 29=[] := by decide +kernel
private theorem row25 : roots 74 1407693094455213253 28=[] := by decide +kernel
private theorem row26 : roots 76 351923273613803313 28=[] := by decide +kernel
private theorem row27 : roots 81 65985613802588121 29=[] := by decide +kernel
private theorem row28 : roots 81 2375482096893172352 31=[] := by decide +kernel
private theorem row29 : roots 79 1583654731262114900 30=[] := by decide +kernel
private theorem row30 : roots 75 4223079283365639728 29=[] := by decide +kernel
private theorem row31 : roots 72 5630772377820852968 28=[] := by decide +kernel
private theorem row32 : roots 72 938462062970142161 27=[] := by decide +kernel
private theorem row33 : roots 77 175961636806901655 28=[] := by decide +kernel
private theorem row34 : roots 76 12669237850096919168 30=[] := by decide +kernel
private theorem row35 : roots 76 2111539641682819861 29=[] := by decide +kernel
private theorem row36 : roots 78 527884910420704965 29=[] := by decide +kernel
private theorem row37 : roots 76 2111539641682819856 29=[] := by decide +kernel
private theorem row38 : roots 72 5630772377820852944 28=[] := by decide +kernel
private theorem row39 : roots 72 938462062970142157 27=[] := by decide +kernel
private theorem row40 : roots 74 234615515742535539 27=[] := by decide +kernel
private theorem row41 : roots 73 2815386188910426464 28=[] := by decide +kernel
private theorem row42 : roots 73 469231031485071077 27=[] := by decide +kernel
private theorem row43 : roots 70 3753848251880568608 27=[] := by decide +kernel
private theorem row44 : roots 68 2502565501253712404 26=[] := by decide +kernel
private theorem row45 : roots 66 1668377000835808268 25=[] := by decide +kernel
private theorem row46 : roots 64 1112251333890538844 24=[] := by decide +kernel
private theorem row47 : roots 64 185375222315089807 23=[] := by decide +kernel
private theorem row48 : roots 69 1251282750626856200 26=[] := by decide +kernel
private theorem row49 : roots 67 834188500417904132 25=[] := by decide +kernel
private theorem row50 : roots 67 139031416736317355 24=[] := by decide +kernel
private theorem row51 : roots 85 24744605175970545 30=[] := by decide +kernel
private theorem row52 : roots 90 4639613470494477 31=[] := by decide +kernel

theorem three_roots : roots 92 6959420205741716 32=
    [4330047380523476393,4330047380523476383,4330047380523476379] :=
  (single 91 6959420205741716 31 (by decide) (by decide)
    (fork 90 13918840411483432 31 (by decide) (by decide)
      (single 89 27837680822966864 31 (by decide) (by decide)
        (fork 88 55675361645933728 31 (by decide) (by decide)
          (single 87 111350723291867456 31 (by decide) (by decide)
            (fork 86 222701446583734912 31 (by decide) (by decide)
              (single 85 445402893167469824 31 (by decide) (by decide)
                (fork 84 890805786334939648 31 (by decide) (by decide)
                  (single 83 1781611572669879296 31 (by decide) (by decide)
                    (fork 82 3563223145339758592 31 (by decide) (by decide)
                      row0
                      (single 81 1187741048446586197 30 (by decide) (by decide)
                        (single 80 2375482096893172394 30 (by decide) (by decide)
                          (fork 79 4750964193786344788 30 (by decide) (by decide)
                            row1
                            row2)))))
                  row3))
              (single 85 74233815527911637 30 (by decide) (by decide)
                (fork 84 148467631055823274 30 (by decide) (by decide)
                  (single 83 296935262111646548 30 (by decide) (by decide)
                    (fork 82 593870524223293096 30 (by decide) (by decide)
                      (single 81 1187741048446586192 30 (by decide) (by decide)
                        (fork 80 2375482096893172384 30 (by decide) (by decide)
                          (single 79 4750964193786344768 30 (by decide) (by decide)
                            (fork 78 9501928387572689536 30 (by decide) (by decide)
                              row4
                              row5))
                          row6))
                      (single 81 197956841407764365 29 (by decide) (by decide)
                        (fork 80 395913682815528730 29 (by decide) (by decide)
                          (single 79 791827365631057460 29 (by decide) (by decide)
                            (fork 78 1583654731262114920 29 (by decide) (by decide)
                              row7
                              (single 77 527884910420704973 28 (by decide) (by decide)
                                (fork 76 1055769820841409946 28 (by decide) (by decide)
                                  row8
                                  (single 75 351923273613803315 27 (by decide) (by decide)
                                    (fork 74 703846547227606630 27 (by decide) (by decide)
                                      (single 73 1407693094455213260 27 (by decide) (by decide)
                                        (fork 72 2815386188910426520 27 (by decide) (by decide)
                                          row9
                                          (single 71 938462062970142173 26 (by decide) (by decide)
                                            (fork 70 1876924125940284346 26 (by decide) (by decide)
                                              row10
                                              (single 69 625641375313428115 25 (by decide) (by decide)
                                                (single 68 1251282750626856230 25 (by decide) (by decide)
                                                  (fork 67 2502565501253712460 25 (by decide) (by decide)
                                                    row11
                                                    (single 66 834188500417904153 24 (by decide) (by decide)
                                                      (fork 65 1668377000835808306 24 (by decide) (by decide)
                                                        row12
                                                        row13)))))))))
                                      row14))))))
                          (single 79 131971227605176243 28 (by decide) (by decide)
                            (single 78 263942455210352486 28 (by decide) (by decide)
                              (fork 77 527884910420704972 28 (by decide) (by decide)
                                row15
                                (single 76 175961636806901657 27 (by decide) (by decide)
                                  (fork 75 351923273613803314 27 (by decide) (by decide)
                                    (single 74 703846547227606628 27 (by decide) (by decide)
                                      (fork 73 1407693094455213256 27 (by decide) (by decide)
                                        row16
                                        (single 72 469231031485071085 26 (by decide) (by decide)
                                          (single 71 938462062970142170 26 (by decide) (by decide)
                                            (fork 70 1876924125940284340 26 (by decide) (by decide)
                                              row17
                                              (single 69 625641375313428113 25 (by decide) (by decide)
                                                (fork 68 1251282750626856226 25 (by decide) (by decide)
                                                  row18
                                                  row19)))))))
                                    row20)))))))))
                  (single 83 49489210351941091 29 (by decide) (by decide)
                    (single 82 98978420703882182 29 (by decide) (by decide)
                      (fork 81 197956841407764364 29 (by decide) (by decide)
                        (single 80 395913682815528728 29 (by decide) (by decide)
                          (fork 79 791827365631057456 29 (by decide) (by decide)
                            (single 78 1583654731262114912 29 (by decide) (by decide)
                              (fork 77 3167309462524229824 29 (by decide) (by decide)
                                row21
                                (single 76 1055769820841409941 28 (by decide) (by decide)
                                  (fork 75 2111539641682819882 28 (by decide) (by decide)
                                    row22
                                    row23))))
                            (single 78 263942455210352485 28 (by decide) (by decide)
                              (single 77 527884910420704970 28 (by decide) (by decide)
                                (fork 76 1055769820841409940 28 (by decide) (by decide)
                                  (single 75 2111539641682819880 28 (by decide) (by decide)
                                    (fork 74 4223079283365639760 28 (by decide) (by decide)
                                      row24
                                      row25))
                                  row26)))))
                        row27)))))))
          (single 87 18558453881977909 30 (by decide) (by decide)
            (single 86 37116907763955818 30 (by decide) (by decide)
              (fork 85 74233815527911636 30 (by decide) (by decide)
                (single 84 148467631055823272 30 (by decide) (by decide)
                  (fork 83 296935262111646544 30 (by decide) (by decide)
                    (single 82 593870524223293088 30 (by decide) (by decide)
                      (fork 81 1187741048446586176 30 (by decide) (by decide)
                        row28
                        (single 80 395913682815528725 29 (by decide) (by decide)
                          (fork 79 791827365631057450 29 (by decide) (by decide)
                            row29
                            (single 78 263942455210352483 28 (by decide) (by decide)
                              (fork 77 527884910420704966 28 (by decide) (by decide)
                                (single 76 1055769820841409932 28 (by decide) (by decide)
                                  (fork 75 2111539641682819864 28 (by decide) (by decide)
                                    row30
                                    (single 74 703846547227606621 27 (by decide) (by decide)
                                      (single 73 1407693094455213242 27 (by decide) (by decide)
                                        (fork 72 2815386188910426484 27 (by decide) (by decide)
                                          row31
                                          row32)))))
                                row33))))))
                    (single 82 98978420703882181 29 (by decide) (by decide)
                      (single 81 197956841407764362 29 (by decide) (by decide)
                        (fork 80 395913682815528724 29 (by decide) (by decide)
                          (single 79 791827365631057448 29 (by decide) (by decide)
                            (fork 78 1583654731262114896 29 (by decide) (by decide)
                              (single 77 3167309462524229792 29 (by decide) (by decide)
                                (fork 76 6334618925048459584 29 (by decide) (by decide)
                                  row34
                                  row35))
                              row36))
                          (single 79 131971227605176241 28 (by decide) (by decide)
                            (fork 78 263942455210352482 28 (by decide) (by decide)
                              (single 77 527884910420704964 28 (by decide) (by decide)
                                (fork 76 1055769820841409928 28 (by decide) (by decide)
                                  row37
                                  (single 75 351923273613803309 27 (by decide) (by decide)
                                    (fork 74 703846547227606618 27 (by decide) (by decide)
                                      (single 73 1407693094455213236 27 (by decide) (by decide)
                                        (fork 72 2815386188910426472 27 (by decide) (by decide)
                                          row38
                                          row39))
                                      row40))))
                              (single 77 87980818403450827 27 (by decide) (by decide)
                                (single 76 175961636806901654 27 (by decide) (by decide)
                                  (fork 75 351923273613803308 27 (by decide) (by decide)
                                    (single 74 703846547227606616 27 (by decide) (by decide)
                                      (fork 73 1407693094455213232 27 (by decide) (by decide)
                                        row41
                                        row42))
                                    (single 74 117307757871267769 26 (by decide) (by decide)
                                      (single 73 234615515742535538 26 (by decide) (by decide)
                                        (fork 72 469231031485071076 26 (by decide) (by decide)
                                          (single 71 938462062970142152 26 (by decide) (by decide)
                                            (fork 70 1876924125940284304 26 (by decide) (by decide)
                                              row43
                                              (single 69 625641375313428101 25 (by decide) (by decide)
                                                (fork 68 1251282750626856202 25 (by decide) (by decide)
                                                  row44
                                                  (single 67 417094250208952067 24 (by decide) (by decide)
                                                    (fork 66 834188500417904134 24 (by decide) (by decide)
                                                      row45
                                                      (single 65 278062833472634711 23 (by decide) (by decide)
                                                        (fork 64 556125666945269422 23 (by decide) (by decide)
                                                          row46
                                                          row47))))))))
                                          (single 71 156410343828357025 25 (by decide) (by decide)
                                            (single 70 312820687656714050 25 (by decide) (by decide)
                                              (fork 69 625641375313428100 25 (by decide) (by decide)
                                                row48
                                                (single 68 208547125104476033 24 (by decide) (by decide)
                                                  (fork 67 417094250208952066 24 (by decide) (by decide)
                                                    row49
                                                    row50))))))))))))))))))
                row51)))))
      row52))

end CollatzMarks.Alternates
