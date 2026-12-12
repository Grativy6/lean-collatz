import CollatzMarks.Ternary.Columns
namespace CollatzMarks.TernaryPrice
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

theorem at0 : fresh 0=[] := by decide +kernel
theorem at1 : fresh 1=[2,8] := by decide +kernel
theorem at2 : fresh 2=[22,13] := by decide +kernel
theorem at3 : fresh 3=[] := by decide +kernel
theorem at4 : fresh 4=[10,91] := by decide +kernel
theorem at5 : fresh 5=[] := by decide +kernel
theorem at6 : fresh 6=[2062,1333,1891,1162,1139,410] := by decide +kernel
theorem at7 : fresh 7=[3277,1090,5545,3358,919,5293,3187,1000,4699,2512,4135,1948,2354,167,4622,2435,6134,3947,4955,2768,5032,2845,6544,4357,5365,3178,2392,205] := by decide +kernel
theorem at8 : fresh 8=[] := by decide +kernel
end CollatzMarks.TernaryPrice
