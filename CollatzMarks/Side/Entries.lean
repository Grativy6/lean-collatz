import CollatzMarks.Side.Table

/-! Six complete progressions at allowance six. An ordinary
arrival on the horizon can be an unpaired odd update. -/
namespace CollatzMarks.Side.Table

def row12 : Row := ⟨12,718185430037,51,⟨9476762676643233792,6190087222680189761⟩,7,3⟩
def row13 : Row := ⟨13,3208064986133,57,⟨3998009254208864256,1458132999535285589⟩,1,1⟩
def row14 : Row := ⟨14,18611880037397,59,⟨47976111050506371072,12689236307506713941⟩,1,1⟩
def row15 : Row := ⟨15,429103322582037,57,⟨3541774862152233910272,2699684673478692774953⟩,72,29⟩
def row16 : Row := ⟨16,1816936067091477,63,⟨6908559991272917434368,2787195323385770235221⟩,1,1⟩
def row17 : Row := ⟨17,28356380777434133,61,⟨226673591177742970257408,178402921980472641266729⟩,76,31⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option Elab.async false
theorem checked12 : row12.OK := by decide +kernel
theorem checked13 : row13.OK := by decide +kernel
theorem checked14 : row14.OK := by decide +kernel
theorem checked15 : row15.OK := by decide +kernel
theorem checked16 : row16.OK := by decide +kernel
theorem checked17 : row17.OK := by decide +kernel

end CollatzMarks.Side.Table
