/-
# Verification

Axiom audit for a representative result from each formalized chapter.  Every
line below should report only `propext`, `Classical.choice` and `Quot.sound` —
in particular never `sorryAx`.
-/
import SpivakCalculus.Chapter01
import SpivakCalculus.Chapter02
import SpivakCalculus.TranscendenceE

namespace Spivak

#print axioms Chapter01.theorem1
#print axioms Chapter01.problem19
#print axioms Chapter01.problem21
#print axioms Chapter01.problem24_c
#print axioms Chapter02.sqrt_two_irrational
#print axioms Chapter02.problem3_d
#print axioms Chapter02.problem20
#print axioms TranscendenceE.transcendental_e

end Spivak
