/-
# Verification

Axiom audit for a representative result from each formalized chapter.  Every
line should report only `propext`, `Classical.choice` and `Quot.sound` — never
`sorryAx`.
-/
import SpivakCalculus.Chapter01
import SpivakCalculus.Chapter02
import SpivakCalculus.Chapter03
import SpivakCalculus.Chapter04
import SpivakCalculus.Chapter05
import SpivakCalculus.Chapter05Problems
import SpivakCalculus.Chapter06
import SpivakCalculus.Chapter07
import SpivakCalculus.Chapter08
import SpivakCalculus.Chapter08Problems
import SpivakCalculus.Chapter09
import SpivakCalculus.Chapter10
import SpivakCalculus.Chapter10Problems
import SpivakCalculus.Chapter11
import SpivakCalculus.Chapter11Problems
import SpivakCalculus.Chapter11Appendix
import SpivakCalculus.Chapter12
import SpivakCalculus.Chapter12Problems
import SpivakCalculus.Chapter12Appendix
import SpivakCalculus.Chapter14Problems
import SpivakCalculus.TranscendenceE

namespace Spivak

#print axioms Chapter01.theorem1
#print axioms Chapter01.problem21
#print axioms Chapter02.sqrt_two_irrational
#print axioms Chapter02.problem18_b
#print axioms Chapter02.problem20
#print axioms Chapter03.exists_even_add_odd
#print axioms Chapter04.quadratic_min
#print axioms Chapter05.theorem1
#print axioms Chapter03.problem17
#print axioms Chapter03.problem20_b
#print axioms Chapter03.problem6_b
#print axioms Chapter03.kpair_inj
#print axioms Chapter04.problem9_b
#print axioms Chapter04.polar_problem10
#print axioms Chapter05.problem3_i
#print axioms Chapter05.problem15_ix
#print axioms Chapter05.problem20
#print axioms Chapter05.problem24
#print axioms Chapter05.problem33_iii
#print axioms Chapter05.theorem2_mul
#print axioms Chapter05.sin_inv_no_limit
#print axioms Chapter05.problem13
#print axioms Chapter05.problem19
#print axioms Chapter05.problem29
#print axioms Chapter06.theorem2
#print axioms Chapter06.problem7
#print axioms Chapter06.problem10_b
#print axioms Chapter06.problem10_d
#print axioms Chapter06.problem4_not_continuous
#print axioms Chapter07.theorem1
#print axioms Chapter07.theorem2
#print axioms Chapter07.theorem3
#print axioms Chapter07.theorem8
#print axioms Chapter07.theorem9
#print axioms Chapter07.problem5
#print axioms Chapter07.problem11
#print axioms Chapter08.P13
#print axioms Chapter06.problem16_c
#print axioms Chapter06.problem16_d
#print axioms Chapter06.problem6_a
#print axioms Chapter07.theorem10
#print axioms Chapter07.theorem11
#print axioms Chapter07.problem7
#print axioms Chapter07.problem13_a
#print axioms Chapter07.problem19_a
#print axioms Chapter07.problem15_b
#print axioms Chapter08.problem20
#print axioms Chapter08.appendix_theorem1
#print axioms Chapter08.problem14_a
#print axioms Chapter08.problem7
#print axioms Chapter09.theorem1
#print axioms Chapter09.hasDeriv_pow
#print axioms Chapter09.abs_not_differentiable
#print axioms Chapter09.xsqsin_differentiable
#print axioms Chapter09.problem5
#print axioms Chapter09.problem17
#print axioms Chapter09.problem18
#print axioms Chapter09.problem20_b
#print axioms Chapter09.problem22_b
#print axioms Chapter09.problem25
#print axioms Chapter09.problem29
#print axioms Chapter09.problem28_b
#print axioms Chapter10.theorem4
#print axioms Chapter10.theorem6
#print axioms Chapter10.theorem8
#print axioms Chapter10.theorem9
#print axioms Chapter10.problem8
#print axioms Chapter10.problem14_hyperbola
#print axioms Chapter10.problem16_c
#print axioms Chapter10.problem17_a
#print axioms Chapter10.problem17_b
#print axioms Chapter10.problem18
#print axioms Chapter10.problem22_a
#print axioms Chapter10.problem25
#print axioms Chapter10.problem28
#print axioms Chapter10.problem30_b
#print axioms Chapter11.theorem1_max
#print axioms Chapter11.theorem3
#print axioms Chapter11.theorem4
#print axioms Chapter11.corollary1
#print axioms Chapter11.corollary3_increasing
#print axioms Chapter11.theorem5_min
#print axioms Chapter11.theorem5_example
#print axioms Chapter11.theorem6_min
#print axioms Chapter11.theorem7
#print axioms Chapter11.theorem8
#print axioms Chapter11.theorem9
#print axioms Bridge.hasDerivAtPoint_iff
#print axioms Chapter11.problem1_v
#print axioms Chapter11.problem34_e
#print axioms Chapter11.problem42
#print axioms Chapter11.problem44
#print axioms Chapter11.problem52
#print axioms Chapter11.problem54_c
#print axioms Chapter11.problem62
#print axioms Chapter11.Appendix.theorem1
#print axioms Chapter11.Appendix.theorem2
#print axioms Chapter11.Appendix.theorem4
#print axioms Chapter11.Appendix.problem9
#print axioms Chapter11.Appendix.problem11_a
#print axioms Chapter12.theorem2
#print axioms Chapter12.theorem3
#print axioms Chapter12.theorem5'
#print axioms Chapter12.root_deriv
#print axioms Chapter12.problem11
#print axioms Chapter12.problem12_a
#print axioms Chapter12.Appendix.deriv_det
#print axioms Chapter13.lemma_refine
#print axioms Chapter13.theorem1
#print axioms Chapter13.theorem2
#print axioms Chapter13.theorem3
#print axioms Chapter13.theorem4_restrict
#print axioms Chapter13.theorem4_combine
#print axioms Chapter13.theorem5
#print axioms Chapter13.theorem6
#print axioms Chapter13.theorem7
#print axioms Chapter13.theorem8
#print axioms Chapter13.dirichlet_not_integrable
#print axioms Chapter13.integral_sq
#print axioms Chapter13.integral_pow
#print axioms Chapter13.problem15
#print axioms Chapter13.integral_affine
#print axioms Chapter13.problem20_c
#print axioms Chapter13.problem23_c
#print axioms Chapter13.problem29
#print axioms Chapter13.problem33
#print axioms Chapter13.problem38
#print axioms Chapter13.problem39
#print axioms Chapter13.riemann_sums
#print axioms Chapter14.theorem1
#print axioms Chapter14.theorem1_left_end
#print axioms Chapter14.theorem1_lower
#print axioms Chapter14.theorem2
#print axioms Chapter14.corollary
#print axioms Chapter14.integral_pow
#print axioms Chapter14.integral_zpow
#print axioms Chapter14.theorem13_3'
#print axioms Chapter14.integral_add_general
#print axioms Chapter14.ftc_open
#print axioms Chapter14.problem8
#print axioms Chapter14.problem12
#print axioms Chapter14.problem15_a
#print axioms Chapter14.problem19_b
#print axioms Chapter14.problem21
#print axioms Chapter14.problem22
#print axioms Chapter14.problem23
#print axioms Chapter14.problem25_a
#print axioms TranscendenceE.transcendental_e

end Spivak
