/-
  Statements.lean
  Central index of all headline theorems for:
  "Universal Parabolic-Shear Generation, Rationality Obstructions,
   and PSPACE-Completeness of Generalized N-Body Scattering Maps"
-/
import NBody

namespace NBody.Statements

-- Theorem 1(a): Antisymmetry characterization of the 5-step symmetric scattering block fixed point
#check @NBody.blockMap_total_shift
#check @NBody.blockMap_fixes_neg_one_one

-- Theorem 1(b): Exact Trace-Parabolicity Law over any CommRing
#check @NBody.trace_twoBlock
#check @NBody.trace_twoBlock_sub_two

-- Theorem 1(c)–(d): Exact Parabolic-Shear Conjugation in eigenbasis S_y = [[1, y], [y, 1]]
#check @NBody.twoBlock_conjugate_shearU
#check @NBody.twoBlock_conjugate_shearL

-- Theorem 2: Universal Realization Across Power-Law, Point-Vortex, and Curved S^2 / H^2 Scattering
#check @NBody.powerLaw_parabolic
#check @NBody.vortex_parabolic
#check @NBody.unit_circle_parabolic

-- Theorem 3(a): Exact Rationality Obstruction for Unit-Reciprocal Shears (c(p/q) ≠ 1/k)
#check @NBody.shear_strength_coprime
#check @NBody.shear_strength_num_ge_27
#check @NBody.no_rational_unit_reciprocal_shear

-- Theorem 3(b): Sanov Free-Group Barrier for c ≥ 2 (no forward-only positive-word inversion)
#check @NBody.sanov_alternating_ne_one
#check @NBody.no_positive_word_identity_of_ge_two

-- Theorem 3(c): Exact Positive-Word SL₂(ℚ) TQBF Compilation at c = 1/6
#check @NBody.commutator_and_gate
#check @NBody.evalPosWord_posId
#check @NBody.evalPosWord_posU
#check @NBody.evalPosWord_posUinv
#check @NBody.evalPosWord_posL
#check @NBody.evalPosWord_posLinv
#check @NBody.evalPosWord_compilePosQBF

-- Theorem 4: Discrete Alekseev–Gröbner Quadratic Bootstrap & Polynomial-Space Precision Collapse
#check @NBody.quadratic_bootstrap
#check @NBody.precision_collapse_bits

end NBody.Statements
