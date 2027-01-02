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

-- Paper 2, Theorem 1: Dziobek Linear-λ Elimination & 3×3 Compatibility Determinant
#check @NBody.pair_prod_expand
#check @NBody.pair_prod_sub
#check @NBody.dziobek_compat_det_zero_of_exists_lam
#check @NBody.dziobek_product_invariants
#check @NBody.dziobek_lambda_from_det

-- Paper 2, Theorem 2: Universal Signed-Vorticity Realizability vs. Positive-Mass Separation
#check @NBody.triangle_product_cocycle
#check @NBody.vorticity_squares_reconstruct
#check @NBody.positive_mass_convex_separation

-- Paper 2, Theorem 3: α-Invariant Rhombus Dichotomy & Mixed-Sign 4-Vortex Crystals
#check @NBody.rhombus_dziobek_det_zero
#check @NBody.rhombus_vortex_exact_match
#check @NBody.rhombus_outside_window_signs

-- Paper 3, Theorem 1: Variable-Step Discrete Gronwall & Integrated-Action PSPACE Collapse
#check @NBody.variable_step_gronwall
#check @NBody.integrated_action_pspace_bits

-- Paper 3, Theorem 2: Nonlinear Variational Cocycle Duhamel Bootstrap & PSPACE Precision Collapse
#check @NBody.cocycle_duhamel_bootstrap
#check @NBody.cocycle_pspace_bits

-- Paper 3, Theorem 3: Exact Newtonian Force-Difference Identity & Separation-Tube Lipschitz Bound
#check @NBody.inverse_square_diff_identity
#check @NBody.separation_tube_lipschitz

-- Paper 3, Theorem 4: 2-Body Linear Drift vs. 3-Body Hyperbolic EXPSPACE Precision Barrier
#check @NBody.kepler_linear_phase_drift
#check @NBody.hyperbolic_cocycle_exp_lower_bound
#check @NBody.hyperbolic_precision_expspace_barrier

-- Paper 4, Theorem 1: Exact 4D Symplectic Minsky 2-Counter Universality
#check @NBody.invPow2Q_mul_pow2Q
#check @NBody.qGtThreeFourths_invPow2Q_zero
#check @NBody.qGtThreeFourths_invPow2Q_succ
#check @NBody.symplectic_branch_det_one
#check @NBody.sympStep_simulates_minsky
#check @NBody.sympRun_simulates_minsky

-- Paper 4, Theorems 2–4: Precision-Depletion, Finite-Grid Periodicity, and Liouville Volume Barriers
#check @NBody.dyadic_counter_gap
#check @NBody.symplectic_momentum_amplification
#check @NBody.fixed_precision_depth_limit
#check @NBody.finite_grid_ultimate_periodicity
#check @NBody.liouville_volume_obstruction
#check @NBody.liouville_finite_capacity

-- Paper 5, Theorems 1–2: Zero-Lyapunov Noise-Robust Unbounded Symplectic Minsky Universality
#check @NBody.qLtHalf_zero_add
#check @NBody.qLtHalf_succ_add
#check @NBody.robustStep_tracks_minsky
#check @NBody.robustRun_tracks_minsky
#check @NBody.robust_orbit_diameter_lower_bound

-- Paper 5, Theorems 3–4: Sitnikov Shift-Oracle Barrier & Lipschitz Branching Barrier
#check @NBody.sitnikov_shift_realizes_minsky_trace
#check @NBody.sitnikov_cylinder_branching_barrier
#check @NBody.lipschitz_branching_barrier

-- Paper 6, Theorems 1–3: Convex 4-Body Uniqueness & Symmetry Rigidity (ACS Prob. 9 & 11–13)
#check @NBody.dziobek_mass_ratio_identity
#check @NBody.dziobek_kite_symmetry_rigidity
#check @NBody.rhombus_mass_ratio_exact
#check @NBody.rhombus_ratio_strict_mono
#check @NBody.rhombus_equal_mass_implies_square

-- Paper 7, Theorems 1–3: Analytic Zero-Test, Symplectic Error-Correction & Kepler Energy Barriers
#check @NBody.evalPoly_factor
#check @NBody.poly_zero_of_many_roots
#check @NBody.poly_zero_test_impossible
#check @NBody.symplectic_no_uniform_contraction
#check @NBody.kepler_energy_gap_identity
#check @NBody.kepler_energy_noise_depth_limit

-- Paper 8, Theorems 1–3: General 1/r^α Phase-Volume Transfer-Flux Thresholds & Critical Exponents
#check @NBody.action_flux_gap_invariant
#check @NBody.newtonian_flux_table_exact
#check @NBody.explosion_iff_gt_alphaExpl
#check @NBody.critical_explosion_exponents_Q
#check @NBody.generalized_cutoff_powers_Q

-- Paper 9, Theorems 1–3: Aiming-Window Open-Set Obstruction & Flux-Summability Dichotomy
#check @NBody.dense_normal_forbids_open_explosion
#check @NBody.aiming_window_shrinks_below_ball
#check @NBody.flux_conservation_loss
#check @NBody.geometric_half_sum_Q
#check @NBody.geometric_loss_positive_survival
#check @NBody.subcritical_flux_below_any_threshold

-- Paper 10, Theorems 1–6: Critical Boundary Fluxes, Logarithmic Phase Transitions & Five-Body Superhyperbolic Computation
#check @NBody.boundary_V_exponent_cancel
#check @NBody.superhyperbolic_time_exponent_cancel
#check @NBody.explosive_time_exponent_cancel
#check @NBody.boundary_flight_ratio_exp_pos
#check @NBody.telescoping_sum_Q
#check @NBody.borel_cantelli_invSq_tail_Q
#check @NBody.critical_log_exponents_Q
#check @NBody.growing_flux_iff
#check @NBody.finite_time_window_iff
#check @NBody.superhyperbolic_window_exists
#check @NBody.halting_prob_sandwich_Q
#check @NBody.no_computable_modulus_for_noncomputable_limit
#check @NBody.five_vs_six_body_witnesses_Q

-- Paper 11, Theorems 1–2: Unconditional Power-Law 4-Body Completeness Exponents & Strong-Force Barrier
#check @NBody.planar_exponent_match
#check @NBody.spatial_exponent_match
#check @NBody.planar_theta2_pos
#check @NBody.spatial_theta3_pos
#check @NBody.scale_separation_bounds
#check @NBody.strong_force_lagrange_jacobi_bound
#check @NBody.newtonian_and_powerlaw_exponents_Q

-- Paper 12, Theorems 1–2: Spatial Power-Law 4-Body Superhyperbolic Exclusion & Normal Asymptotics
#check @NBody.similarity_flux_conversion_identity
#check @NBody.weak_middle_flux_exponent_identity
#check @NBody.strong_middle_flux_exponent_identity
#check @NBody.weak_regime_summability
#check @NBody.strong_regime_and_binary_integrability
#check @NBody.superhyperbolic_exponents_Q

-- Paper 13, Theorems 1–2: Spatial Power-Law 5-Body High-Speed Volume Decay & Global Completeness
#check @NBody.fiveBody_cubic_deriv_pos
#check @NBody.fiveBody_effective_potential_convexity
#check @NBody.fiveBody_single_pair_and_internal_decay
#check @NBody.fiveBody_regime4_pos_iff
#check @NBody.fiveBody_cubic_root_bracket_Q
#check @NBody.fiveBody_newtonian_recovery_Q
#check @NBody.fiveBody_supernewtonian_witness_Q

-- Paper 14, Theorems 1–6: Planar Power-Law 5-Body Polynomial High-Speed Volume Decay & Global Completeness
#check @NBody.planarFiveBody_cubic_deriv_pos
#check @NBody.planarFiveBody_single_pair_and_internal_decay
#check @NBody.planarFiveBody_regime4_pos_iff
#check @NBody.planarFiveBody_cubic_root_bracket_Q
#check @NBody.planarFiveBody_exact_exponents_Q
#check @NBody.planarFiveBody_interior_witness_Q

-- Paper 15, Theorems 1–4: Planar Regularizable 4-Body Superhyperbolic Exclusion & Delay Integrability
#check @NBody.bohlin_singularity_cancel
#check @NBody.planar_superhyperbolic_summability
#check @NBody.mcGehee_exact_exponents
#check @NBody.planar_superhyperbolic_witnesses_Q

-- Paper 16, Theorems 1–4: General Power-Law N-Body Polynomial Decay & Global Completeness
#check @NBody.general_nbody_balance_cancellation
#check @NBody.general_nbody_theta_pos
#check @NBody.general_nbody_below_explosion_frontier
#check @NBody.general_nbody_witnesses_Q

end NBody.Statements
