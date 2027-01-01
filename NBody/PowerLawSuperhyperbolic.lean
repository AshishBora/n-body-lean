/-
  NBody/PowerLawSuperhyperbolic.lean
  Paper 12 (`NB-POWERLAW-SUPERHYP`): Zero-Volume Superhyperbolic Escape and
  Almost-Everywhere Normal Asymptotics for the Spatial Power-Law Four-Body Problem.
  Machine-verifies the exact ordered-field similarity flux conversion identity,
  torque-integrability threshold (α > 3/4 ⇒ α^2 + 2α > 2), binary integrability
  on (0, 2), dyadic summability exponents on both (3/4, 1) and [1, 2), continuity
  at α = 1 (σ(1) = 7), and exact rational witnesses.
  Zero external dependencies, standard axioms only.
-/
import NBody.PowerLawCompleteness

namespace NBody

/-- Ring constant `12` in any `CommRing α`. -/
def c12 (α : Type) [CommRing α] : α := c6 α + c6 α

/-- Weak-gravity (`α ∈ (3/4, 1)`) dyadic speed-decay exponent `σ_weak(a) = 3 + 4/a`. -/
def sigmaWeak {α : Type} [OrderedField α] (a : α) : α := c3 α + c4 α / a

/-- Strong/Newtonian (`α ∈ [1, 2)`) dyadic speed-decay exponent `σ_strong(a) = 12/a - 5`. -/
def sigmaStrong {α : Type} [OrderedField α] (a : α) : α := c12 α / a - c5 α

section SuperhyperbolicAlgebra

variable {α : Type} [OrderedField α]

private theorem inv_pos_sh {a : α} (ha : 0 < a) : 0 < a⁻¹ := by
  have hne : a ≠ 0 := fun h => (OrderedCommRing.ne_of_lt ha) h.symm
  have h01 : (0 : α) ≤ 1 := zero_le_one_ring
  cases OrderedCommRing.le_total (0 : α) a⁻¹ with
  | inl hge =>
    rw [OrderedCommRing.lt_iff_le_not_le]
    refine ⟨hge, fun hle => ?_⟩
    have h0 : a⁻¹ = 0 := OrderedCommRing.le_antisymm hle hge
    have h1 : (1 : α) = 0 := by
      rw [← OrderedField.mul_inv_cancel hne, h0, CommRing.mul_zero]
    exact OrderedField.zero_ne_one h1.symm
  | inr hle =>
    exfalso
    have hneg : 0 ≤ -a⁻¹ := OrderedCommRing.neg_nonneg_of_nonpos hle
    have hprod : 0 ≤ a * (-a⁻¹) := OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt ha) hneg
    rw [CommRing.mul_neg, OrderedField.mul_inv_cancel hne] at hprod
    have h10 : (1 : α) ≤ 0 := by
      have h := OrderedCommRing.add_le_add_right hprod (1 : α)
      rw [CommRing.zero_add, CommRing.neg_add] at h
      exact h
    exact OrderedField.zero_ne_one (OrderedCommRing.le_antisymm h01 h10)

private theorem mul_pos_sh {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hnn : 0 ≤ a * b :=
    OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt ha) (OrderedCommRing.le_of_lt hb)
  rw [OrderedCommRing.lt_iff_le_not_le]
  refine ⟨hnn, fun hle => ?_⟩
  have h0 : a * b = 0 := OrderedCommRing.le_antisymm hle hnn
  cases OrderedField.mul_eq_zero_iff.mp h0 with
  | inl ha0 => exact (OrderedCommRing.ne_of_lt ha) ha0.symm
  | inr hb0 => exact (OrderedCommRing.ne_of_lt hb) hb0.symm

private theorem div_pos_sh {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [OrderedField.div_eq_mul_inv]
  exact mul_pos_sh ha (inv_pos_sh hb)

private theorem add_pos_sh {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := OrderedCommRing.add_lt_add_left hb a
  rw [CommRing.add_zero] at h
  exact OrderedCommRing.lt_of_le_of_lt (OrderedCommRing.le_of_lt ha) h

private theorem sub_pos_sh {a b : α} (hab : a < b) : 0 < b - a := by
  have h := OrderedCommRing.add_lt_add_right hab (-a)
  rw [CommRing.add_neg, ← CommRing.sub_eq_add_neg] at h
  exact h

private theorem zero_lt_one_sh : (0 : α) < 1 := by
  rw [OrderedCommRing.lt_iff_le_not_le]
  exact ⟨zero_le_one_ring, fun h =>
    OrderedField.zero_ne_one (OrderedCommRing.le_antisymm zero_le_one_ring h)⟩

private theorem zero_lt_c2_sh : (0 : α) < c2 α := add_pos_sh zero_lt_one_sh zero_lt_one_sh
private theorem zero_lt_c3_sh : (0 : α) < c3 α := add_pos_sh zero_lt_c2_sh zero_lt_one_sh
private theorem zero_lt_c4_sh : (0 : α) < c4 α := add_pos_sh zero_lt_c3_sh zero_lt_one_sh
private theorem zero_lt_c5_sh : (0 : α) < c5 α := add_pos_sh zero_lt_c4_sh zero_lt_one_sh
private theorem zero_lt_c6_sh : (0 : α) < c6 α := add_pos_sh zero_lt_c5_sh zero_lt_one_sh

/-- **Theorem 1(a) (Exact Similarity Flux-Conversion Identity for General `α`):**
    Converting phase volume, energy, angular momentum, and time from `V`-units to
    physical units gives exact velocity exponent:
      `-(dn - q)*(2/a - 1) - 1 + 2/a = -(dn - 1 - q)*(2/a - 1) = -f*(2/a - 1)`. -/
theorem similarity_flux_conversion_identity (dn q a : α) :
    -(dn - q) * (c2 α / a - 1) - 1 + c2 α / a = -(dn - 1 - q) * (c2 α / a - 1) := by
  have h1 : -(dn - 1 - q) = -(dn - q) + 1 := by
    rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
        CommRing.neg_add_rev, CommRing.neg_add_rev, CommRing.neg_add_rev, CommRing.neg_neg]
    ac_rfl
  rw [h1, CommRing.right_distrib, CommRing.one_mul]
  rw [CommRing.sub_eq_add_neg (-(dn - q) * (c2 α / a - 1)), CommRing.sub_eq_add_neg (c2 α / a)]
  ac_rfl

/-- **Theorem 1(b) (Weak-Gravity Middle-Section Velocity Exponent Identity):**
    For `α ∈ (3/4, 1)` and `f = 5` (`N = 4, d = 3`), multiplying physical flux conversion
    `V^{-5(2/a - 1)}` by `L_V^{3 - 4a} = (R_0 V^{2/a})^{3 - 4a}` yields exact `V`-exponent
      `-5(2/a - 1) + (2/a)*(3 - 4a) = -(3 + 4/a) = -sigmaWeak a`. -/
theorem weak_middle_flux_exponent_identity {a : α} (ha : a ≠ 0) :
    -c5 α * (c2 α / a - 1) + (c2 α / a) * (c3 α - c4 α * a) = -sigmaWeak a := by
  unfold sigmaWeak
  have hdiv_cancel : (c2 α / a) * (c4 α * a) = c2 α * c4 α := by
    rw [OrderedField.div_eq_mul_inv]
    calc c2 α * a⁻¹ * (c4 α * a) = c2 α * c4 α * (a⁻¹ * a) := by ac_rfl
      _ = c2 α * c4 α * 1 := by rw [OrderedField.inv_mul_cancel ha]
      _ = c2 α * c4 α := CommRing.mul_one _
  have h5_minus_8 : c5 α - c2 α * c4 α = -c3 α := by
    have h24 : c2 α * c4 α = c5 α + c3 α := by
      unfold c5 c4 c3 c2
      rw [CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib, CommRing.mul_one]
      ac_rfl
    rw [h24, CommRing.sub_eq_add_neg, CommRing.neg_add_rev]
    calc c5 α + (-c5 α + -c3 α) = (c5 α + -c5 α) + -c3 α := by ac_rfl
      _ = 0 + -c3 α := by rw [CommRing.add_neg]
      _ = -c3 α := CommRing.zero_add _
  have h_coeff : -c5 α * (c2 α / a) + (c2 α / a) * c3 α = -(c4 α / a) := by
    have h25 : c5 α * c2 α = c6 α + c4 α := by
      unfold c6 c5 c4 c3 c2
      rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib,
          CommRing.left_distrib, CommRing.mul_one]
      ac_rfl
    have h23 : c2 α * c3 α = c6 α := by
      unfold c6 c5 c4 c3 c2
      rw [CommRing.left_distrib, CommRing.left_distrib, CommRing.mul_one]; ac_rfl
    rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv]
    have hlhs : -c5 α * (c2 α * a⁻¹) + c2 α * a⁻¹ * c3 α =
                (-(c5 α * c2 α) + c2 α * c3 α) * a⁻¹ := by
      rw [CommRing.right_distrib, CommRing.neg_mul, CommRing.neg_mul]
      have h1 : -(c5 α * (c2 α * a⁻¹)) = -(c5 α * c2 α * a⁻¹) := by
        apply congrArg Neg.neg; ac_rfl
      have h2 : c2 α * a⁻¹ * c3 α = c2 α * c3 α * a⁻¹ := by ac_rfl
      rw [h1, h2]
    rw [hlhs, h25, h23, CommRing.neg_add_rev]
    have hsum : (-c6 α + -c4 α) + c6 α = -c4 α := by
      calc (-c6 α + -c4 α) + c6 α = -c4 α + (-c6 α + c6 α) := by ac_rfl
        _ = -c4 α + 0 := by rw [CommRing.neg_add]
        _ = -c4 α := CommRing.add_zero _
    rw [hsum, CommRing.neg_mul]
  rw [CommRing.mul_sub (-c5 α), CommRing.mul_one, CommRing.mul_sub (c2 α / a), hdiv_cancel]
  rw [CommRing.sub_eq_add_neg (-c5 α * (c2 α / a)), CommRing.neg_neg,
      CommRing.sub_eq_add_neg ((c2 α / a) * c3 α)]
  calc -c5 α * (c2 α / a) + c5 α + ((c2 α / a) * c3 α + -(c2 α * c4 α))
      = (-c5 α * (c2 α / a) + (c2 α / a) * c3 α) + (c5 α - c2 α * c4 α) := by
        rw [CommRing.sub_eq_add_neg]; ac_rfl
    _ = -(c4 α / a) + -c3 α := by rw [h_coeff, h5_minus_8]
    _ = -(c3 α + c4 α / a) := by rw [CommRing.neg_add_rev, CommRing.add_comm]

/-- **Theorem 1(c) (Strong/Newtonian Middle-Section Velocity Exponent Identity):**
    For `α ∈ [1, 2)` and `f = 5`, multiplying `V^{-5(2/a - 1)}` by `L_V^{-1} = R_0^{-1} V^{-2/a}`
    yields exact `V`-exponent `-5(2/a - 1) - 2/a = -(12/a - 5) = -sigmaStrong a`. -/
theorem strong_middle_flux_exponent_identity (a : α) :
    -c5 α * (c2 α / a - 1) - c2 α / a = -sigmaStrong a := by
  unfold sigmaStrong
  have h12 : c5 α * c2 α + c2 α = c12 α := by
    unfold c12 c6 c5 c4 c3 c2
    rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib,
        CommRing.left_distrib, CommRing.mul_one]
    ac_rfl
  rw [CommRing.mul_sub (-c5 α), CommRing.mul_one, OrderedField.div_eq_mul_inv,
      OrderedField.div_eq_mul_inv]
  rw [CommRing.sub_eq_add_neg (-c5 α * (c2 α * a⁻¹)), CommRing.neg_neg,
      CommRing.sub_eq_add_neg (-c5 α * (c2 α * a⁻¹) + c5 α),
      CommRing.sub_eq_add_neg (c12 α * a⁻¹), CommRing.neg_add_rev, CommRing.neg_neg]
  have hsum : -c5 α * (c2 α * a⁻¹) + -(c2 α * a⁻¹) = -(c12 α * a⁻¹) := by
    rw [← h12, CommRing.right_distrib, CommRing.neg_add_rev, CommRing.neg_mul]
    have h1 : -(c5 α * (c2 α * a⁻¹)) = -(c5 α * c2 α * a⁻¹) := by
      apply congrArg Neg.neg; ac_rfl
    rw [h1]
  calc -c5 α * (c2 α * a⁻¹) + c5 α + -(c2 α * a⁻¹)
      = (-c5 α * (c2 α * a⁻¹) + -(c2 α * a⁻¹)) + c5 α := by ac_rfl
    _ = -(c12 α * a⁻¹) + c5 α := by rw [hsum]

/-- **Theorem 1(d) (Torque Integrability & Weak-Regime Summability on `α ∈ (3/4, 1)`):**
    Whenever `3 < 4a` (i.e., `α > 3/4`):
    1. `0 < 4a - 3` (dyadic radius summability `∑ R_0^{-(4a-3)} < ∞`),
    2. `2 < a^2 + 2a` (strictly exceeding the torque-convergence threshold `√3 - 1`, since `49 > 48`),
    3. `0 < sigmaWeak a` (dyadic speed summability `∑ V^{-(3 + 4/a)} < ∞`). -/
theorem weak_regime_summability {a : α} (ha : 0 < a) (h34 : c3 α < c4 α * a) :
    0 < c4 α * a - c3 α ∧ c2 α < a * a + c2 α * a ∧ 0 < sigmaWeak a := by
  refine ⟨sub_pos_sh h34, ?_, add_pos_sh zero_lt_c3_sh (div_pos_sh zero_lt_c4_sh ha)⟩
  -- Prove 16 * 2 < 16 * (a^2 + 2a) via (4a + 4)^2 = 16(a^2 + 2a) + 16 and 4a + 4 > 7 ⇒ (4a+4)^2 > 49 > 48!
  have h4a_gt3 : c3 α < c4 α * a := h34
  have h4a4_gt7 : c3 α + c4 α < c4 α * a + c4 α := OrderedCommRing.add_lt_add_right h4a_gt3 (c4 α)
  have h7pos : (0 : α) < c3 α + c4 α := add_pos_sh zero_lt_c3_sh zero_lt_c4_sh
  have h4a4pos : (0 : α) < c4 α * a + c4 α :=
    OrderedCommRing.lt_of_le_of_lt (OrderedCommRing.le_of_lt h7pos) h4a4_gt7
  have hsq : (c3 α + c4 α) * (c3 α + c4 α) < (c4 α * a + c4 α) * (c4 α * a + c4 α) := by
    have hsub := sub_pos_sh h4a4_gt7
    have hsum := add_pos_sh h4a4pos h7pos
    have hprod := mul_pos_sh hsub hsum
    have hdiff : ∀ X Y : α, (X - Y) * (X + Y) = X * X - Y * Y := by
      intro X Y
      rw [CommRing.sub_mul, CommRing.left_distrib, CommRing.left_distrib,
          CommRing.sub_eq_add_neg, CommRing.neg_add_rev]
      calc X * X + X * Y + (-(Y * X) + -(Y * Y))
          = (X * X + -(Y * Y)) + (X * Y + -(X * Y)) := by
            rw [CommRing.mul_comm Y X]; ac_rfl
        _ = (X * X + -(Y * Y)) + 0 := by rw [CommRing.add_neg]
        _ = X * X - Y * Y := by rw [CommRing.add_zero, CommRing.sub_eq_add_neg]
    rw [hdiff] at hprod
    have hadd := OrderedCommRing.add_lt_add_right hprod ((c3 α + c4 α) * (c3 α + c4 α))
    rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc,
        CommRing.neg_add, CommRing.add_zero] at hadd
    exact hadd
  -- 48 = 16 * 3 < 49 = 7 * 7
  have h48_lt_49 : c4 α * c4 α * c3 α < (c3 α + c4 α) * (c3 α + c4 α) := by
    have h9 : c3 α * c3 α = c4 α * c2 α + 1 := by
      unfold c4 c3 c2
      rw [CommRing.left_distrib, CommRing.right_distrib, CommRing.right_distrib,
          CommRing.left_distrib, CommRing.left_distrib, CommRing.right_distrib,
          CommRing.mul_one, CommRing.mul_one, CommRing.mul_one]
      ac_rfl
    have h12_eq : c4 α * c3 α = c2 α + c3 α + c3 α + c4 α := by
      unfold c4 c3 c2
      rw [CommRing.left_distrib, CommRing.left_distrib, CommRing.mul_one]; ac_rfl
    have h49 : (c3 α + c4 α) * (c3 α + c4 α) = c4 α * c4 α * c3 α + 1 := by
      rw [CommRing.left_distrib, CommRing.right_distrib, CommRing.right_distrib, h9]
      calc c4 α * c2 α + 1 + c4 α * c3 α + (c3 α * c4 α + c4 α * c4 α)
          = c4 α * (c2 α + c3 α + c3 α + c4 α) + 1 := by
            rw [CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib,
                CommRing.mul_comm (c3 α) (c4 α)]
            ac_rfl
        _ = c4 α * (c4 α * c3 α) + 1 := by rw [← h12_eq]
        _ = c4 α * c4 α * c3 α + 1 := by rw [CommRing.mul_assoc]
    rw [h49]
    have h := OrderedCommRing.add_lt_add_left zero_lt_one_sh (c4 α * c4 α * c3 α)
    rw [CommRing.add_zero] at h
    exact h
  have h48_lt : c4 α * c4 α * c3 α < (c4 α * a + c4 α) * (c4 α * a + c4 α) :=
    OrderedCommRing.lt_of_le_of_lt (OrderedCommRing.le_of_lt h48_lt_49) hsq
  have hfactor : (c4 α * a + c4 α) * (c4 α * a + c4 α) =
                 c4 α * c4 α * (a * a + c2 α * a) + c4 α * c4 α := by
    have h2a : c2 α * a = a + a := by
      unfold c2; rw [CommRing.right_distrib, CommRing.one_mul]
    rw [h2a, CommRing.left_distrib, CommRing.right_distrib, CommRing.right_distrib,
        CommRing.left_distrib, CommRing.left_distrib]
    ac_rfl
  have h3_eq : c4 α * c4 α * c3 α = c4 α * c4 α * c2 α + c4 α * c4 α := by
    change c4 α * c4 α * (c2 α + 1) = c4 α * c4 α * c2 α + c4 α * c4 α
    rw [CommRing.left_distrib, CommRing.mul_one]
  rw [hfactor, h3_eq] at h48_lt
  have hsub1 := OrderedCommRing.add_lt_add_right h48_lt (-(c4 α * c4 α))
  rw [CommRing.add_assoc, CommRing.add_assoc, CommRing.add_neg,
      CommRing.add_zero, CommRing.add_zero] at hsub1
  have h16pos : 0 < c4 α * c4 α := mul_pos_sh zero_lt_c4_sh zero_lt_c4_sh
  have h16ne : c4 α * c4 α ≠ 0 := fun h => (OrderedCommRing.ne_of_lt h16pos) h.symm
  have hsub2 := sub_pos_sh hsub1
  rw [← CommRing.mul_sub] at hsub2
  have hmul := mul_pos_sh (inv_pos_sh h16pos) hsub2
  rw [← CommRing.mul_assoc, OrderedField.inv_mul_cancel h16ne, CommRing.one_mul] at hmul
  have hadd := OrderedCommRing.add_lt_add_right hmul (c2 α)
  rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc,
      CommRing.neg_add, CommRing.add_zero] at hadd
  exact hadd

/-- **Theorem 1(e) (Strong/Newtonian Summability & Binary Integrability on `α ∈ (0, 2)`):**
    For `0 < a < 2`:
    1. `0 < sigmaStrong a` (`12/a - 5 > 1 > 0`, giving dyadic speed summability `∑ V^{-(12/a - 5)} < ∞`),
    2. `0 < 2 - a` (`1 - a > -1`, spatial `|J_s| ≤ 1` binary integrability),
    3. `0 < 6 - 3a` (`2 - 3a/2 > -1`, spatial `|J_s| > 1` binary integrability). -/
theorem strong_regime_and_binary_integrability {a : α} (ha : 0 < a) (ha2 : a < c2 α) :
    0 < sigmaStrong a ∧ 0 < c2 α - a ∧ 0 < c6 α - c3 α * a := by
  have h2ma : 0 < c2 α - a := sub_pos_sh ha2
  refine ⟨?_, h2ma, ?_⟩
  · unfold sigmaStrong
    have h5a_lt_10 : c5 α * a < c5 α * c2 α := by
      have h := mul_pos_sh zero_lt_c5_sh h2ma
      rw [CommRing.mul_sub] at h
      have hadd := OrderedCommRing.add_lt_add_right h (c5 α * a)
      rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc,
          CommRing.neg_add, CommRing.add_zero] at hadd
      exact hadd
    have h10_lt_12 : c5 α * c2 α < c12 α := by
      have h : c12 α = c5 α * c2 α + c2 α := by
        unfold c12 c6 c5 c4 c3 c2
        rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.left_distrib,
            CommRing.left_distrib, CommRing.left_distrib, CommRing.mul_one]
        ac_rfl
      rw [h]
      have h0 := OrderedCommRing.add_lt_add_left zero_lt_c2_sh (c5 α * c2 α)
      rw [CommRing.add_zero] at h0
      exact h0
    have h5a_lt_12 : c5 α * a < c12 α :=
      OrderedCommRing.lt_of_le_of_lt (OrderedCommRing.le_of_lt h5a_lt_10) h10_lt_12
    have hane : a ≠ 0 := fun h => (OrderedCommRing.ne_of_lt ha) h.symm
    have hmul := mul_pos_sh (sub_pos_sh h5a_lt_12) (inv_pos_sh ha)
    rw [CommRing.sub_mul, ← OrderedField.div_eq_mul_inv, CommRing.mul_assoc,
        OrderedField.mul_inv_cancel hane, CommRing.mul_one] at hmul
    exact hmul
  · have h6 : c6 α = c3 α * c2 α := by
      unfold c6 c5 c4 c3 c2
      rw [CommRing.left_distrib, CommRing.mul_one]; ac_rfl
    rw [h6, ← CommRing.mul_sub]
    exact mul_pos_sh zero_lt_c3_sh h2ma

end SuperhyperbolicAlgebra

/-! ## Exact Rational Continuity at α = 1 & Concrete Witnesses over `Q` -/

private theorem q2_sh : c2 Q = Q.ofInt 2 := by unfold c2; apply Quotient.sound; rfl
private theorem q3_sh : c3 Q = Q.ofInt 3 := by unfold c3; rw [q2_sh]; apply Quotient.sound; rfl
private theorem q4_sh : c4 Q = Q.ofInt 4 := by unfold c4; rw [q3_sh]; apply Quotient.sound; rfl
private theorem q5_sh : c5 Q = Q.ofInt 5 := by unfold c5; rw [q4_sh]; apply Quotient.sound; rfl
private theorem q6_sh : c6 Q = Q.ofInt 6 := by unfold c6; rw [q5_sh]; apply Quotient.sound; rfl
private theorem q12_sh : c12 Q = Q.ofInt 12 := by unfold c12; rw [q6_sh]; apply Quotient.sound; rfl

/-- **Theorem 1(f) (Exact Continuity at Newtonian α = 1 and Rational Witnesses in `Q`):**
    - At `α = 1`: `sigmaWeak 1 = 7` AND `sigmaStrong 1 = 7` (exact recovery of OpenAI's `R_0^{-1} V^{-7}`!).
    - At `α = 4/5 ∈ (3/4, 1)`: `sigmaWeak (4/5) = 8`, radius exponent `4*(4/5) - 3 = 1/5`.
    - At `α = 3/2 ∈ [1, 2)`: `sigmaStrong (3/2) = 3`. -/
theorem superhyperbolic_exponents_Q :
    (sigmaWeak (Q.ofInt 1) = Q.ofInt 7 ∧ sigmaStrong (Q.ofInt 1) = Q.ofInt 7) ∧
    (sigmaWeak (Q.mk 4 5 (by omega)) = Q.ofInt 8 ∧
     c4 Q * Q.mk 4 5 (by omega) - c3 Q = Q.mk 1 5 (by omega)) ∧
    sigmaStrong (Q.mk 3 2 (by omega)) = Q.ofInt 3 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · unfold sigmaWeak; rw [q3_sh, q4_sh]; apply Quotient.sound; rfl
  · unfold sigmaStrong; rw [q12_sh, q5_sh]; apply Quotient.sound; rfl
  · unfold sigmaWeak; rw [q3_sh, q4_sh]; apply Quotient.sound; rfl
  · rw [q4_sh, q3_sh]; apply Quotient.sound; rfl
  · unfold sigmaStrong; rw [q12_sh, q5_sh]; apply Quotient.sound; rfl

/-- Mandatory non-vacuity witness: `α = 4/5 ∈ (3/4, 1)` satisfies all three conditions of Theorem 1(d). -/
example : (0 : Q) < c4 Q * Q.mk 4 5 (by omega) - c3 Q ∧
          c2 Q < Q.mk 4 5 (by omega) * Q.mk 4 5 (by omega) + c2 Q * Q.mk 4 5 (by omega) ∧
          (0 : Q) < sigmaWeak (Q.mk 4 5 (by omega)) :=
  weak_regime_summability
    (by rw [OrderedCommRing.lt_iff_le_not_le]; exact ⟨by show (0 : Int) * 5 ≤ 4 * 1; omega, fun h => by have : (4 : Int) * 1 ≤ 0 * 5 := h; omega⟩)
    (by rw [q3_sh, q4_sh, OrderedCommRing.lt_iff_le_not_le]; exact ⟨by show (3 : Int) * 5 ≤ 16 * 1; omega, fun h => by have : (16 : Int) * 1 ≤ 3 * 5 := h; omega⟩)

end NBody
