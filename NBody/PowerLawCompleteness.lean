/-
  NBody/PowerLawCompleteness.lean
  Paper 11 (`NB-POWERLAW-ODE`): Quantitative High-Speed Volume Decay,
  Almost-Everywhere Global Completeness, and Strong-Force Barriers for the
  Power-Law Four-Body Problem.
  Machine-verifies the exact ordered-field exponent matching, strict positivity,
  scale separation (1 ≪ P ≪ W), Newtonian recovery (θ_2(1) = 1/7, θ_3(1) = 1/2),
  and strong-force Lagrange-Jacobi inequality (α ≥ 2 ⇒ 4H + (2 - α)U ≤ 4H).
  Zero external dependencies, standard axioms only.
-/
import NBody.PowerLawFlux

namespace NBody

/-- Ring constants `2, 3, 4, 5, 6, 8` in any `CommRing α`. -/
def c2 (α : Type) [CommRing α] : α := 1 + 1
def c3 (α : Type) [CommRing α] : α := c2 α + 1
def c4 (α : Type) [CommRing α] : α := c3 α + 1
def c5 (α : Type) [CommRing α] : α := c4 α + 1
def c6 (α : Type) [CommRing α] : α := c5 α + 1
def c8 (α : Type) [CommRing α] : α := c6 α + c2 α

/-- Optimal planar scale-separation exponent `ρ_2(a) = (2 - a) / (6 + a)`. -/
def rho2 {α : Type} [OrderedField α] (a : α) : α :=
  (c2 α - a) / (c6 α + a)

/-- Optimal spatial scale-separation exponent `ρ_3(a) = (2 - a) / 4`. -/
def rho3 {α : Type} [OrderedField α] (a : α) : α :=
  (c2 α - a) / c4 α

/-- Planar 4-body high-speed volume decay exponent `θ_2(a) = (2 - a)(6 - 5a) / (a(6 + a))`. -/
def theta2 {α : Type} [OrderedField α] (a : α) : α :=
  ((c2 α - a) * (c6 α - c5 α * a)) / (a * (c6 α + a))

/-- Spatial 4-body high-speed volume decay exponent `θ_3(a) = (2 - a)(4 - 3a) / (2a)`. -/
def theta3 {α : Type} [OrderedField α] (a : α) : α :=
  ((c2 α - a) * (c4 α - c3 α * a)) / (c2 α * a)

section PowerLawCompletenessAlgebra

variable {α : Type} [OrderedField α]

private theorem inv_pos_pc {a : α} (ha : 0 < a) : 0 < a⁻¹ := by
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

private theorem mul_pos_pc {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hnn : 0 ≤ a * b :=
    OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt ha) (OrderedCommRing.le_of_lt hb)
  rw [OrderedCommRing.lt_iff_le_not_le]
  refine ⟨hnn, fun hle => ?_⟩
  have h0 : a * b = 0 := OrderedCommRing.le_antisymm hle hnn
  cases OrderedField.mul_eq_zero_iff.mp h0 with
  | inl ha0 => exact (OrderedCommRing.ne_of_lt ha) ha0.symm
  | inr hb0 => exact (OrderedCommRing.ne_of_lt hb) hb0.symm

private theorem div_pos_pc {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [OrderedField.div_eq_mul_inv]
  exact mul_pos_pc ha (inv_pos_pc hb)

private theorem add_pos_pc {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := OrderedCommRing.add_lt_add_left hb a
  rw [CommRing.add_zero] at h
  exact OrderedCommRing.lt_of_le_of_lt (OrderedCommRing.le_of_lt ha) h

private theorem sub_pos_pc {a b : α} (hab : a < b) : 0 < b - a := by
  have h := OrderedCommRing.add_lt_add_right hab (-a)
  rw [CommRing.add_neg, ← CommRing.sub_eq_add_neg] at h
  exact h

private theorem zero_lt_one_pc : (0 : α) < 1 := by
  rw [OrderedCommRing.lt_iff_le_not_le]
  exact ⟨zero_le_one_ring, fun h =>
    OrderedField.zero_ne_one (OrderedCommRing.le_antisymm zero_le_one_ring h)⟩

private theorem zero_lt_c2 : (0 : α) < c2 α := add_pos_pc zero_lt_one_pc zero_lt_one_pc
private theorem zero_lt_c3 : (0 : α) < c3 α := add_pos_pc zero_lt_c2 zero_lt_one_pc
private theorem zero_lt_c4 : (0 : α) < c4 α := add_pos_pc zero_lt_c3 zero_lt_one_pc
private theorem zero_lt_c5 : (0 : α) < c5 α := add_pos_pc zero_lt_c4 zero_lt_one_pc
private theorem zero_lt_c6 : (0 : α) < c6 α := add_pos_pc zero_lt_c5 zero_lt_one_pc

private theorem c4_eq_22 : c4 α = c2 α * c2 α := by
  unfold c4 c3 c2; rw [CommRing.left_distrib, CommRing.mul_one]; ac_rfl

private theorem c6_eq_23 : c6 α = c2 α * c3 α := by
  unfold c6 c5 c4 c3 c2
  rw [CommRing.left_distrib, CommRing.left_distrib, CommRing.mul_one]; ac_rfl

private theorem c8_eq_24 : c8 α = c2 α * c4 α := by
  unfold c8 c6 c5 c4 c3 c2
  rw [CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib, CommRing.mul_one]; ac_rfl

/-- **Theorem 1(a) (Planar 4-Body Exponent Balancing Identity):**
    For any `a ≠ 0` and `6 + a ≠ 0`, at `ρ = ρ_2(a) = (2 - a)/(6 + a)` BOTH the
    single-encounter exponent `-(2/a - 1) + 6ρ` and the double-encounter exponent
    `(5 - 6/a)ρ` equal `-θ_2(a)` identically. -/
theorem planar_exponent_match {a : α} (ha : a ≠ 0) (h6a : c6 α + a ≠ 0) :
    (-(c2 α / a - 1) + c6 α * rho2 a = -theta2 a) ∧
    ((c5 α - c6 α / a) * rho2 a = -theta2 a) := by
  have hden : a * (c6 α + a) ≠ 0 := fun h => by
    cases OrderedField.mul_eq_zero_iff.mp h with
    | inl h0 => exact ha h0
    | inr h0 => exact h6a h0
  have hmul_den : ∀ X Y : α, X * (a * (c6 α + a)) = Y * (a * (c6 α + a)) → X = Y := by
    intro X Y h
    have h1 : X * (a * (c6 α + a)) * (a * (c6 α + a))⁻¹ =
              Y * (a * (c6 α + a)) * (a * (c6 α + a))⁻¹ :=
      congrArg (· * (a * (c6 α + a))⁻¹) h
    rw [CommRing.mul_assoc X, CommRing.mul_assoc Y, OrderedField.mul_inv_cancel hden,
        CommRing.mul_one, CommRing.mul_one] at h1
    exact h1
  have hrhs : (-theta2 a) * (a * (c6 α + a)) = -((c2 α - a) * (c6 α - c5 α * a)) := by
    unfold theta2
    rw [CommRing.neg_mul, OrderedField.div_eq_mul_inv, CommRing.mul_assoc,
        OrderedField.inv_mul_cancel hden, CommRing.mul_one]
  have hcancel_a : ∀ u : α, (u / a) * (a * (c6 α + a)) = u * (c6 α + a) := by
    intro u
    rw [OrderedField.div_eq_mul_inv]
    calc u * a⁻¹ * (a * (c6 α + a)) = u * (c6 α + a) * (a⁻¹ * a) := by ac_rfl
      _ = u * (c6 α + a) * 1 := by rw [OrderedField.inv_mul_cancel ha]
      _ = u * (c6 α + a) := CommRing.mul_one _
  have hcancel_6a : ∀ u : α, (u / (c6 α + a)) * (a * (c6 α + a)) = u * a := by
    intro u
    rw [OrderedField.div_eq_mul_inv]
    calc u * (c6 α + a)⁻¹ * (a * (c6 α + a)) = u * a * ((c6 α + a)⁻¹ * (c6 α + a)) := by ac_rfl
      _ = u * a * 1 := by rw [OrderedField.inv_mul_cancel h6a]
      _ = u * a := CommRing.mul_one _
  constructor
  · apply hmul_den
    rw [hrhs]
    unfold rho2
    rw [CommRing.right_distrib, CommRing.neg_mul, CommRing.sub_mul, hcancel_a, CommRing.one_mul,
        CommRing.mul_assoc (c6 α), hcancel_6a]
    have h6_eq : c6 α = c5 α + 1 := rfl
    have h1 : c6 α * c2 α * a = c2 α * a + c5 α * c2 α * a := by
      rw [h6_eq, CommRing.right_distrib, CommRing.one_mul, CommRing.right_distrib]; ac_rfl
    have h2 : c6 α * (a * a) = a * a + c5 α * (a * a) := by
      rw [h6_eq, CommRing.right_distrib, CommRing.one_mul]; ac_rfl
    have hL1 : -(c2 α * (c6 α + a) - a * (c6 α + a)) =
               -(c2 α * c6 α) + -(c2 α * a) + a * c6 α + a * a := by
      rw [CommRing.left_distrib, CommRing.left_distrib, CommRing.sub_eq_add_neg,
          CommRing.neg_add_rev, CommRing.neg_neg, CommRing.neg_add_rev]; ac_rfl
    have hL2 : c6 α * ((c2 α - a) * a) = c6 α * c2 α * a + -(c6 α * (a * a)) := by
      rw [CommRing.sub_mul, CommRing.mul_sub, CommRing.sub_eq_add_neg, CommRing.mul_assoc]
    have hR : -((c2 α - a) * (c6 α - c5 α * a)) =
              -(c2 α * c6 α) + c5 α * c2 α * a + a * c6 α + -(c5 α * (a * a)) := by
      rw [CommRing.sub_mul, CommRing.mul_sub, CommRing.mul_sub,
          CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
          CommRing.neg_add_rev, CommRing.neg_add_rev, CommRing.neg_neg,
          CommRing.neg_add_rev, CommRing.neg_neg, CommRing.neg_add_rev, CommRing.neg_neg]
      have ha1 : c2 α * (c5 α * a) = c5 α * c2 α * a := by ac_rfl
      have ha2 : a * (c5 α * a) = c5 α * (a * a) := by ac_rfl
      rw [ha1, ha2]; ac_rfl
    rw [hL1, hL2, hR, h1, h2, CommRing.neg_add_rev]
    calc -(c2 α * c6 α) + -(c2 α * a) + a * c6 α + a * a +
           (c2 α * a + c5 α * c2 α * a + (-(a * a) + -(c5 α * (a * a))))
        = -(c2 α * c6 α) + c5 α * c2 α * a + a * c6 α + -(c5 α * (a * a)) +
          ((-(c2 α * a) + c2 α * a) + (a * a + -(a * a))) := by ac_rfl
      _ = -(c2 α * c6 α) + c5 α * c2 α * a + a * c6 α + -(c5 α * (a * a)) + (0 + 0) := by
          rw [CommRing.neg_add, CommRing.add_neg]
      _ = -(c2 α * c6 α) + c5 α * c2 α * a + a * c6 α + -(c5 α * (a * a)) := by
          rw [CommRing.add_zero, CommRing.add_zero]
  · apply hmul_den
    rw [hrhs]
    unfold rho2
    have hsplit : (c5 α - c6 α / a) * ((c2 α - a) / (c6 α + a)) * (a * (c6 α + a)) =
                  ((c5 α - c6 α / a) * a) * (((c2 α - a) / (c6 α + a)) * (c6 α + a)) := by ac_rfl
    rw [hsplit]
    have hA : (c5 α - c6 α / a) * a = c5 α * a - c6 α := by
      rw [CommRing.sub_mul, OrderedField.div_eq_mul_inv, CommRing.mul_assoc,
          OrderedField.inv_mul_cancel ha, CommRing.mul_one]
    have hB : ((c2 α - a) / (c6 α + a)) * (c6 α + a) = c2 α - a := by
      rw [OrderedField.div_eq_mul_inv, CommRing.mul_assoc,
          OrderedField.inv_mul_cancel h6a, CommRing.mul_one]
    rw [hA, hB]
    have hneg : c5 α * a - c6 α = -(c6 α - c5 α * a) := by
      rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.neg_add_rev, CommRing.neg_neg]
      ac_rfl
    rw [hneg, CommRing.neg_mul, CommRing.mul_comm]

/-- **Theorem 1(b) (Spatial 4-Body Exponent Balancing Identity):**
    For any `a ≠ 0`, at `ρ = ρ_3(a) = (2 - a) / 4` BOTH the single-encounter exponent
    `-2(2/a - 1) + 6ρ` and the double-encounter exponent `(6 - 8/a)ρ` equal `-θ_3(a)`. -/
theorem spatial_exponent_match {a : α} (ha : a ≠ 0) :
    (-c2 α * (c2 α / a - 1) + c6 α * rho3 a = -theta3 a) ∧
    ((c6 α - c8 α / a) * rho3 a = -theta3 a) := by
  have h2ne : c2 α ≠ 0 := fun h => (OrderedCommRing.ne_of_lt zero_lt_c2) h.symm
  have h4ne : c4 α ≠ 0 := fun h => (OrderedCommRing.ne_of_lt zero_lt_c4) h.symm
  have h4a : c4 α * a ≠ 0 := fun h => by
    cases OrderedField.mul_eq_zero_iff.mp h with
    | inl h0 => exact h4ne h0
    | inr h0 => exact ha h0
  have h2a : c2 α * a ≠ 0 := fun h => by
    cases OrderedField.mul_eq_zero_iff.mp h with
    | inl h0 => exact h2ne h0
    | inr h0 => exact ha h0
  have hmul_4a : ∀ X Y : α, X * (c4 α * a) = Y * (c4 α * a) → X = Y := by
    intro X Y h
    have h1 : X * (c4 α * a) * (c4 α * a)⁻¹ = Y * (c4 α * a) * (c4 α * a)⁻¹ :=
      congrArg (· * (c4 α * a)⁻¹) h
    rw [CommRing.mul_assoc X, CommRing.mul_assoc Y, OrderedField.mul_inv_cancel h4a,
        CommRing.mul_one, CommRing.mul_one] at h1
    exact h1
  have hrhs : (-theta3 a) * (c4 α * a) = -c2 α * ((c2 α - a) * (c4 α - c3 α * a)) := by
    unfold theta3
    rw [CommRing.neg_mul, OrderedField.div_eq_mul_inv]
    have hstep : ((c2 α - a) * (c4 α - c3 α * a)) * (c2 α * a)⁻¹ * (c4 α * a) =
                 c2 α * ((c2 α - a) * (c4 α - c3 α * a)) := by
      conv => lhs; arg 2; rw [c4_eq_22]
      calc ((c2 α - a) * (c4 α - c3 α * a)) * (c2 α * a)⁻¹ * (c2 α * c2 α * a)
          = c2 α * ((c2 α - a) * (c4 α - c3 α * a)) * ((c2 α * a)⁻¹ * (c2 α * a)) := by ac_rfl
        _ = c2 α * ((c2 α - a) * (c4 α - c3 α * a)) * 1 := by rw [OrderedField.inv_mul_cancel h2a]
        _ = c2 α * ((c2 α - a) * (c4 α - c3 α * a)) := CommRing.mul_one _
    rw [hstep, CommRing.neg_mul]
  constructor
  · apply hmul_4a
    rw [hrhs]
    unfold rho3
    have hA : (-c2 α * (c2 α / a - 1)) * (c4 α * a) = -c2 α * (c2 α * c4 α - c4 α * a) := by
      rw [CommRing.mul_assoc (-c2 α), CommRing.sub_mul, CommRing.one_mul]
      have hdiv : (c2 α / a) * (c4 α * a) = c2 α * c4 α := by
        rw [OrderedField.div_eq_mul_inv]
        calc c2 α * a⁻¹ * (c4 α * a) = c2 α * c4 α * (a⁻¹ * a) := by ac_rfl
          _ = c2 α * c4 α * 1 := by rw [OrderedField.inv_mul_cancel ha]
          _ = c2 α * c4 α := CommRing.mul_one _
      rw [hdiv]
    have hB : (c6 α * ((c2 α - a) / c4 α)) * (c4 α * a) = c2 α * (c3 α * a * (c2 α - a)) := by
      rw [OrderedField.div_eq_mul_inv, c6_eq_23]
      calc c2 α * c3 α * ((c2 α - a) * (c4 α)⁻¹) * (c4 α * a)
          = c2 α * (c3 α * a * (c2 α - a)) * ((c4 α)⁻¹ * c4 α) := by ac_rfl
        _ = c2 α * (c3 α * a * (c2 α - a)) * 1 := by rw [OrderedField.inv_mul_cancel h4ne]
        _ = c2 α * (c3 α * a * (c2 α - a)) := CommRing.mul_one _
    rw [CommRing.right_distrib, hA, hB]
    have hfactor : -c2 α * (c2 α * c4 α - c4 α * a) + c2 α * (c3 α * a * (c2 α - a)) =
                   -c2 α * ((c2 α * c4 α - c4 α * a) - c3 α * a * (c2 α - a)) := by
      rw [CommRing.mul_sub (-c2 α) (c2 α * c4 α - c4 α * a), CommRing.neg_mul, CommRing.neg_mul,
          CommRing.sub_eq_add_neg (-(c2 α * (c2 α * c4 α - c4 α * a))), CommRing.neg_neg]
    rw [hfactor]
    apply congrArg (-c2 α * ·)
    rw [CommRing.sub_mul, CommRing.mul_sub, CommRing.mul_sub, CommRing.mul_sub]
    rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
        CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
        CommRing.neg_add_rev, CommRing.neg_neg, CommRing.neg_add_rev, CommRing.neg_neg]
    ac_rfl
  · apply hmul_4a
    rw [hrhs]
    unfold rho3
    have hsplit : (c6 α - c8 α / a) * ((c2 α - a) / c4 α) * (c4 α * a) =
                  ((c6 α - c8 α / a) * a) * (((c2 α - a) / c4 α) * c4 α) := by ac_rfl
    rw [hsplit]
    have hA : (c6 α - c8 α / a) * a = -c2 α * (c4 α - c3 α * a) := by
      rw [CommRing.sub_mul, OrderedField.div_eq_mul_inv, CommRing.mul_assoc,
          OrderedField.inv_mul_cancel ha, CommRing.mul_one, c6_eq_23, c8_eq_24]
      rw [CommRing.mul_sub, CommRing.neg_mul, CommRing.neg_mul, CommRing.sub_eq_add_neg,
          CommRing.sub_eq_add_neg, CommRing.neg_neg]
      have : c2 α * (c3 α * a) = c2 α * c3 α * a := by ac_rfl
      rw [this]; ac_rfl
    have hB : ((c2 α - a) / c4 α) * c4 α = c2 α - a := by
      rw [OrderedField.div_eq_mul_inv, CommRing.mul_assoc, OrderedField.inv_mul_cancel h4ne,
          CommRing.mul_one]
    rw [hA, hB]
    ac_rfl

/-- **Theorem 1(c) (Strict Positivity of Planar Decay Exponent on `0 < a < 6/5`):** -/
theorem planar_theta2_pos {a : α} (ha : 0 < a) (h56 : c5 α * a < c6 α) :
    0 < theta2 a := by
  unfold theta2
  have ha2 : a < c2 α := by
    have h6_lt_10 : c6 α < c5 α * c2 α := by
      have h52 : c5 α * c2 α = c6 α + c4 α := by
        unfold c6 c5 c4 c3 c2
        rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib,
            CommRing.left_distrib, CommRing.mul_one]
        ac_rfl
      rw [h52]
      have h := OrderedCommRing.add_lt_add_left zero_lt_c4 (c6 α)
      rw [CommRing.add_zero] at h
      exact h
    have h5a_lt : c5 α * a < c5 α * c2 α :=
      OrderedCommRing.lt_of_le_of_lt (OrderedCommRing.le_of_lt h56) h6_lt_10
    have h5ne : c5 α ≠ 0 := fun h => (OrderedCommRing.ne_of_lt zero_lt_c5) h.symm
    have hsub := sub_pos_pc h5a_lt
    rw [← CommRing.mul_sub] at hsub
    have hmul := mul_pos_pc (inv_pos_pc zero_lt_c5) hsub
    rw [← CommRing.mul_assoc, OrderedField.inv_mul_cancel h5ne, CommRing.one_mul] at hmul
    have hadd := OrderedCommRing.add_lt_add_right hmul a
    rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc,
        CommRing.neg_add, CommRing.add_zero] at hadd
    exact hadd
  exact div_pos_pc (mul_pos_pc (sub_pos_pc ha2) (sub_pos_pc h56))
                   (mul_pos_pc ha (add_pos_pc zero_lt_c6 ha))

/-- **Theorem 1(d) (Strict Positivity of Spatial Decay Exponent on `0 < a < 4/3`):** -/
theorem spatial_theta3_pos {a : α} (ha : 0 < a) (h34 : c3 α * a < c4 α) :
    0 < theta3 a := by
  unfold theta3
  have ha2 : a < c2 α := by
    have h4_lt_6 : c4 α < c3 α * c2 α := by
      have h32 : c3 α * c2 α = c4 α + c2 α := by
        unfold c4 c3 c2
        rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.left_distrib, CommRing.mul_one]
        ac_rfl
      rw [h32]
      have h := OrderedCommRing.add_lt_add_left zero_lt_c2 (c4 α)
      rw [CommRing.add_zero] at h
      exact h
    have h3a_lt : c3 α * a < c3 α * c2 α :=
      OrderedCommRing.lt_of_le_of_lt (OrderedCommRing.le_of_lt h34) h4_lt_6
    have h3ne : c3 α ≠ 0 := fun h => (OrderedCommRing.ne_of_lt zero_lt_c3) h.symm
    have hsub := sub_pos_pc h3a_lt
    rw [← CommRing.mul_sub] at hsub
    have hmul := mul_pos_pc (inv_pos_pc zero_lt_c3) hsub
    rw [← CommRing.mul_assoc, OrderedField.inv_mul_cancel h3ne, CommRing.one_mul] at hmul
    have hadd := OrderedCommRing.add_lt_add_right hmul a
    rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc,
        CommRing.neg_add, CommRing.add_zero] at hadd
    exact hadd
  exact div_pos_pc (mul_pos_pc (sub_pos_pc ha2) (sub_pos_pc h34))
                   (mul_pos_pc zero_lt_c2 ha)

/-- **Theorem 1(e) (Strict Scale Separation `0 < ρ_2(a) < 1` and `0 < ρ_3(a) < 1` for `0 < a < 2`):** -/
theorem scale_separation_bounds {a : α} (ha : 0 < a) (ha2 : a < c2 α) :
    (0 < rho2 a ∧ rho2 a < 1) ∧ (0 < rho3 a ∧ rho3 a < 1) := by
  have h2ma : 0 < c2 α - a := sub_pos_pc ha2
  have h6a : 0 < c6 α + a := add_pos_pc zero_lt_c6 ha
  have h6ane : c6 α + a ≠ 0 := fun h => (OrderedCommRing.ne_of_lt h6a) h.symm
  have h4ne : c4 α ≠ 0 := fun h => (OrderedCommRing.ne_of_lt zero_lt_c4) h.symm
  have hneg : -a < 0 := by
    have h0 := OrderedCommRing.add_lt_add_right ha (-a)
    rw [CommRing.zero_add, CommRing.add_neg] at h0
    exact h0
  have h2ma_lt_2 : c2 α - a < c2 α := by
    have h := OrderedCommRing.add_lt_add_left hneg (c2 α)
    rw [CommRing.add_zero, ← CommRing.sub_eq_add_neg] at h
    exact h
  have h24 : c2 α < c4 α := by
    have h : c4 α = c2 α + c2 α := by unfold c4 c3 c2; ac_rfl
    rw [h]
    have h0 := OrderedCommRing.add_lt_add_left zero_lt_c2 (c2 α)
    rw [CommRing.add_zero] at h0
    exact h0
  have h26 : c2 α < c6 α := by
    have h : c6 α = c4 α + c2 α := by unfold c6 c5 c4 c3 c2; ac_rfl
    rw [h]
    have h0 := OrderedCommRing.add_lt_add_right zero_lt_c4 (c2 α)
    rw [CommRing.zero_add] at h0
    exact h0
  refine ⟨⟨div_pos_pc h2ma h6a, ?_⟩, ⟨div_pos_pc h2ma zero_lt_c4, ?_⟩⟩
  · have hlt : c2 α - a < c6 α + a := by
      have h66a : c6 α < c6 α + a := by
        have h := OrderedCommRing.add_lt_add_left ha (c6 α)
        rw [CommRing.add_zero] at h
        exact h
      exact OrderedCommRing.lt_of_le_of_lt (OrderedCommRing.le_of_lt
              (OrderedCommRing.lt_of_le_of_lt (OrderedCommRing.le_of_lt h2ma_lt_2) h26)) h66a
    have hsub := mul_pos_pc (sub_pos_pc hlt) (inv_pos_pc h6a)
    rw [CommRing.sub_mul, OrderedField.mul_inv_cancel h6ane, ← OrderedField.div_eq_mul_inv] at hsub
    have hadd := OrderedCommRing.add_lt_add_right hsub (rho2 a)
    rw [CommRing.zero_add, CommRing.sub_eq_add_neg 1, CommRing.add_assoc] at hadd
    change rho2 a < 1 + (-rho2 a + rho2 a) at hadd
    rw [CommRing.neg_add, CommRing.add_zero] at hadd
    exact hadd
  · have hlt : c2 α - a < c4 α :=
      OrderedCommRing.lt_of_le_of_lt (OrderedCommRing.le_of_lt h2ma_lt_2) h24
    have hsub := mul_pos_pc (sub_pos_pc hlt) (inv_pos_pc zero_lt_c4)
    rw [CommRing.sub_mul, OrderedField.mul_inv_cancel h4ne, ← OrderedField.div_eq_mul_inv] at hsub
    have hadd := OrderedCommRing.add_lt_add_right hsub (rho3 a)
    rw [CommRing.zero_add, CommRing.sub_eq_add_neg 1, CommRing.add_assoc] at hadd
    change rho3 a < 1 + (-rho3 a + rho3 a) at hadd
    rw [CommRing.neg_add, CommRing.add_zero] at hadd
    exact hadd

/-- **Theorem 2 (Strong-Force Lagrange-Jacobi Upper Bound for `α ≥ 2`, All `N ≥ 2`):**
    Over ANY `OrderedField`, whenever `2 ≤ a` and `0 ≤ U`, `4H + 2(2 - a)U ≤ 4H`. -/
theorem strong_force_lagrange_jacobi_bound {H U a : α} (ha : c2 α ≤ a) (hU : 0 ≤ U) :
    c4 α * H + c2 α * ((c2 α - a) * U) ≤ c4 α * H := by
  have hneg : c2 α - a ≤ 0 := by
    have h := OrderedCommRing.add_le_add_right ha (-a)
    rw [CommRing.add_neg, ← CommRing.sub_eq_add_neg] at h
    exact h
  have hprod : c2 α * ((c2 α - a) * U) ≤ 0 := by
    have h1 := OrderedCommRing.mul_nonneg (OrderedCommRing.neg_nonneg_of_nonpos hneg) hU
    have h2 := OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt zero_lt_c2) h1
    rw [CommRing.neg_mul, CommRing.mul_neg] at h2
    have h3 := OrderedCommRing.neg_le_neg h2
    rw [CommRing.neg_neg, CommRing.neg_zero] at h3
    exact h3
  have hadd := OrderedCommRing.add_le_add_left hprod (c4 α * H)
  rw [CommRing.add_zero] at hadd
  exact hadd

end PowerLawCompletenessAlgebra

/-! ## Exact Rational Evaluations & Non-Vacuity Witnesses over `Q` -/

private theorem q2 : c2 Q = Q.ofInt 2 := by unfold c2; apply Quotient.sound; rfl
private theorem q3 : c3 Q = Q.ofInt 3 := by unfold c3; rw [q2]; apply Quotient.sound; rfl
private theorem q4 : c4 Q = Q.ofInt 4 := by unfold c4; rw [q3]; apply Quotient.sound; rfl
private theorem q5 : c5 Q = Q.ofInt 5 := by unfold c5; rw [q4]; apply Quotient.sound; rfl
private theorem q6 : c6 Q = Q.ofInt 6 := by unfold c6; rw [q5]; apply Quotient.sound; rfl

/-- **Theorem 1(f) (Exact Newtonian Recovery & Non-Newtonian Rational Witnesses in `Q`):** -/
theorem newtonian_and_powerlaw_exponents_Q :
    (theta2 (Q.ofInt 1) = Q.mk 1 7 (by omega) ∧
     theta3 (Q.ofInt 1) = Q.mk 1 2 (by omega) ∧
     rho2 (Q.ofInt 1) = Q.mk 1 7 (by omega) ∧
     rho3 (Q.ofInt 1) = Q.mk 1 4 (by omega)) ∧
    (theta2 (Q.mk 1 2 (by omega)) = Q.mk 21 13 (by omega) ∧
     theta3 (Q.mk 1 2 (by omega)) = Q.mk 15 4 (by omega)) ∧
    (theta2 (Q.mk 11 10 (by omega)) = Q.mk 45 781 (by omega) ∧
     theta3 (Q.mk 11 10 (by omega)) = Q.mk 63 220 (by omega)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold theta2; rw [q2, q5, q6]; apply Quotient.sound; rfl
  · unfold theta3; rw [q2, q3, q4]; apply Quotient.sound; rfl
  · unfold rho2; rw [q2, q6]; apply Quotient.sound; rfl
  · unfold rho3; rw [q2, q4]; apply Quotient.sound; rfl
  · unfold theta2; rw [q2, q5, q6]; apply Quotient.sound; rfl
  · unfold theta3; rw [q2, q3, q4]; apply Quotient.sound; rfl
  · unfold theta2; rw [q2, q5, q6]; apply Quotient.sound; rfl
  · unfold theta3; rw [q2, q3, q4]; apply Quotient.sound; rfl

/-- Mandatory non-vacuity witness: `α = 11/10 ∈ (1, 6/5)` gives `0 < theta2 (11/10)`. -/
example : (0 : Q) < theta2 (Q.mk 11 10 (by omega)) := by
  apply planar_theta2_pos
  · rw [OrderedCommRing.lt_iff_le_not_le]
    exact ⟨by show (0 : Int) * 10 ≤ 11 * 1; omega, fun h => by have : (11 : Int) * 1 ≤ 0 * 10 := h; omega⟩
  · rw [q5, q6, OrderedCommRing.lt_iff_le_not_le]
    exact ⟨by show (55 : Int) * 1 ≤ 6 * 10; omega, fun h => by have : (6 : Int) * 10 ≤ 55 * 1 := h; omega⟩

end NBody
