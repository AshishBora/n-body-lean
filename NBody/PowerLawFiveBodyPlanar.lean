/-
  NBody/PowerLawFiveBodyPlanar.lean
  Paper 14 (`NB-POWERLAW-5BODY-2D`): Polynomial High-Speed Volume Decay, L^p Speed
  Integrability, and Almost-Everywhere Global Completeness for the Planar Power-Law
  Five-Body Problem.
  Machine-verifies:
    1. Strict monotonicity of the planar five-body threshold cubic
       Q5(a) = 41*a^3 - 36*a^2 + 28*a - 16 via the sum-of-squares identity
       41 * (123*a^2 - 72*a + 28) = 3*(41*a - 12)^2 + 716 > 0;
       (even simpler: 123 * (123*a^2 - 72*a + 28) = (123*a - 36)^2 + 2148 > 0, or
       41 * Q5'(a) = (123*a - 36)*(41*a - 12) + 716 = 3*(41*a - 12)^2 + 716 > 0!)
    2. Planar single-pair (1 - 2/a < 0) and two-internal-mode (3 - 6/a < 0) flux decay
       for all a ∈ (0, 2), recovering -1 and -3 at Newtonian a = 1;
    3. Exact planar Regime IV sign equivalence δ_{2D,4}(a) > 0 ↔ Q5(a) < 0 for a > 0;
    4. Exact rational bracketing of the unique real root α_{2D,★} ∈ (699/1000, 7/10)
       with Q5(2/3) = -32/27 < 0, Q5(699/1000) < 0, and Q5(7/10) = 23/1000 > 0;
    5. Exact sub-Newtonian planar witnesses at a = 1/2 (θ = 3/16) and a = 2/3 (δ = 6/25, θ = 3/64);
    6. Explicit strictly-interior rational witness at a = 69/100 > 2/3 satisfying all
       strict planar LP inequalities simultaneously with δ > 3/40 and θ_{5,2} > 1/100.
  Zero external dependencies, standard axioms only.
-/
import NBody.PowerLawFiveBody

namespace NBody

/-! ## Ring constants and planar five-body threshold polynomial -/

def c7 (α : Type) [CommRing α] : α := c6 α + 1
def c16 (α : Type) [CommRing α] : α := c10 α + c6 α
def c17 (α : Type) [CommRing α] : α := c16 α + 1
def c28 (α : Type) [CommRing α] : α := c24 α + c4 α
def c36 (α : Type) [CommRing α] : α := c24 α + c12 α
def c41 (α : Type) [CommRing α] : α := c36 α + c5 α
def c123 (α : Type) [CommRing α] : α := c41 α + c41 α + c41 α

/-- The planar five-body threshold cubic `Q5(a) = 41 a^3 - 36 a^2 + 28 a - 16`. -/
def planarFiveBodyCubic {α : Type} [CommRing α] (a : α) : α :=
  c41 α * (a * (a * a)) - c36 α * (a * a) + c28 α * a - c16 α

/-- Derivative of `planarFiveBodyCubic`: `Q5'(a) = 123 a^2 - 72 a + 28`. -/
def planarFiveBodyCubicDeriv {α : Type} [CommRing α] (a : α) : α :=
  c123 α * (a * a) - c72 α * a + c28 α

/-- Planar Regime III (`α ∈ [α_2, α_3]`) optimal exponent
    `δ_{2D,3}(a) = 3(2 - a)(4 - 5a) / (a(18 a^2 + 7 a + 4))`. -/
def deltaPlanar3 {α : Type} [OrderedField α] (a : α) : α :=
  (c3 α * (c2 α - a) * (c4 α - c5 α * a)) / (a * (c18 α * (a * a) + c7 α * a + c4 α))

/-- Planar Regime IV (`α ∈ [α_3, α_{2D,★})`) optimal exponent
    `δ_{2D,4}(a) = -3 Q5(a) / (a(17 a^2 + 4 a + 8))`. -/
def deltaPlanar4 {α : Type} [OrderedField α] (a : α) : α :=
  (-(c3 α * planarFiveBodyCubic a)) / (a * (c17 α * (a * a) + c4 α * a + c8 α))

/-- Overall planar five-body high-speed volume decay exponent
    `θ_{5,2}(a, d) = (2/a - 1) * d / (10 + d)`. -/
def theta5Planar {α : Type} [OrderedField α] (a d : α) : α :=
  ((c2 α / a - 1) * d) / (c10 α + d)

section PlanarFiveBodyOrderedField

variable {α : Type} [OrderedField α]

private theorem add_pos_pfb {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 : 0 + b < a + b := OrderedCommRing.add_lt_add_right ha b
  rw [CommRing.zero_add] at h1
  exact OrderedCommRing.lt_of_lt_of_le hb (OrderedCommRing.le_of_lt h1)

private theorem mul_pos_pfb {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hnn : 0 ≤ a * b :=
    OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt ha) (OrderedCommRing.le_of_lt hb)
  rw [OrderedCommRing.lt_iff_le_not_le]
  refine ⟨hnn, fun hle => ?_⟩
  have h0 : a * b = 0 := OrderedCommRing.le_antisymm hle hnn
  cases OrderedField.mul_eq_zero_iff.mp h0 with
  | inl ha0 => exact (OrderedCommRing.ne_of_lt ha) ha0.symm
  | inr hb0 => exact (OrderedCommRing.ne_of_lt hb) hb0.symm

private theorem inv_pos_pfb {a : α} (ha : 0 < a) : 0 < a⁻¹ := by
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

private theorem div_pos_pfb {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [OrderedField.div_eq_mul_inv]
  exact mul_pos_pfb ha (inv_pos_pfb hb)

private theorem sub_pos_pfb {a b : α} (h : b < a) : 0 < a - b := by
  have h1 : b + (-b) < a + (-b) := OrderedCommRing.add_lt_add_right h (-b)
  rw [CommRing.add_neg] at h1
  rw [CommRing.sub_eq_add_neg]
  exact h1

private theorem lt_of_sub_pos_pfb {a b : α} (h : 0 < a - b) : b < a := by
  have h1 : 0 + b < (a - b) + b := OrderedCommRing.add_lt_add_right h b
  rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc,
      CommRing.neg_add, CommRing.add_zero] at h1
  exact h1

private theorem sq_nonneg_pfb (x : α) : 0 ≤ x * x := by
  cases OrderedCommRing.le_total (0 : α) x with
  | inl h => exact OrderedCommRing.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -x := OrderedCommRing.neg_nonneg_of_nonpos h
    have hmul : 0 ≤ (-x) * (-x) := OrderedCommRing.mul_nonneg hn hn
    rw [CommRing.neg_mul, CommRing.mul_neg, CommRing.neg_neg] at hmul
    exact hmul

private theorem zero_lt_one_pfb : (0 : α) < 1 := by
  rw [OrderedCommRing.lt_iff_le_not_le]
  exact ⟨zero_le_one_ring, fun h => OrderedField.zero_ne_one (OrderedCommRing.le_antisymm zero_le_one_ring h)⟩

private theorem zero_lt_c2_pfb : (0 : α) < c2 α := add_pos_pfb zero_lt_one_pfb zero_lt_one_pfb
private theorem zero_lt_c3_pfb : (0 : α) < c3 α := add_pos_pfb zero_lt_c2_pfb zero_lt_one_pfb
private theorem zero_lt_c4_pfb : (0 : α) < c4 α := add_pos_pfb zero_lt_c3_pfb zero_lt_one_pfb
private theorem zero_lt_c5_pfb : (0 : α) < c5 α := add_pos_pfb zero_lt_c4_pfb zero_lt_one_pfb
private theorem zero_lt_c6_pfb : (0 : α) < c6 α := add_pos_pfb zero_lt_c5_pfb zero_lt_one_pfb
private theorem zero_lt_c8_pfb : (0 : α) < c8 α := add_pos_pfb zero_lt_c6_pfb zero_lt_c2_pfb
private theorem zero_lt_c10_pfb : (0 : α) < c10 α := add_pos_pfb zero_lt_c5_pfb zero_lt_c5_pfb
private theorem zero_lt_c12_pfb : (0 : α) < c12 α := add_pos_pfb zero_lt_c6_pfb zero_lt_c6_pfb
private theorem zero_lt_c16_pfb : (0 : α) < c16 α := add_pos_pfb zero_lt_c10_pfb zero_lt_c6_pfb
private theorem zero_lt_c17_pfb : (0 : α) < c17 α := add_pos_pfb zero_lt_c16_pfb zero_lt_one_pfb
private theorem zero_lt_c24_pfb : (0 : α) < c24 α := add_pos_pfb zero_lt_c12_pfb zero_lt_c12_pfb
private theorem zero_lt_c36_pfb : (0 : α) < c36 α := add_pos_pfb zero_lt_c24_pfb zero_lt_c12_pfb
private theorem zero_lt_c41_pfb : (0 : α) < c41 α := add_pos_pfb zero_lt_c36_pfb zero_lt_c5_pfb

/-- **Theorem 1 (Strict Monotonicity of the Planar Five-Body Threshold Cubic):**
    Over any ordered field, `41 * Q5'(a) = 3 * (41 a - 12)^2 + (41 * 28 - 3 * 12^2)`
    with `41 * 28 - 3 * 12^2 = 1148 - 432 = 716 > 0`, and therefore
    `Q5'(a) = 123 a^2 - 72 a + 28 > 0` for all `a`.
    Hence `Q5` is strictly increasing on ℝ and has a unique real root `α_{2D,★}`. -/
theorem planarFiveBody_cubic_deriv_pos (a : α) :
    c41 α * planarFiveBodyCubicDeriv a =
      c3 α * ((c41 α * a - c12 α) * (c41 α * a - c12 α)) + (c41 α * c28 α - c3 α * (c12 α * c12 α)) ∧
    0 < planarFiveBodyCubicDeriv a := by
  have h123 : c123 α = c3 α * c41 α := by
    unfold c123 c3 c2; simp only [CommRing.right_distrib, CommRing.one_mul]
  have h72 : c72 α = c3 α * (c12 α + c12 α) := by
    unfold c72 c24 c3 c2; simp only [CommRing.right_distrib, CommRing.one_mul]
  have hid : c41 α * planarFiveBodyCubicDeriv a =
      c3 α * ((c41 α * a - c12 α) * (c41 α * a - c12 α)) + (c41 α * c28 α - c3 α * (c12 α * c12 α)) := by
    have hsq : (c41 α * a - c12 α) * (c41 α * a - c12 α) =
        (c41 α * c41 α) * (a * a) - c41 α * (c12 α + c12 α) * a + c12 α * c12 α := by
      rw [CommRing.sub_eq_add_neg, CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib,
          CommRing.mul_neg, CommRing.neg_mul, CommRing.neg_mul, CommRing.mul_neg, CommRing.neg_neg,
          CommRing.sub_eq_add_neg, CommRing.left_distrib (c41 α) (c12 α) (c12 α),
          CommRing.right_distrib, CommRing.neg_add_rev]
      have hs1 : (c41 α * a) * (c41 α * a) = (c41 α * c41 α) * (a * a) := by ac_rfl
      have hs2 : (c41 α * a) * c12 α = c41 α * c12 α * a := by ac_rfl
      have hs3 : c12 α * (c41 α * a) = c41 α * c12 α * a := by ac_rfl
      rw [hs1, hs2, hs3]
      ac_rfl
    rw [hsq, CommRing.left_distrib, CommRing.mul_sub, CommRing.sub_eq_add_neg,
        CommRing.add_assoc, CommRing.add_comm (c3 α * (c12 α * c12 α)),
        CommRing.sub_eq_add_neg, CommRing.add_assoc (c41 α * c28 α),
        CommRing.neg_add, CommRing.add_zero]
    unfold planarFiveBodyCubicDeriv
    rw [CommRing.left_distrib, CommRing.mul_sub, CommRing.sub_eq_add_neg, h123, h72]
    have ht1 : c41 α * (c3 α * c41 α * (a * a)) = c3 α * (c41 α * c41 α * (a * a)) := by ac_rfl
    have ht2 : c41 α * (c3 α * (c12 α + c12 α) * a) = c3 α * (c41 α * (c12 α + c12 α) * a) := by ac_rfl
    rw [ht1, ht2]
    ac_rfl
  refine ⟨hid, ?_⟩
  -- Prove 41 * 28 - 3 * 12^2 > 0 via 41 > 36 = 3 * 12 and 28 > 12!
  have hconst : 0 < c41 α * c28 α - c3 α * (c12 α * c12 α) := by
    have h36 : c3 α * c12 α = c36 α := by
      unfold c36 c24 c3 c2; simp only [CommRing.right_distrib, CommRing.one_mul]
    have h3_12_12 : c3 α * (c12 α * c12 α) = c36 α * c12 α := by
      rw [← CommRing.mul_assoc, h36]
    rw [h3_12_12]
    have h41_gt : c36 α < c41 α := by
      unfold c41
      have h := OrderedCommRing.add_lt_add_right (zero_lt_c5_pfb (α := α)) (c36 α)
      rw [CommRing.zero_add, CommRing.add_comm] at h; exact h
    have h28_gt : c12 α < c28 α := by
      unfold c28 c24
      have h12_lt_24 : c12 α < c12 α + c12 α := by
        have h := OrderedCommRing.add_lt_add_right (zero_lt_c12_pfb (α := α)) (c12 α)
        rw [CommRing.zero_add] at h; exact h
      have h24_lt_28 : c12 α + c12 α < (c12 α + c12 α) + c4 α := by
        have h := OrderedCommRing.add_lt_add_right (zero_lt_c4_pfb (α := α)) (c12 α + c12 α)
        rw [CommRing.zero_add, CommRing.add_comm (c4 α)] at h; exact h
      exact OrderedCommRing.lt_of_lt_of_le h12_lt_24 (OrderedCommRing.le_of_lt h24_lt_28)
    have hprod1 : c36 α * c12 α < c41 α * c12 α := by
      have h := mul_pos_pfb (sub_pos_pfb h41_gt) (zero_lt_c12_pfb (α := α))
      rw [CommRing.sub_mul] at h; exact lt_of_sub_pos_pfb h
    have hprod2 : c41 α * c12 α < c41 α * c28 α := by
      have h := mul_pos_pfb (zero_lt_c41_pfb (α := α)) (sub_pos_pfb h28_gt)
      rw [CommRing.mul_sub] at h; exact lt_of_sub_pos_pfb h
    exact sub_pos_pfb (OrderedCommRing.lt_of_lt_of_le hprod1 (OrderedCommRing.le_of_lt hprod2))
  have hrhs_pos : 0 < c3 α * ((c41 α * a - c12 α) * (c41 α * a - c12 α)) +
      (c41 α * c28 α - c3 α * (c12 α * c12 α)) := by
    have hsq := OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt (zero_lt_c3_pfb (α := α)))
      (sq_nonneg_pfb (c41 α * a - c12 α))
    have h1 := OrderedCommRing.add_le_add_right hsq (c41 α * c28 α - c3 α * (c12 α * c12 α))
    rw [CommRing.zero_add] at h1
    exact OrderedCommRing.lt_of_lt_of_le hconst h1
  rw [← hid] at hrhs_pos
  have h41ne : c41 α ≠ 0 := fun h => (OrderedCommRing.ne_of_lt (zero_lt_c41_pfb (α := α))) h.symm
  have hmul := mul_pos_pfb (inv_pos_pfb (zero_lt_c41_pfb (α := α))) hrhs_pos
  rw [← CommRing.mul_assoc, CommRing.mul_comm (c41 α)⁻¹ (c41 α),
      OrderedField.mul_inv_cancel h41ne, CommRing.one_mul] at hmul
  exact hmul

/-- **Theorem 2 (Planar Single-Pair and Two-Internal-Mode Flux Decay on `(0, 2)`):**
    For every `a ∈ (0, 2)`, both the planar single-pair exponent `1 - 2/a` and the
    planar two-internal-mode encounter exponent `3 - 6/a` are strictly negative,
    recovering `-1` and `-3` at Newtonian `a = 1`. -/
theorem planarFiveBody_single_pair_and_internal_decay {a : α}
    (ha0 : 0 < a) (ha2 : a < c2 α) :
    1 - c2 α / a < 0 ∧ c3 α - c6 α / a < 0 := by
  have hane : a ≠ 0 := fun h => (OrderedCommRing.ne_of_lt ha0) h.symm
  have h2ma : 0 < c2 α - a := sub_pos_pfb ha2
  have h6eq : c6 α = c3 α * c2 α := by
    unfold c6 c5 c4 c3 c2; rw [CommRing.left_distrib, CommRing.mul_one]; ac_rfl
  constructor
  · have hpos : 0 < c2 α / a - 1 := by
      have h1 : 0 < (c2 α - a) / a := div_pos_pfb h2ma ha0
      have heq : (c2 α - a) / a = c2 α / a - 1 := by
        rw [OrderedField.div_eq_mul_inv, CommRing.sub_mul, ← OrderedField.div_eq_mul_inv,
            OrderedField.mul_inv_cancel hane]
      rw [heq] at h1; exact h1
    have hlt := lt_of_sub_pos_pfb hpos
    have h2 := OrderedCommRing.add_lt_add_right hlt (-(c2 α / a))
    rw [CommRing.add_neg] at h2; rw [CommRing.sub_eq_add_neg]; exact h2
  · have hpos : 0 < c6 α / a - c3 α := by
      have h1 : 0 < (c3 α * (c2 α - a)) / a := div_pos_pfb (mul_pos_pfb zero_lt_c3_pfb h2ma) ha0
      have heq : (c3 α * (c2 α - a)) / a = c6 α / a - c3 α := by
        rw [CommRing.mul_sub, ← h6eq, OrderedField.div_eq_mul_inv, CommRing.sub_mul,
            ← OrderedField.div_eq_mul_inv, CommRing.mul_assoc,
            OrderedField.mul_inv_cancel hane, CommRing.mul_one]
      rw [heq] at h1; exact h1
    have hlt := lt_of_sub_pos_pfb hpos
    have h2 := OrderedCommRing.add_lt_add_right hlt (-(c6 α / a))
    rw [CommRing.add_neg] at h2; rw [CommRing.sub_eq_add_neg]; exact h2

/-- **Theorem 3 (Exact Planar Regime IV Cubic-Sign Equivalence for `α > 0`):**
    For every `a > 0` in an ordered field, the Regime IV denominator
    `a * (17 a^2 + 4 a + 8)` is strictly positive, and therefore
    `deltaPlanar4 a > 0 ↔ planarFiveBodyCubic a < 0`. -/
theorem planarFiveBody_regime4_pos_iff {a : α} (ha : 0 < a) :
    0 < a * (c17 α * (a * a) + c4 α * a + c8 α) ∧
    (0 < deltaPlanar4 a ↔ planarFiveBodyCubic a < 0) := by
  have hden : 0 < a * (c17 α * (a * a) + c4 α * a + c8 α) := by
    have h1 : 0 < c17 α * (a * a) := mul_pos_pfb zero_lt_c17_pfb (mul_pos_pfb ha ha)
    have h2 : 0 < c4 α * a := mul_pos_pfb zero_lt_c4_pfb ha
    exact mul_pos_pfb ha (add_pos_pfb (add_pos_pfb h1 h2) zero_lt_c8_pfb)
  refine ⟨hden, ?_⟩
  have hden_ne : a * (c17 α * (a * a) + c4 α * a + c8 α) ≠ 0 :=
    fun h => (OrderedCommRing.ne_of_lt hden) h.symm
  constructor
  · intro hpos
    unfold deltaPlanar4 at hpos
    have hnum : 0 < -(c3 α * planarFiveBodyCubic a) := by
      have hm := mul_pos_pfb hpos hden
      rw [OrderedField.div_eq_mul_inv, CommRing.mul_assoc,
          CommRing.mul_comm _ (a * (c17 α * (a * a) + c4 α * a + c8 α)),
          OrderedField.mul_inv_cancel hden_ne, CommRing.mul_one] at hm
      exact hm
    have h3ne : c3 α ≠ 0 := fun h => (OrderedCommRing.ne_of_lt (zero_lt_c3_pfb (α := α))) h.symm
    have hmul := mul_pos_pfb (inv_pos_pfb (zero_lt_c3_pfb (α := α))) hnum
    rw [CommRing.mul_neg, ← CommRing.mul_assoc, CommRing.mul_comm (c3 α)⁻¹ (c3 α),
        OrderedField.mul_inv_cancel h3ne, CommRing.one_mul] at hmul
    have hfin := OrderedCommRing.add_lt_add_right hmul (planarFiveBodyCubic a)
    rw [CommRing.zero_add, CommRing.neg_add] at hfin
    exact hfin
  · intro hlt
    have hneg : 0 < -planarFiveBodyCubic a := by
      have h1 := OrderedCommRing.add_lt_add_right hlt (-planarFiveBodyCubic a)
      rw [CommRing.zero_add, CommRing.add_neg] at h1
      exact h1
    have hnum : 0 < -(c3 α * planarFiveBodyCubic a) := by
      rw [← CommRing.mul_neg]
      exact mul_pos_pfb zero_lt_c3_pfb hneg
    unfold deltaPlanar4
    exact div_pos_pfb hnum hden

end PlanarFiveBodyOrderedField

/-! ## Exact Rational Verification over `Q` -/

private theorem q2_pfb : c2 Q = Q.ofInt 2 := by unfold c2; apply Quotient.sound; rfl
private theorem q3_pfb : c3 Q = Q.ofInt 3 := by unfold c3; rw [q2_pfb]; apply Quotient.sound; rfl
private theorem q4_pfb : c4 Q = Q.ofInt 4 := by unfold c4; rw [q3_pfb]; apply Quotient.sound; rfl
private theorem q5_pfb : c5 Q = Q.ofInt 5 := by unfold c5; rw [q4_pfb]; apply Quotient.sound; rfl
private theorem q6_pfb : c6 Q = Q.ofInt 6 := by unfold c6; rw [q5_pfb]; apply Quotient.sound; rfl
private theorem q7_pfb : c7 Q = Q.ofInt 7 := by unfold c7; rw [q6_pfb]; apply Quotient.sound; rfl
private theorem q8_pfb : c8 Q = Q.ofInt 8 := by unfold c8; rw [q6_pfb, q2_pfb]; apply Quotient.sound; rfl
private theorem q9_pfb : c9 Q = Q.ofInt 9 := by unfold c9; rw [q6_pfb, q3_pfb]; apply Quotient.sound; rfl
private theorem q10_pfb : c10 Q = Q.ofInt 10 := by unfold c10; rw [q5_pfb]; apply Quotient.sound; rfl
private theorem q12_pfb : c12 Q = Q.ofInt 12 := by unfold c12; rw [q6_pfb]; apply Quotient.sound; rfl
private theorem q16_pfb : c16 Q = Q.ofInt 16 := by unfold c16; rw [q10_pfb, q6_pfb]; apply Quotient.sound; rfl
private theorem q17_pfb : c17 Q = Q.ofInt 17 := by unfold c17; rw [q16_pfb]; apply Quotient.sound; rfl
private theorem q18_pfb : c18 Q = Q.ofInt 18 := by unfold c18; rw [q9_pfb]; apply Quotient.sound; rfl
private theorem q24_pfb : c24 Q = Q.ofInt 24 := by unfold c24; rw [q12_pfb]; apply Quotient.sound; rfl
private theorem q28_pfb : c28 Q = Q.ofInt 28 := by unfold c28; rw [q24_pfb, q4_pfb]; apply Quotient.sound; rfl
private theorem q36_pfb : c36 Q = Q.ofInt 36 := by unfold c36; rw [q24_pfb, q12_pfb]; apply Quotient.sound; rfl
private theorem q41_pfb : c41 Q = Q.ofInt 41 := by unfold c41; rw [q36_pfb, q5_pfb]; apply Quotient.sound; rfl

private theorem q0_pfb : (0 : Q) = Q.mk 0 1 (by omega) := by apply Quotient.sound; rfl

private theorem q_mk_lt_pfb {n1 n2 : Int} {d1 d2 : Nat} (h1 : d1 > 0) (h2 : d2 > 0)
    (hlt : n1 * (d2 : Int) < n2 * (d1 : Int)) : Q.mk n1 d1 h1 < Q.mk n2 d2 h2 := by
  rw [OrderedCommRing.lt_iff_le_not_le]
  exact ⟨by show n1 * (d2 : Int) ≤ n2 * (d1 : Int); omega,
         fun h => by have : n2 * (d1 : Int) ≤ n1 * (d2 : Int) := h; omega⟩

/-- **Theorem 4 (Exact Rational Bracketing of the Planar Threshold Root `α_{2D,★}`):**
    `Q5(2/3) = -32/27 < 0`, `Q5(699/1000) < 0`, and `Q5(7/10) = 23/1000 > 0`,
    bracketing the unique real root `α_{2D,★}` strictly inside `(0.699, 0.700)`. -/
theorem planarFiveBody_cubic_root_bracket_Q :
    planarFiveBodyCubic (Q.mk 2 3 (by omega)) = Q.mk (-32) 27 (by omega) ∧
    planarFiveBodyCubic (Q.mk 699 1000 (by omega)) < (0 : Q) ∧
    (0 : Q) < planarFiveBodyCubic (Q.mk 7 10 (by omega)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold planarFiveBodyCubic; rw [q41_pfb, q36_pfb, q28_pfb, q16_pfb]; apply Quotient.sound; rfl
  · have heq : planarFiveBodyCubic (Q.mk 699 1000 (by omega)) =
        Q.mk (-14819941) 1000000000 (by omega) := by
      unfold planarFiveBodyCubic; rw [q41_pfb, q36_pfb, q28_pfb, q16_pfb]; apply Quotient.sound; rfl
    rw [heq, q0_pfb]; exact q_mk_lt_pfb (by omega) (by omega) (by omega)
  · have heq : planarFiveBodyCubic (Q.mk 7 10 (by omega)) = Q.mk 23 1000 (by omega) := by
      unfold planarFiveBodyCubic; rw [q41_pfb, q36_pfb, q28_pfb, q16_pfb]; apply Quotient.sound; rfl
    rw [heq, q0_pfb]; exact q_mk_lt_pfb (by omega) (by omega) (by omega)

/-- **Theorem 5 (Exact Sub-Newtonian Planar Decay Exponents in `Q`):**
    - At `α = 1/2` (Regime I): `δ = 2/3` and `θ_{5,2}(1/2, 2/3) = 3/16`.
    - At `α = 2/3` (Regime III): `deltaPlanar3 (2/3) = 6/25` and `θ_{5,2}(2/3, 6/25) = 3/64`. -/
theorem planarFiveBody_exact_exponents_Q :
    theta5Planar (Q.mk 1 2 (by omega)) (Q.mk 2 3 (by omega)) = Q.mk 3 16 (by omega) ∧
    deltaPlanar3 (Q.mk 2 3 (by omega)) = Q.mk 6 25 (by omega) ∧
    theta5Planar (Q.mk 2 3 (by omega)) (Q.mk 6 25 (by omega)) = Q.mk 3 64 (by omega) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold theta5Planar; rw [q2_pfb, q10_pfb]; apply Quotient.sound; rfl
  · unfold deltaPlanar3; rw [q3_pfb, q2_pfb, q4_pfb, q5_pfb, q18_pfb, q7_pfb]; apply Quotient.sound; rfl
  · unfold theta5Planar; rw [q2_pfb, q10_pfb]; apply Quotient.sound; rfl

/-- **Theorem 6 (Explicit Strictly-Interior Witness at `α = 69/100 > 2/3`):**
    At `α = 69/100` (strictly past the naive `2/3` barrier!), the explicit tuple
    `(a, k, g, s) = (216/1000, 366/1000, 367/1000, 935/1000)` satisfies every strict
    planar five-body LP constraint simultaneously with `δ > 3/40` and `θ_{5,2} > 1/100`. -/
theorem planarFiveBody_interior_witness_Q :
    let al := Q.mk 69 100 (by omega)
    let a  := Q.mk 216 1000 (by omega)
    let k  := Q.mk 366 1000 (by omega)
    let g  := Q.mk 367 1000 (by omega)
    let s  := Q.mk 935 1000 (by omega)
    let d  := Q.mk 3 40 (by omega)
    ((al + 1) * a < k) ∧
    (c2 Q * a < s * (c2 Q / al - 1)) ∧
    (d < c6 Q / al - c3 Q - c6 Q * s) ∧
    (d < c6 Q / al - c7 Q - c2 Q * g) ∧
    (d < a) ∧
    (d < s * (c4 Q / al - c5 Q) + a * (1 - al) - c2 Q * k) ∧
    (d < s * (c6 Q / al - c7 Q) - c2 Q * k) ∧
    (d < a * (c2 Q - al) - (c6 Q - c4 Q / al)) ∧
    (Q.mk 1 100 (by omega) < theta5Planar al d) := by
  intro al a k g s d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : (al + 1) * a = Q.mk 4563 12500 (by omega) := by apply Quotient.sound; rfl
    rw [heq]; exact q_mk_lt_pfb (by omega) (by omega) (by omega)
  · have h1 : c2 Q * a = Q.mk 54 125 (by omega) := by rw [q2_pfb]; apply Quotient.sound; rfl
    have h2 : s * (c2 Q / al - 1) = Q.mk 24497 13800 (by omega) := by rw [q2_pfb]; apply Quotient.sound; rfl
    rw [h1, h2]; exact q_mk_lt_pfb (by omega) (by omega) (by omega)
  · have heq : c6 Q / al - c3 Q - c6 Q * s = Q.mk 197 2300 (by omega) := by
      rw [q6_pfb, q3_pfb]; apply Quotient.sound; rfl
    rw [heq]; exact q_mk_lt_pfb (by omega) (by omega) (by omega)
  · have heq : c6 Q / al - c7 Q - c2 Q * g = Q.mk 11059 11500 (by omega) := by
      rw [q6_pfb, q7_pfb, q2_pfb]; apply Quotient.sound; rfl
    rw [heq]; exact q_mk_lt_pfb (by omega) (by omega) (by omega)
  · exact q_mk_lt_pfb (by omega) (by omega) (by omega)
  · have heq : s * (c4 Q / al - c5 Q) + a * (1 - al) - c2 Q * k = Q.mk 138431 1725000 (by omega) := by
      rw [q4_pfb, q5_pfb, q2_pfb]; apply Quotient.sound; rfl
    rw [heq]; exact q_mk_lt_pfb (by omega) (by omega) (by omega)
  · have heq : s * (c6 Q / al - c7 Q) - c2 Q * k = Q.mk 19629 23000 (by omega) := by
      rw [q6_pfb, q7_pfb, q2_pfb]; apply Quotient.sound; rfl
    rw [heq]; exact q_mk_lt_pfb (by omega) (by omega) (by omega)
  · have heq : a * (c2 Q - al) - (c6 Q - c4 Q / al) = Q.mk 69053 862500 (by omega) := by
      rw [q2_pfb, q6_pfb, q4_pfb]; apply Quotient.sound; rfl
    rw [heq]; exact q_mk_lt_pfb (by omega) (by omega) (by omega)
  · have heq : theta5Planar al d = Q.mk 131 9269 (by omega) := by
      unfold theta5Planar; rw [q2_pfb, q10_pfb]; apply Quotient.sound; rfl
    rw [heq]; exact q_mk_lt_pfb (by omega) (by omega) (by omega)

/-- Mandatory non-vacuity witness: at `α = 69/100 > 2/3`, `planarFiveBodyCubic (69/100) < 0`
    and `deltaPlanar4 (69/100) > 0` via Theorem 3. -/
example : (0 : Q) < deltaPlanar4 (Q.mk 69 100 (by omega)) := by
  have hpos : (0 : Q) < Q.mk 69 100 (by omega) := by
    rw [q0_pfb]; exact q_mk_lt_pfb (by omega) (by omega) (by omega)
  have h1 := (planarFiveBody_regime4_pos_iff (a := Q.mk 69 100 (by omega)) hpos).2
  apply h1.mpr
  have heq : planarFiveBodyCubic (Q.mk 69 100 (by omega)) = Q.mk (-350731) 1000000 (by omega) := by
    unfold planarFiveBodyCubic; rw [q41_pfb, q36_pfb, q28_pfb, q16_pfb]; apply Quotient.sound; rfl
  rw [heq, q0_pfb]
  exact q_mk_lt_pfb (by omega) (by omega) (by omega)

end NBody
