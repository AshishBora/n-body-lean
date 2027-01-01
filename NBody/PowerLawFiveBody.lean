/-
  NBody/PowerLawFiveBody.lean
  Paper 13 (`NB-POWERLAW-5BODY`): Quantitative High-Speed Volume Decay and
  Almost-Everywhere Global Completeness for the Spatial Power-Law Five-Body Problem.
  Machine-verifies:
    1. Strict monotonicity of the super-Newtonian threshold cubic
       P5(a) = 24*a^3 - 9*a^2 + 4*a - 20 via the sum-of-squares identity
       8 * (72*a^2 - 18*a + 4) = (24*a - 3)^2 + 23 > 0;
    2. Binary effective-potential critical-point convexity α*c2 - α*(α-1)*c2 = α*(2-α)*c2 > 0
       for all α ∈ (0, 2);
    3. Single-pair (2 - 4/α < 0) and two-internal-mode (5 - 10/α < 0) flux decay
       for all α ∈ (0, 2), recovering -2 and -5 at α = 1;
    4. Exact Regime IV sign equivalence δ_4(α) > 0 ↔ P5(α) < 0 for α > 0;
    5. Exact rational bracketing of the unique real root α_★ ∈ (127/125, 1017/1000)
       with P5(1) = -1 < 0, P5(127/125) < 0, P5(1017/1000) > 0;
    6. Exact Newtonian recovery of OpenAI's δ(1) = 5/31 and θ_5(1) = 10/377 plus sub-Newtonian witness;
    7. Explicit strictly-interior super-Newtonian rational witness at α = 101/100 > 1
       satisfying all strict LP inequalities simultaneously with δ > 6/100 and θ_5 > 9/1000.
  Zero external dependencies, standard axioms only.
-/
import NBody.PowerLawSuperhyperbolic

namespace NBody

/-! ## Ring constants and five-body threshold polynomial -/

def c9 (α : Type) [CommRing α] : α := c6 α + c3 α
def c10 (α : Type) [CommRing α] : α := c5 α + c5 α
def c18 (α : Type) [CommRing α] : α := c9 α + c9 α
def c20 (α : Type) [CommRing α] : α := c10 α + c10 α
def c23 (α : Type) [CommRing α] : α := c20 α + c3 α
def c24 (α : Type) [CommRing α] : α := c12 α + c12 α
def c72 (α : Type) [CommRing α] : α := c24 α + c24 α + c24 α

/-- The spatial five-body super-Newtonian threshold cubic
    `P5(a) = 24 a^3 - 9 a^2 + 4 a - 20`. -/
def fiveBodyCubic {α : Type} [CommRing α] (a : α) : α :=
  c24 α * (a * (a * a)) - c9 α * (a * a) + c4 α * a - c20 α

/-- Derivative of `fiveBodyCubic`: `P5'(a) = 72 a^2 - 18 a + 4`. -/
def fiveBodyCubicDeriv {α : Type} [CommRing α] (a : α) : α :=
  c72 α * (a * a) - c18 α * a + c4 α

/-- Regime III (`α ∈ [α_2, 1]`) optimal exponent `δ_3(a) = 5(2 - a)(6 - 5a) / (a(24a^2 + a + 6))`. -/
def deltaRegime3 {α : Type} [OrderedField α] (a : α) : α :=
  (c5 α * (c2 α - a) * (c6 α - c5 α * a)) / (a * (c24 α * (a * a) + a + c6 α))

/-- Regime IV (`α ∈ [1, α_★)`) optimal exponent `δ_4(a) = -5 P5(a) / (a(12a^2 + 9a + 10))`. -/
def deltaRegime4 {α : Type} [OrderedField α] (a : α) : α :=
  (-(c5 α * fiveBodyCubic a)) / (a * (c12 α * (a * a) + c9 α * a + c10 α))

/-- Overall spatial five-body high-speed volume decay exponent
    `θ_5(a, d) = (4/a - 2) * d / (12 + d)`. -/
def theta5 {α : Type} [OrderedField α] (a d : α) : α :=
  ((c4 α / a - c2 α) * d) / (c12 α + d)

section FiveBodyOrderedField

variable {α : Type} [OrderedField α]

private theorem add_pos_fb {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 : 0 + b < a + b := OrderedCommRing.add_lt_add_right ha b
  rw [CommRing.zero_add] at h1
  exact OrderedCommRing.lt_of_lt_of_le hb (OrderedCommRing.le_of_lt h1)

private theorem mul_pos_fb {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hnn : 0 ≤ a * b :=
    OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt ha) (OrderedCommRing.le_of_lt hb)
  rw [OrderedCommRing.lt_iff_le_not_le]
  refine ⟨hnn, fun hle => ?_⟩
  have h0 : a * b = 0 := OrderedCommRing.le_antisymm hle hnn
  cases OrderedField.mul_eq_zero_iff.mp h0 with
  | inl ha0 => exact (OrderedCommRing.ne_of_lt ha) ha0.symm
  | inr hb0 => exact (OrderedCommRing.ne_of_lt hb) hb0.symm

private theorem inv_pos_fb {a : α} (ha : 0 < a) : 0 < a⁻¹ := by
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

private theorem div_pos_fb {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [OrderedField.div_eq_mul_inv]
  exact mul_pos_fb ha (inv_pos_fb hb)

private theorem sub_pos_fb {a b : α} (h : b < a) : 0 < a - b := by
  have h1 : b + (-b) < a + (-b) := OrderedCommRing.add_lt_add_right h (-b)
  rw [CommRing.add_neg] at h1
  rw [CommRing.sub_eq_add_neg]
  exact h1

private theorem lt_of_sub_pos_fb {a b : α} (h : 0 < a - b) : b < a := by
  have h1 : 0 + b < (a - b) + b := OrderedCommRing.add_lt_add_right h b
  rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc,
      CommRing.neg_add, CommRing.add_zero] at h1
  exact h1

private theorem sq_nonneg_fb (x : α) : 0 ≤ x * x := by
  cases OrderedCommRing.le_total (0 : α) x with
  | inl h => exact OrderedCommRing.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -x := OrderedCommRing.neg_nonneg_of_nonpos h
    have hmul : 0 ≤ (-x) * (-x) := OrderedCommRing.mul_nonneg hn hn
    rw [CommRing.neg_mul, CommRing.mul_neg, CommRing.neg_neg] at hmul
    exact hmul

private theorem zero_lt_one_fb : (0 : α) < 1 := by
  rw [OrderedCommRing.lt_iff_le_not_le]
  exact ⟨zero_le_one_ring, fun h => OrderedField.zero_ne_one (OrderedCommRing.le_antisymm zero_le_one_ring h)⟩

private theorem zero_lt_c2_fb : (0 : α) < c2 α := add_pos_fb zero_lt_one_fb zero_lt_one_fb
private theorem zero_lt_c3_fb : (0 : α) < c3 α := add_pos_fb zero_lt_c2_fb zero_lt_one_fb
private theorem zero_lt_c4_fb : (0 : α) < c4 α := add_pos_fb zero_lt_c3_fb zero_lt_one_fb
private theorem zero_lt_c5_fb : (0 : α) < c5 α := add_pos_fb zero_lt_c4_fb zero_lt_one_fb
private theorem zero_lt_c6_fb : (0 : α) < c6 α := add_pos_fb zero_lt_c5_fb zero_lt_one_fb
private theorem zero_lt_c8_fb : (0 : α) < c8 α := add_pos_fb zero_lt_c6_fb zero_lt_c2_fb
private theorem zero_lt_c9_fb : (0 : α) < c9 α := add_pos_fb zero_lt_c6_fb zero_lt_c3_fb
private theorem zero_lt_c10_fb : (0 : α) < c10 α := add_pos_fb zero_lt_c5_fb zero_lt_c5_fb
private theorem zero_lt_c12_fb : (0 : α) < c12 α := add_pos_fb zero_lt_c6_fb zero_lt_c6_fb
private theorem zero_lt_c20_fb : (0 : α) < c20 α := add_pos_fb zero_lt_c10_fb zero_lt_c10_fb
private theorem zero_lt_c23_fb : (0 : α) < c23 α := add_pos_fb zero_lt_c20_fb zero_lt_c3_fb

/-- **Theorem 1 (Strict Monotonicity of the Super-Newtonian Threshold Cubic):**
    Over any ordered field, `8 * P5'(a) = (24a - 3)^2 + 23`, and therefore
    `P5'(a) = 72a^2 - 18a + 4 > 0` for all `a`. Hence `P5` is strictly increasing on ℝ
    and has a unique real root `α_★`. -/
theorem fiveBody_cubic_deriv_pos (a : α) :
    c8 α * fiveBodyCubicDeriv a = (c24 α * a - c3 α) * (c24 α * a - c3 α) + c23 α ∧
    0 < fiveBodyCubicDeriv a := by
  have hid : c8 α * fiveBodyCubicDeriv a = (c24 α * a - c3 α) * (c24 α * a - c3 α) + c23 α := by
    have h24 : c24 α = c8 α * c3 α := by
      unfold c24 c12 c8 c6 c5 c4 c3 c2
      simp only [CommRing.left_distrib, CommRing.mul_one]
      ac_rfl
    have h8_72 : c8 α * c72 α = c24 α * c24 α := by
      have h72 : c72 α = c24 α * c3 α := by
        unfold c72 c3 c2
        simp only [CommRing.left_distrib, CommRing.mul_one]
      rw [h72, ← CommRing.mul_assoc, CommRing.mul_comm (c8 α) (c24 α), CommRing.mul_assoc, ← h24]
    have h8_18 : c8 α * c18 α = c24 α * c3 α + c3 α * c24 α := by
      have h18 : c18 α = c9 α + c9 α := rfl
      have h9 : c9 α = c3 α * c3 α := by
        unfold c9 c6 c5 c4 c3 c2
        simp only [CommRing.left_distrib, CommRing.mul_one]
        ac_rfl
      rw [h18, CommRing.left_distrib, h9, ← CommRing.mul_assoc, ← h24, CommRing.mul_comm (c3 α) (c24 α)]
    have h8_4 : c8 α * c4 α = c3 α * c3 α + c23 α := by
      unfold c23 c20 c10 c8 c6 c5 c4 c3 c2
      simp only [CommRing.left_distrib, CommRing.mul_one]
      ac_rfl
    -- Expand LHS
    have hlhs : c8 α * fiveBodyCubicDeriv a =
        (c24 α * c24 α) * (a * a) + (-(c24 α * c3 α * a) + -(c3 α * c24 α * a)) + (c3 α * c3 α + c23 α) := by
      unfold fiveBodyCubicDeriv
      rw [CommRing.left_distrib, CommRing.mul_sub,
          ← CommRing.mul_assoc (c8 α) (c72 α) (a * a), h8_72,
          ← CommRing.mul_assoc (c8 α) (c18 α) a, h8_18, h8_4,
          CommRing.right_distrib, CommRing.sub_eq_add_neg,
          CommRing.neg_add_rev]
    -- Expand RHS
    have hrhs : (c24 α * a - c3 α) * (c24 α * a - c3 α) + c23 α =
        (c24 α * c24 α) * (a * a) + (-(c24 α * c3 α * a) + -(c3 α * c24 α * a)) + (c3 α * c3 α + c23 α) := by
      rw [CommRing.sub_eq_add_neg, CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib,
          CommRing.mul_neg, CommRing.neg_mul, CommRing.neg_mul, CommRing.mul_neg, CommRing.neg_neg]
      have hsq : (c24 α * a) * (c24 α * a) = (c24 α * c24 α) * (a * a) := by ac_rfl
      have hm1 : (c24 α * a) * c3 α = c24 α * c3 α * a := by ac_rfl
      have hm2 : c3 α * (c24 α * a) = c3 α * c24 α * a := by ac_rfl
      rw [hsq, hm1, hm2]
      ac_rfl
    rw [hlhs, hrhs]
  refine ⟨hid, ?_⟩
  have hrhs_pos : 0 < (c24 α * a - c3 α) * (c24 α * a - c3 α) + c23 α := by
    have hsq := sq_nonneg_fb (c24 α * a - c3 α)
    have h1 := OrderedCommRing.add_le_add_right hsq (c23 α)
    rw [CommRing.zero_add] at h1
    exact OrderedCommRing.lt_of_lt_of_le zero_lt_c23_fb h1
  rw [← hid] at hrhs_pos
  have hinv := inv_pos_fb (zero_lt_c8_fb (α := α))
  have hmul := mul_pos_fb hinv hrhs_pos
  have h8ne : c8 α ≠ 0 := fun h => (OrderedCommRing.ne_of_lt (zero_lt_c8_fb (α := α))) h.symm
  rw [← CommRing.mul_assoc, CommRing.mul_comm (c8 α)⁻¹ (c8 α),
      OrderedField.mul_inv_cancel h8ne, CommRing.one_mul] at hmul
  exact hmul

/-- **Theorem 2 (Binary Effective-Potential Critical-Point Convexity):**
    At any critical point `Φ'(u_*) = 0` of the scaled `1/r^α` binary effective potential
    `Φ(u) = c1 * l̃^2 * u^2 - c2 * u^α`, the second derivative reduces to
    `α * k2 - α * (α - 1) * k2 = α * (2 - α) * k2 > 0` for every `α ∈ (0, 2)` and `k2 > 0`. -/
theorem fiveBody_effective_potential_convexity {a k2 : α}
    (ha0 : 0 < a) (ha2 : a < c2 α) (hk2 : 0 < k2) :
    a * k2 - a * (a - 1) * k2 = a * (c2 α - a) * k2 ∧ 0 < a * (c2 α - a) * k2 := by
  have hid : a * k2 - a * (a - 1) * k2 = a * (c2 α - a) * k2 := by
    rw [CommRing.mul_sub a a 1, CommRing.mul_one, CommRing.sub_mul,
        CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.neg_add_rev, CommRing.neg_neg]
    have h2 : c2 α = 1 + 1 := rfl
    rw [h2, CommRing.sub_eq_add_neg, CommRing.left_distrib, CommRing.left_distrib,
        CommRing.mul_one, CommRing.right_distrib, CommRing.right_distrib,
        CommRing.mul_neg, CommRing.neg_mul]
    ac_rfl
  refine ⟨hid, ?_⟩
  exact mul_pos_fb (mul_pos_fb ha0 (sub_pos_fb ha2)) hk2

/-- **Theorem 3 (Power-Law Single-Pair and Two-Internal-Mode Flux Decay on `(0, 2)`):**
    For every `a ∈ (0, 2)`, both the spatial single-pair exponent `2 - 4/a` and the
    two-internal-mode encounter exponent `5 - 10/a` are strictly negative, with exact
    Newtonian values `-2` and `-5` at `a = 1`. -/
theorem fiveBody_single_pair_and_internal_decay {a : α}
    (ha0 : 0 < a) (ha2 : a < c2 α) :
    c2 α - c4 α / a < 0 ∧ c5 α - c10 α / a < 0 := by
  have hane : a ≠ 0 := fun h => (OrderedCommRing.ne_of_lt ha0) h.symm
  have h2ma : 0 < c2 α - a := sub_pos_fb ha2
  have h4eq : c4 α = c2 α * c2 α := by
    unfold c4 c3 c2; rw [CommRing.left_distrib, CommRing.mul_one]; ac_rfl
  have h10eq : c10 α = c5 α * c2 α := by
    unfold c10 c2; rw [CommRing.left_distrib, CommRing.mul_one]
  constructor
  · have hpos : 0 < c4 α / a - c2 α := by
      have h1 : 0 < (c2 α * (c2 α - a)) / a := div_pos_fb (mul_pos_fb zero_lt_c2_fb h2ma) ha0
      have heq : (c2 α * (c2 α - a)) / a = c4 α / a - c2 α := by
        rw [CommRing.mul_sub, ← h4eq, OrderedField.div_eq_mul_inv, CommRing.sub_mul,
            ← OrderedField.div_eq_mul_inv, CommRing.mul_assoc,
            OrderedField.mul_inv_cancel hane, CommRing.mul_one]
      rw [heq] at h1; exact h1
    have hlt := lt_of_sub_pos_fb hpos
    have h2 := OrderedCommRing.add_lt_add_right hlt (-(c4 α / a))
    rw [CommRing.add_neg] at h2
    rw [CommRing.sub_eq_add_neg]
    exact h2
  · have hpos : 0 < c10 α / a - c5 α := by
      have h1 : 0 < (c5 α * (c2 α - a)) / a := div_pos_fb (mul_pos_fb zero_lt_c5_fb h2ma) ha0
      have heq : (c5 α * (c2 α - a)) / a = c10 α / a - c5 α := by
        rw [CommRing.mul_sub, ← h10eq, OrderedField.div_eq_mul_inv, CommRing.sub_mul,
            ← OrderedField.div_eq_mul_inv, CommRing.mul_assoc,
            OrderedField.mul_inv_cancel hane, CommRing.mul_one]
      rw [heq] at h1; exact h1
    have hlt := lt_of_sub_pos_fb hpos
    have h2 := OrderedCommRing.add_lt_add_right hlt (-(c10 α / a))
    rw [CommRing.add_neg] at h2
    rw [CommRing.sub_eq_add_neg]
    exact h2

/-- **Theorem 4 (Exact Regime IV Cubic-Sign Equivalence for `α > 0`):**
    For every `a > 0` in an ordered field, the Regime IV denominator
    `D4(a) = a * (12 a^2 + 9 a + 10)` is strictly positive, and therefore
    `deltaRegime4 a > 0 ↔ fiveBodyCubic a < 0`.
    Thus the spatial five-body speed-estimate LP remains strictly feasible past
    Newtonian gravity `α = 1` up to the exact cubic threshold `α_★ ≈ 1.016928`. -/
theorem fiveBody_regime4_pos_iff {a : α} (ha : 0 < a) :
    0 < a * (c12 α * (a * a) + c9 α * a + c10 α) ∧
    (0 < deltaRegime4 a ↔ fiveBodyCubic a < 0) := by
  have hden : 0 < a * (c12 α * (a * a) + c9 α * a + c10 α) := by
    have h1 : 0 < c12 α * (a * a) := mul_pos_fb zero_lt_c12_fb (mul_pos_fb ha ha)
    have h2 : 0 < c9 α * a := mul_pos_fb zero_lt_c9_fb ha
    exact mul_pos_fb ha (add_pos_fb (add_pos_fb h1 h2) zero_lt_c10_fb)
  refine ⟨hden, ?_⟩
  have hden_ne : a * (c12 α * (a * a) + c9 α * a + c10 α) ≠ 0 :=
    fun h => (OrderedCommRing.ne_of_lt hden) h.symm
  constructor
  · intro hpos
    unfold deltaRegime4 at hpos
    have hnum : 0 < -(c5 α * fiveBodyCubic a) := by
      have hm := mul_pos_fb hpos hden
      rw [OrderedField.div_eq_mul_inv, CommRing.mul_assoc,
          CommRing.mul_comm _ (a * (c12 α * (a * a) + c9 α * a + c10 α)),
          OrderedField.mul_inv_cancel hden_ne, CommRing.mul_one] at hm
      exact hm
    have hinv5 := inv_pos_fb (zero_lt_c5_fb (α := α))
    have h5ne : c5 α ≠ 0 := fun h => (OrderedCommRing.ne_of_lt (zero_lt_c5_fb (α := α))) h.symm
    have hmul := mul_pos_fb hinv5 hnum
    rw [CommRing.mul_neg, ← CommRing.mul_assoc, CommRing.mul_comm (c5 α)⁻¹ (c5 α),
        OrderedField.mul_inv_cancel h5ne, CommRing.one_mul] at hmul
    have hfin := OrderedCommRing.add_lt_add_right hmul (fiveBodyCubic a)
    rw [CommRing.zero_add, CommRing.neg_add] at hfin
    exact hfin
  · intro hlt
    have hneg : 0 < -fiveBodyCubic a := by
      have h1 := OrderedCommRing.add_lt_add_right hlt (-fiveBodyCubic a)
      rw [CommRing.zero_add, CommRing.add_neg] at h1
      exact h1
    have hnum : 0 < -(c5 α * fiveBodyCubic a) := by
      rw [← CommRing.mul_neg]
      exact mul_pos_fb zero_lt_c5_fb hneg
    unfold deltaRegime4
    exact div_pos_fb hnum hden

end FiveBodyOrderedField

/-! ## Exact Rational Verification over `Q` -/

private theorem q2_fb : c2 Q = Q.ofInt 2 := by unfold c2; apply Quotient.sound; rfl
private theorem q3_fb : c3 Q = Q.ofInt 3 := by unfold c3; rw [q2_fb]; apply Quotient.sound; rfl
private theorem q4_fb : c4 Q = Q.ofInt 4 := by unfold c4; rw [q3_fb]; apply Quotient.sound; rfl
private theorem q5_fb : c5 Q = Q.ofInt 5 := by unfold c5; rw [q4_fb]; apply Quotient.sound; rfl
private theorem q6_fb : c6 Q = Q.ofInt 6 := by unfold c6; rw [q5_fb]; apply Quotient.sound; rfl
private theorem q9_fb : c9 Q = Q.ofInt 9 := by unfold c9; rw [q6_fb, q3_fb]; apply Quotient.sound; rfl
private theorem q10_fb : c10 Q = Q.ofInt 10 := by unfold c10; rw [q5_fb]; apply Quotient.sound; rfl
private theorem q12_fb : c12 Q = Q.ofInt 12 := by unfold c12; rw [q6_fb]; apply Quotient.sound; rfl
private theorem q20_fb : c20 Q = Q.ofInt 20 := by unfold c20; rw [q10_fb]; apply Quotient.sound; rfl
private theorem q24_fb : c24 Q = Q.ofInt 24 := by unfold c24; rw [q12_fb]; apply Quotient.sound; rfl

private theorem q0_mk : (0 : Q) = Q.mk 0 1 (by omega) := by apply Quotient.sound; rfl

/-- Helper to prove `Q.mk n1 d1 _ < Q.mk n2 d2 _` via `omega`. -/
private theorem q_mk_lt {n1 n2 : Int} {d1 d2 : Nat} (h1 : d1 > 0) (h2 : d2 > 0)
    (hlt : n1 * (d2 : Int) < n2 * (d1 : Int)) : Q.mk n1 d1 h1 < Q.mk n2 d2 h2 := by
  rw [OrderedCommRing.lt_iff_le_not_le]
  exact ⟨by show n1 * (d2 : Int) ≤ n2 * (d1 : Int); omega,
         fun h => by have : n2 * (d1 : Int) ≤ n1 * (d2 : Int) := h; omega⟩

/-- **Theorem 5 (Exact Rational Bracketing of the Super-Newtonian Root `α_★`):**
    `P5(1) = -1 < 0`, `P5(127/125) = -108933/1953125 < 0`, and
    `P5(1017/1000) = 270307/62500000 > 0`, bracketing the unique real root `α_★`
    of `24α^3 - 9α^2 + 4α - 20 = 0` strictly inside `(1.016, 1.017)`. -/
theorem fiveBody_cubic_root_bracket_Q :
    fiveBodyCubic (Q.ofInt 1) = Q.ofInt (-1) ∧
    fiveBodyCubic (Q.mk 127 125 (by omega)) < (0 : Q) ∧
    (0 : Q) < fiveBodyCubic (Q.mk 1017 1000 (by omega)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold fiveBodyCubic; rw [q24_fb, q9_fb, q4_fb, q20_fb]; apply Quotient.sound; rfl
  · have heq : fiveBodyCubic (Q.mk 127 125 (by omega)) = Q.mk (-108933) 1953125 (by omega) := by
      unfold fiveBodyCubic; rw [q24_fb, q9_fb, q4_fb, q20_fb]; apply Quotient.sound; rfl
    rw [heq, q0_mk]
    exact q_mk_lt (by omega) (by omega) (by omega)
  · have heq : fiveBodyCubic (Q.mk 1017 1000 (by omega)) = Q.mk 270307 62500000 (by omega) := by
      unfold fiveBodyCubic; rw [q24_fb, q9_fb, q4_fb, q20_fb]; apply Quotient.sound; rfl
    rw [heq, q0_mk]
    exact q_mk_lt (by omega) (by omega) (by omega)

/-- **Theorem 6 (Exact Newtonian Recovery of OpenAI's `5/31` and `10/377` plus Sub-Newtonian Witness):**
    - At `α = 1`: `deltaRegime3 1 = 5/31`, `deltaRegime4 1 = 5/31`, and `theta5 1 (5/31) = 10/377`.
    - At `α = 1/2` (Regime I): `δ = 2/3`, `theta5 (1/2) (2/3) = 6/19`. -/
theorem fiveBody_newtonian_recovery_Q :
    deltaRegime3 (Q.ofInt 1) = Q.mk 5 31 (by omega) ∧
    deltaRegime4 (Q.ofInt 1) = Q.mk 5 31 (by omega) ∧
    theta5 (Q.ofInt 1) (Q.mk 5 31 (by omega)) = Q.mk 10 377 (by omega) ∧
    theta5 (Q.mk 1 2 (by omega)) (Q.mk 2 3 (by omega)) = Q.mk 6 19 (by omega) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold deltaRegime3; rw [q5_fb, q2_fb, q6_fb, q24_fb]; apply Quotient.sound; rfl
  · unfold deltaRegime4 fiveBodyCubic
    rw [q5_fb, q24_fb, q9_fb, q4_fb, q20_fb, q12_fb, q10_fb]; apply Quotient.sound; rfl
  · unfold theta5; rw [q4_fb, q2_fb, q12_fb]; apply Quotient.sound; rfl
  · unfold theta5; rw [q4_fb, q2_fb, q12_fb]; apply Quotient.sound; rfl

/-- **Theorem 7 (Explicit Strictly-Interior Super-Newtonian Witness at `α = 101/100 > 1`):**
    At `α = 101/100` (strictly above Newtonian gravity!), the explicit tuple
    `(a, k, g, s) = (164/1000, 330/1000, 331/1000, 805/1000)` satisfies every strict
    constraint of the spatial five-body speed-estimate LP simultaneously with
    margin `δ > 6/100` and overall volume-decay exponent `θ_5 > 9/1000`. -/
theorem fiveBody_supernewtonian_witness_Q :
    let al := Q.mk 101 100 (by omega)
    let a  := Q.mk 164 1000 (by omega)
    let k  := Q.mk 330 1000 (by omega)
    let g  := Q.mk 331 1000 (by omega)
    let s  := Q.mk 805 1000 (by omega)
    let d  := Q.mk 6 100 (by omega)
    ((al + 1) * a < k) ∧
    (c2 Q * a < s * (c2 Q / al - 1)) ∧
    (d < c10 Q / al - c5 Q - c6 Q * s) ∧
    (d < c10 Q / al - c9 Q - c2 Q * g) ∧
    (d < a - (c10 Q - c10 Q / al)) ∧
    (d < s * (c10 Q / al - c9 Q) - c2 Q * k) ∧
    (d < a * (c3 Q - c2 Q * al) - (c6 Q - c6 Q / al)) ∧
    (Q.mk 9 1000 (by omega) < theta5 al d) := by
  intro al a k g s d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : (al + 1) * a = Q.mk 8241 25000 (by omega) := by apply Quotient.sound; rfl
    rw [heq]; exact q_mk_lt (by omega) (by omega) (by omega)
  · have h1 : c2 Q * a = Q.mk 41 125 (by omega) := by rw [q2_fb]; apply Quotient.sound; rfl
    have h2 : s * (c2 Q / al - 1) = Q.mk 15939 20200 (by omega) := by rw [q2_fb]; apply Quotient.sound; rfl
    rw [h1, h2]; exact q_mk_lt (by omega) (by omega) (by omega)
  · have heq : c10 Q / al - c5 Q - c6 Q * s = Q.mk 717 10100 (by omega) := by
      rw [q10_fb, q5_fb, q6_fb]; apply Quotient.sound; rfl
    rw [heq]; exact q_mk_lt (by omega) (by omega) (by omega)
  · have heq : c10 Q / al - c9 Q - c2 Q * g = Q.mk 12069 50500 (by omega) := by
      rw [q10_fb, q9_fb, q2_fb]; apply Quotient.sound; rfl
    rw [heq]; exact q_mk_lt (by omega) (by omega) (by omega)
  · have heq : a - (c10 Q - c10 Q / al) = Q.mk 1641 25250 (by omega) := by
      rw [q10_fb]; apply Quotient.sound; rfl
    rw [heq]; exact q_mk_lt (by omega) (by omega) (by omega)
  · have heq : s * (c10 Q / al - c9 Q) - c2 Q * k = Q.mk 1319 20200 (by omega) := by
      rw [q10_fb, q9_fb, q2_fb]; apply Quotient.sound; rfl
    rw [heq]; exact q_mk_lt (by omega) (by omega) (by omega)
  · have heq : a * (c3 Q - c2 Q * al) - (c6 Q - c6 Q / al) = Q.mk 127909 1262500 (by omega) := by
      rw [q3_fb, q2_fb, q6_fb]; apply Quotient.sound; rfl
    rw [heq]; exact q_mk_lt (by omega) (by omega) (by omega)
  · have heq : theta5 al d = Q.mk 66 6767 (by omega) := by
      unfold theta5; rw [q4_fb, q2_fb, q12_fb]; apply Quotient.sound; rfl
    rw [heq]; exact q_mk_lt (by omega) (by omega) (by omega)

/-- Mandatory non-vacuity witness: at `α = 101/100 > 1`, `fiveBodyCubic (101/100) < 0`
    and `deltaRegime4 (101/100) > 0` via Theorem 4. -/
example : (0 : Q) < deltaRegime4 (Q.mk 101 100 (by omega)) := by
  have hpos : (0 : Q) < Q.mk 101 100 (by omega) := by
    rw [q0_mk]; exact q_mk_lt (by omega) (by omega) (by omega)
  have h1 := (fiveBody_regime4_pos_iff (a := Q.mk 101 100 (by omega)) hpos).2
  apply h1.mpr
  have heq : fiveBodyCubic (Q.mk 101 100 (by omega)) = Q.mk (-103419) 250000 (by omega) := by
    unfold fiveBodyCubic; rw [q24_fb, q9_fb, q4_fb, q20_fb]; apply Quotient.sound; rfl
  rw [heq, q0_mk]
  exact q_mk_lt (by omega) (by omega) (by omega)

end NBody
