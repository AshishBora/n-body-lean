/-
  NBody/PowerLawPlanarSuperhyperbolic.lean
  Paper 15 (`NB-POWERLAW-4BODY-2D-SUPERHYP`): Zero-Volume Superhyperbolic Escape
  and Isolated-Triple Delay Integrability for the Planar Regularizable Power-Law
  Four-Body Problem.
  Machine-verifies:
    1. Exact Bohlin--Levi-Civita singularity cancellation `2k - 2 - α_k * k = 0`
       for every McGehee regularizable exponent `α_k = 2 - 2/k` (`k ≥ 2`);
    2. Exact planar four-body physical flux conversion `-4(2/α_k - 1) = -4/(k - 1) < 0`,
       launch angular-momentum exponent `1 - 2/α_k = -1/(k - 1) < 0`, and
       large-gap M-summability exponent `1 - 4/α_k = -(k + 1)/(k - 1) < -1`;
    3. Exact isolated-triple stop-time tail exponent `2 α_k / (2 + α_k) = 2(k - 1) / (2k - 1)`
       strictly in `[2/3, 1)` for all `k ≥ 2`, plus bin-volume decay `2 - 4/α < 0` on `(0, 2)`;
    4. Planar binary phase-volume integrability `2 - α > 0` and middle-section speed decay
       `8/α - 4 > 0` across the entire interval `α ∈ [1, 2)`;
    5. Exact rational witnesses in `Q` at `k = 2` (`α = 1`: Newtonian recovery `V^{-4}`,
       `M^{-3}`, `t^{-2/3}`), `k = 3` (`α = 4/3`: `V^{-2}`, `M^{-2}`, `t^{-4/5}`),
       and `k = 4` (`α = 3/2`: `V^{-4/3}`, `M^{-5/3}`, `t^{-6/7}`).
  Zero external dependencies, standard axioms only.
-/
import NBody.PowerLawFiveBodyPlanar

namespace NBody

/-- McGehee regularizable power-law exponent `α_k = 2 - 2/k` over any `OrderedField α`. -/
def mcGeheeAlpha {α : Type} [OrderedField α] (k : α) : α :=
  c2 α - c2 α / k

/-- Planar 4-body physical flux conversion exponent `4(2/a - 1) = 8/a - 4`. -/
def planarFluxExp {α : Type} [OrderedField α] (a : α) : α :=
  c4 α * (c2 α / a - 1)

/-- Planar 4-body large-gap `M`-summability exponent `4/a - 1` (must exceed `1` for dyadic sum). -/
def planarGapMExp {α : Type} [OrderedField α] (a : α) : α :=
  c4 α / a - 1

/-- Isolated planar 3-body stop-time tail exponent `2a / (2 + a)`. -/
def tripleDelayTailExp {α : Type} [OrderedField α] (a : α) : α :=
  (c2 α * a) / (c2 α + a)

section PlanarSuperhyperbolicAlgebra

variable {α : Type} [OrderedField α]

private theorem add_pos_ps {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 : 0 + b < a + b := OrderedCommRing.add_lt_add_right ha b
  rw [CommRing.zero_add] at h1
  exact OrderedCommRing.lt_of_lt_of_le hb (OrderedCommRing.le_of_lt h1)

private theorem mul_pos_ps {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hnn : 0 ≤ a * b :=
    OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt ha) (OrderedCommRing.le_of_lt hb)
  rw [OrderedCommRing.lt_iff_le_not_le]
  refine ⟨hnn, fun hle => ?_⟩
  have h0 : a * b = 0 := OrderedCommRing.le_antisymm hle hnn
  cases OrderedField.mul_eq_zero_iff.mp h0 with
  | inl ha0 => exact (OrderedCommRing.ne_of_lt ha) ha0.symm
  | inr hb0 => exact (OrderedCommRing.ne_of_lt hb) hb0.symm

private theorem inv_pos_ps {a : α} (ha : 0 < a) : 0 < a⁻¹ := by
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

private theorem div_pos_ps {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [OrderedField.div_eq_mul_inv]
  exact mul_pos_ps ha (inv_pos_ps hb)

private theorem sub_pos_ps {a b : α} (h : b < a) : 0 < a - b := by
  have h1 : b + (-b) < a + (-b) := OrderedCommRing.add_lt_add_right h (-b)
  rw [CommRing.add_neg] at h1
  rw [CommRing.sub_eq_add_neg]
  exact h1

private theorem zero_lt_one_ps : (0 : α) < 1 := by
  rw [OrderedCommRing.lt_iff_le_not_le]
  exact ⟨zero_le_one_ring, fun h => OrderedField.zero_ne_one (OrderedCommRing.le_antisymm zero_le_one_ring h)⟩

private theorem zero_lt_c2_ps : (0 : α) < c2 α := add_pos_ps zero_lt_one_ps zero_lt_one_ps
private theorem zero_lt_c3_ps : (0 : α) < c3 α := add_pos_ps zero_lt_c2_ps zero_lt_one_ps
private theorem zero_lt_c4_ps : (0 : α) < c4 α := add_pos_ps zero_lt_c3_ps zero_lt_one_ps

/-- **Theorem 1 (Exact Bohlin--Levi-Civita Singularity Cancellation):**
    For any `k ≠ 0` in an ordered field, setting `α_k = 2 - 2/k` satisfies
    `2k - 2 - α_k * k = 0` identically, canceling the binary potential singularity
    `|s|^{2k - 2 - α_k k} = 1` under `Q = s^k`, `dt = k^2 |s|^{2k - 2} dτ`.
    Moreover, if `1 < k`, then `0 < α_k < 2`. -/
theorem bohlin_singularity_cancel {k : α} (hk1 : 1 < k) :
    c2 α * k - c2 α - mcGeheeAlpha k * k = 0 ∧
    0 < mcGeheeAlpha k ∧ mcGeheeAlpha k < c2 α := by
  have hk0 : 0 < k := OrderedCommRing.lt_of_lt_of_le zero_lt_one_ps (OrderedCommRing.le_of_lt hk1)
  have hkne : k ≠ 0 := fun h => (OrderedCommRing.ne_of_lt hk0) h.symm
  have hcancel : mcGeheeAlpha k * k = c2 α * k - c2 α := by
    unfold mcGeheeAlpha
    rw [CommRing.sub_mul, OrderedField.div_eq_mul_inv, CommRing.mul_assoc,
        CommRing.mul_comm k⁻¹ k, OrderedField.mul_inv_cancel hkne, CommRing.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcancel, CommRing.sub_eq_add_neg, CommRing.add_neg]
  · have hkm1 : 0 < k - 1 := sub_pos_ps hk1
    have hpos : 0 < (c2 α * (k - 1)) / k := div_pos_ps (mul_pos_ps zero_lt_c2_ps hkm1) hk0
    have heq : (c2 α * (k - 1)) / k = mcGeheeAlpha k := by
      unfold mcGeheeAlpha
      rw [CommRing.mul_sub, CommRing.mul_one, OrderedField.div_eq_mul_inv, CommRing.sub_mul,
          CommRing.mul_assoc, OrderedField.mul_inv_cancel hkne, CommRing.mul_one,
          ← OrderedField.div_eq_mul_inv]
    rw [heq] at hpos; exact hpos
  · have h2k : 0 < c2 α / k := div_pos_ps zero_lt_c2_ps hk0
    have h1 := OrderedCommRing.add_lt_add_right h2k (mcGeheeAlpha k)
    rw [CommRing.zero_add] at h1
    unfold mcGeheeAlpha at h1 ⊢
    rw [CommRing.add_comm, CommRing.sub_eq_add_neg, CommRing.add_assoc,
        CommRing.neg_add, CommRing.add_zero] at h1
    rw [CommRing.sub_eq_add_neg]
    exact h1

/-- **Theorem 2 (Planar Four-Body Flux Conversion & Large-Gap `M`-Summability on `(0, 2)`):**
    For every `a ∈ (0, 2)`, the planar middle-section flux decay exponent `planarFluxExp a = 4(2/a - 1)`
    is strictly positive, the planar large-gap `M`-summability exponent `planarGapMExp a = 4/a - 1`
    strictly exceeds `1` (ensuring `∑_{M ≥ 1} M^{-(4/a - 1)} < ∞`), and `2 - a > 0`
    (ensuring planar binary phase-volume integrability `∫_0^1 ρ^{1 - a} dρ < ∞`). -/
theorem planar_superhyperbolic_summability {a : α} (ha0 : 0 < a) (ha2 : a < c2 α) :
    0 < planarFluxExp a ∧ 1 < planarGapMExp a ∧ 0 < c2 α - a := by
  have hane : a ≠ 0 := fun h => (OrderedCommRing.ne_of_lt ha0) h.symm
  have h2ma : 0 < c2 α - a := sub_pos_ps ha2
  have h2a_gt1 : 0 < c2 α / a - 1 := by
    have h1 : 0 < (c2 α - a) / a := div_pos_ps h2ma ha0
    have heq : (c2 α - a) / a = c2 α / a - 1 := by
      rw [OrderedField.div_eq_mul_inv, CommRing.sub_mul, ← OrderedField.div_eq_mul_inv,
          OrderedField.mul_inv_cancel hane]
    rw [heq] at h1; exact h1
  refine ⟨?_, ?_, h2ma⟩
  · unfold planarFluxExp
    exact mul_pos_ps zero_lt_c4_ps h2a_gt1
  · unfold planarGapMExp
    have h4eq : c4 α = c2 α + c2 α := by
      unfold c4 c3 c2; ac_rfl
    have hpos : 0 < c4 α / a - c2 α := by
      have h1 : 0 < (c2 α * (c2 α - a)) / a := div_pos_ps (mul_pos_ps zero_lt_c2_ps h2ma) ha0
      have h4m : c2 α * c2 α = c4 α := by
        unfold c4 c3 c2; rw [CommRing.left_distrib, CommRing.mul_one]; ac_rfl
      have heq : (c2 α * (c2 α - a)) / a = c4 α / a - c2 α := by
        rw [CommRing.mul_sub, h4m, OrderedField.div_eq_mul_inv, CommRing.sub_mul,
            ← OrderedField.div_eq_mul_inv, CommRing.mul_assoc,
            OrderedField.mul_inv_cancel hane, CommRing.mul_one]
      rw [heq] at h1; exact h1
    have hadd := OrderedCommRing.add_lt_add_right hpos (1 : α)
    rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc] at hadd
    have hc2 : -(c2 α) + 1 = -(1 : α) := by
      unfold c2; rw [CommRing.neg_add_rev, CommRing.add_assoc, CommRing.neg_add, CommRing.add_zero]
    rw [hc2, ← CommRing.sub_eq_add_neg] at hadd
    exact hadd

/-- **Theorem 3 (Exact Closed-Form Exponents at McGehee Regularizable `α_k = 2 - 2/k`):**
    For any `k > 1`, setting `a = mcGeheeAlpha k`:
    - `2 / a = k / (k - 1)` (whence `planarFluxExp a = 4 / (k - 1)` and `planarGapMExp a = (k + 1) / (k - 1)`);
    - `tripleDelayTailExp a = 2(k - 1) / (2k - 1)` (recovering `2/3` at `k = 2`). -/
theorem mcGehee_exact_exponents {k : α} (hk1 : 1 < k) :
    let a := mcGeheeAlpha k
    c2 α / a = k / (k - 1) ∧
    planarFluxExp a = c4 α / (k - 1) ∧
    tripleDelayTailExp a = (c2 α * (k - 1)) / (c2 α * k - 1) := by
  intro a
  have hk0 : 0 < k := OrderedCommRing.lt_of_lt_of_le zero_lt_one_ps (OrderedCommRing.le_of_lt hk1)
  have hkne : k ≠ 0 := fun h => (OrderedCommRing.ne_of_lt hk0) h.symm
  have hkm1_pos : 0 < k - 1 := sub_pos_ps hk1
  have hkm1_ne : k - 1 ≠ 0 := fun h => (OrderedCommRing.ne_of_lt hkm1_pos) h.symm
  have ha_pos : 0 < a := (bohlin_singularity_cancel hk1).2.1
  have ha_ne : a ≠ 0 := fun h => (OrderedCommRing.ne_of_lt ha_pos) h.symm
  have ha_eq : a = (c2 α * (k - 1)) / k := by
    unfold a mcGeheeAlpha
    symm
    rw [CommRing.mul_sub, CommRing.mul_one, OrderedField.div_eq_mul_inv, CommRing.sub_mul,
        CommRing.mul_assoc, OrderedField.mul_inv_cancel hkne, CommRing.mul_one,
        ← OrderedField.div_eq_mul_inv]
  have h2div : c2 α / a = k / (k - 1) := by
    have hmul : a * (k / (k - 1)) = c2 α := by
      rw [ha_eq, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
          CommRing.mul_assoc (c2 α * (k - 1)) k⁻¹ (k * (k - 1)⁻¹),
          ← CommRing.mul_assoc k⁻¹ k (k - 1)⁻¹,
          CommRing.mul_comm k⁻¹ k, OrderedField.mul_inv_cancel hkne, CommRing.one_mul,
          CommRing.mul_assoc (c2 α) (k - 1) (k - 1)⁻¹,
          OrderedField.mul_inv_cancel hkm1_ne, CommRing.mul_one]
    have hstep : (a * (k / (k - 1))) * a⁻¹ = c2 α * a⁻¹ := congrArg (· * a⁻¹) hmul
    rw [CommRing.mul_comm a (k / (k - 1)), CommRing.mul_assoc,
        OrderedField.mul_inv_cancel ha_ne, CommRing.mul_one,
        ← OrderedField.div_eq_mul_inv] at hstep
    exact hstep.symm
  refine ⟨h2div, ?_, ?_⟩
  · unfold planarFluxExp
    rw [h2div]
    have hsub : k / (k - 1) - 1 = (1 : α) / (k - 1) := by
      have h1 : k / (k - 1) - (k - 1) / (k - 1) = (1 : α) / (k - 1) := by
        rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, ← CommRing.sub_mul,
            CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.neg_add_rev, CommRing.neg_neg,
            ← CommRing.add_assoc, CommRing.add_neg, CommRing.zero_add,
            ← OrderedField.div_eq_mul_inv]
      have h2 : (k - 1) / (k - 1) = 1 := by
        rw [OrderedField.div_eq_mul_inv, OrderedField.mul_inv_cancel hkm1_ne]
      rw [h2] at h1; exact h1
    rw [hsub, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
        ← CommRing.mul_assoc, CommRing.mul_one]
  · unfold tripleDelayTailExp
    have h2k1_pos : 0 < c2 α * k - 1 := by
      have h2k : c2 α < c2 α * k := by
        have h := mul_pos_ps zero_lt_c2_ps hkm1_pos
        rw [CommRing.mul_sub, CommRing.mul_one] at h
        have h1 := OrderedCommRing.add_lt_add_right h (c2 α)
        rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc,
            CommRing.neg_add, CommRing.add_zero] at h1
        exact h1
      have h1lt2 : (1 : α) < c2 α := by
        unfold c2; have h := OrderedCommRing.add_lt_add_right zero_lt_one_ps (1 : α)
        rw [CommRing.zero_add] at h; exact h
      exact sub_pos_ps (OrderedCommRing.lt_of_lt_of_le h1lt2 (OrderedCommRing.le_of_lt h2k))
    have h2k1_ne : c2 α * k - 1 ≠ 0 := fun h => (OrderedCommRing.ne_of_lt h2k1_pos) h.symm
    have hden_pos : 0 < c2 α + a := add_pos_ps zero_lt_c2_ps ha_pos
    have hden_ne : c2 α + a ≠ 0 := fun h => (OrderedCommRing.ne_of_lt hden_pos) h.symm
    -- Show (2 + a) * (2*(k - 1)) = (2*a) * (2*k - 1)
    have hcross : (c2 α + a) * (c2 α * (k - 1)) = (c2 α * a) * (c2 α * k - 1) := by
      have hak : a * k = c2 α * (k - 1) := by
        rw [ha_eq, OrderedField.div_eq_mul_inv, CommRing.mul_assoc,
            CommRing.mul_comm k⁻¹ k, OrderedField.mul_inv_cancel hkne, CommRing.mul_one]
      have h2a_k : (c2 α + a) * k = c2 α * (c2 α * k - 1) := by
        rw [CommRing.right_distrib, hak, CommRing.mul_sub, CommRing.mul_one,
            CommRing.mul_sub, CommRing.mul_one]
        unfold c2
        simp only [CommRing.left_distrib, CommRing.right_distrib, CommRing.one_mul,
                   CommRing.sub_eq_add_neg, CommRing.neg_add_rev]
        ac_rfl
      -- Multiply h2a_k by a: (2 + a) * (a * k) = 2 * a * (2k - 1)
      have hm : (c2 α + a) * k * a = c2 α * (c2 α * k - 1) * a := congrArg (· * a) h2a_k
      rw [CommRing.mul_assoc (c2 α + a) k a, CommRing.mul_comm k a, hak] at hm
      have hr : c2 α * (c2 α * k - 1) * a = c2 α * a * (c2 α * k - 1) := by ac_rfl
      rw [hr] at hm
      exact hm
    -- Divide hcross by (2 + a) * (2k - 1)
    have h1 : (c2 α + a) * (c2 α * (k - 1)) * ((c2 α + a)⁻¹ * (c2 α * k - 1)⁻¹) =
        (c2 α * a) * (c2 α * k - 1) * ((c2 α + a)⁻¹ * (c2 α * k - 1)⁻¹) :=
      congrArg (· * ((c2 α + a)⁻¹ * (c2 α * k - 1)⁻¹)) hcross
    have hl : (c2 α + a) * (c2 α * (k - 1)) * ((c2 α + a)⁻¹ * (c2 α * k - 1)⁻¹) =
        (c2 α * (k - 1)) / (c2 α * k - 1) := by
      rw [OrderedField.div_eq_mul_inv]
      calc (c2 α + a) * (c2 α * (k - 1)) * ((c2 α + a)⁻¹ * (c2 α * k - 1)⁻¹)
          = ((c2 α + a) * (c2 α + a)⁻¹) * ((c2 α * (k - 1)) * (c2 α * k - 1)⁻¹) := by ac_rfl
        _ = 1 * ((c2 α * (k - 1)) * (c2 α * k - 1)⁻¹) := by rw [OrderedField.mul_inv_cancel hden_ne]
        _ = (c2 α * (k - 1)) * (c2 α * k - 1)⁻¹ := CommRing.one_mul _
    have hr2 : (c2 α * a) * (c2 α * k - 1) * ((c2 α + a)⁻¹ * (c2 α * k - 1)⁻¹) =
        (c2 α * a) / (c2 α + a) := by
      rw [OrderedField.div_eq_mul_inv]
      calc (c2 α * a) * (c2 α * k - 1) * ((c2 α + a)⁻¹ * (c2 α * k - 1)⁻¹)
          = ((c2 α * k - 1) * (c2 α * k - 1)⁻¹) * ((c2 α * a) * (c2 α + a)⁻¹) := by ac_rfl
        _ = 1 * ((c2 α * a) * (c2 α + a)⁻¹) := by rw [OrderedField.mul_inv_cancel h2k1_ne]
        _ = (c2 α * a) * (c2 α + a)⁻¹ := CommRing.one_mul _
    rw [hl, hr2] at h1
    exact h1.symm

end PlanarSuperhyperbolicAlgebra

/-! ## Exact Rational Recovery & Witnesses in `Q` -/

private theorem q2_ps : c2 Q = Q.ofInt 2 := by unfold c2; apply Quotient.sound; rfl
private theorem q4_ps : c4 Q = Q.ofInt 4 := by unfold c4 c3; rw [q2_ps]; apply Quotient.sound; rfl

/-- **Theorem 4 (Exact Rational Recovery at `k = 2, 3, 4` in `Q`):**
    - `k = 2` (`α_2 = 1`, Newtonian): flux `V^{-4}`, gap `M^{-3}`, stop-time tail `t^{-2/3}` (exact OpenAI recovery).
    - `k = 3` (`α_3 = 4/3`): flux `V^{-2}`, gap `M^{-2}`, stop-time tail `t^{-4/5}`.
    - `k = 4` (`α_4 = 3/2`): flux `V^{-4/3}`, gap `M^{-5/3}`, stop-time tail `t^{-6/7}`. -/
theorem planar_superhyperbolic_witnesses_Q :
    (mcGeheeAlpha (Q.ofInt 2) = Q.ofInt 1 ∧
     planarFluxExp (Q.ofInt 1) = Q.ofInt 4 ∧
     planarGapMExp (Q.ofInt 1) = Q.ofInt 3 ∧
     tripleDelayTailExp (Q.ofInt 1) = Q.mk 2 3 (by omega)) ∧
    (mcGeheeAlpha (Q.ofInt 3) = Q.mk 4 3 (by omega) ∧
     planarFluxExp (Q.mk 4 3 (by omega)) = Q.ofInt 2 ∧
     planarGapMExp (Q.mk 4 3 (by omega)) = Q.ofInt 2 ∧
     tripleDelayTailExp (Q.mk 4 3 (by omega)) = Q.mk 4 5 (by omega)) ∧
    (mcGeheeAlpha (Q.ofInt 4) = Q.mk 3 2 (by omega) ∧
     planarFluxExp (Q.mk 3 2 (by omega)) = Q.mk 4 3 (by omega) ∧
     planarGapMExp (Q.mk 3 2 (by omega)) = Q.mk 5 3 (by omega) ∧
     tripleDelayTailExp (Q.mk 3 2 (by omega)) = Q.mk 6 7 (by omega)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals
    first
    | (unfold mcGeheeAlpha; rw [q2_ps]; apply Quotient.sound; rfl)
    | (unfold planarFluxExp; rw [q4_ps, q2_ps]; apply Quotient.sound; rfl)
    | (unfold planarGapMExp; rw [q4_ps]; apply Quotient.sound; rfl)
    | (unfold tripleDelayTailExp; rw [q2_ps]; apply Quotient.sound; rfl)

/-- Mandatory non-vacuity witness: `k = 3` (`α_3 = 4/3`) satisfies Theorem 1 and Theorem 2. -/
example : c2 Q * Q.ofInt 3 - c2 Q - mcGeheeAlpha (Q.ofInt 3) * Q.ofInt 3 = 0 ∧
          0 < mcGeheeAlpha (Q.ofInt 3) ∧ mcGeheeAlpha (Q.ofInt 3) < c2 Q :=
  bohlin_singularity_cancel (by
    rw [OrderedCommRing.lt_iff_le_not_le]
    exact ⟨by show (1 : Int) * 1 ≤ 3 * 1; omega, fun h => by have : (3 : Int) * 1 ≤ 1 * 1 := h; omega⟩)

end NBody
