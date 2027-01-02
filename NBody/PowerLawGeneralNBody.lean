/-
  NBody/PowerLawGeneralNBody.lean
  Paper 16 (`NB-POWERLAW-NBODY-COMPLETE`): Polynomial High-Speed Volume Decay,
  L^p Speed Integrability, and Almost-Everywhere Global Completeness for the
  General Power-Law N-Body Problem.
  Machine-verifies:
    1. Exact N-independent cancellation of the exterior phase-volume degree
       `2 d N - 4 d` in the single-pair vs. double-encounter exponent balance
       across all `N`, `d`, and `α` (both free/energy-shell and `(H, J)`-conditioned
       in `d = 2` and `d = 3`);
    2. Exact closed-form balanced decay exponents `θ_{N,d}^{free}(α)`, `θ_{N,2}(α)`,
       and `θ_{N,3}(α)` with strict positivity throughout `(0, α_dbl(N, d))`;
    3. Exact strict ordering `α_dbl(N, d) < α_expl(N, d)` below the explosion
       frontier for all `N > 4` (`d = 2` and `d = 3`), and exact asymptotic
       ratios `< 3/4` (`d = 2`) and `< 5/7` (`d = 3`);
    4. Exact rational witnesses in `Q` for `N = 4, 6, 7, 8` across `d = 2, 3`
       (including OpenAI Theorem 14.1 recovery `θ_{4,2}(1) = 1/7` and
       `N = 6, d = 3, α = 1/2` giving `θ_{6,3}(1/2) = 6/7`).
  Zero external dependencies, standard axioms only.
-/
import NBody.PowerLawPlanarSuperhyperbolic

namespace NBody

/-- Helper numerals in any `CommRing`. -/
def c5_gn (α : Type) [CommRing α] : α := c4 α + 1
def c6_gn (α : Type) [CommRing α] : α := c5_gn α + 1
def c7_gn (α : Type) [CommRing α] : α := c6_gn α + 1
def c10_gn (α : Type) [CommRing α] : α := c5_gn α + c5_gn α
def c11_gn (α : Type) [CommRing α] : α := c10_gn α + 1
def c14_gn (α : Type) [CommRing α] : α := c7_gn α + c7_gn α
def c18_gn (α : Type) [CommRing α] : α := c10_gn α + c4 α + c4 α
def c19_gn (α : Type) [CommRing α] : α := c18_gn α + 1
def c21_gn (α : Type) [CommRing α] : α := c19_gn α + c2 α

/-- General dimension `d`, `N`-body free (energy-shell) double-encounter decay exponent
    in `P`: `(4d - 2)/a - (2dN - 4d - 1)`. -/
def freeDoubleExp {α : Type} [OrderedField α] (N d a : α) : α :=
  (c4 α * d - c2 α) / a - (c2 α * d * N - c4 α * d - 1)

/-- General dimension `d`, `N`-body free single-pair exterior `P`-exponent `2d(N - 2)`. -/
def freeSinglePExp {α : Type} [CommRing α] (N d : α) : α :=
  c2 α * d * (N - c2 α)

/-- Universal `N`-independent balancing exponent `γ_d(a) = (d - 1)(2 - a) / (4d - 2 + a)`. -/
def universalGamma {α : Type} [OrderedField α] (d a : α) : α :=
  ((d - 1) * (c2 α - a)) / (c4 α * d - c2 α + a)

/-- Closed-form general `(N, d)` energy-shell volume-decay exponent `θ_{N,d}^{free}(a)`. -/
def thetaFree {α : Type} [OrderedField α] (N d a : α) : α :=
  ((d - 1) * (c2 α - a) * ((c4 α * d - c2 α) - (c2 α * d * N - c4 α * d - 1) * a)) /
  (a * (c4 α * d - c2 α + a))

/-- Planar (`d = 2`) `(H, J)`-conditioned double-encounter threshold `α_dbl(N, 2) = 6 / (4N - 11)`. -/
def alphaDbl2D {α : Type} [OrderedField α] (N : α) : α :=
  c6_gn α / (c4 α * N - c11_gn α)

/-- Spatial (`d = 3`) `(H, J)`-conditioned double-encounter threshold `α_dbl(N, 3) = 10 / (6N - 19)`. -/
def alphaDbl3D {α : Type} [OrderedField α] (N : α) : α :=
  c10_gn α / (c6_gn α * N - c19_gn α)

/-- Planar (`d = 2`) explosion frontier `α_expl(N, 2) = 2 / (N - 3)`. -/
def alphaExpl2D {α : Type} [OrderedField α] (N : α) : α :=
  c2 α / (N - c3 α)

/-- Spatial (`d = 3`) explosion frontier `α_expl(N, 3) = 14 / (6N - 21)`. -/
def alphaExpl3D {α : Type} [OrderedField α] (N : α) : α :=
  c14_gn α / (c6_gn α * N - c21_gn α)

/-- Planar (`d = 2`) `(H, J)`-conditioned decay exponent `θ_{N,2}(a)`. -/
def theta2D {α : Type} [OrderedField α] (N a : α) : α :=
  ((c2 α - a) * (c6_gn α - (c4 α * N - c11_gn α) * a)) / (a * (c6_gn α + a))

/-- Spatial (`d = 3`) `(H, J)`-conditioned decay exponent `θ_{N,3}(a)`. -/
def theta3D {α : Type} [OrderedField α] (N a : α) : α :=
  ((c4 α - c2 α * a) * (c10_gn α - (c6_gn α * N - c19_gn α) * a)) / (a * (c10_gn α + a))

section GeneralNBodyAlgebra

variable {α : Type} [OrderedField α]

private theorem add_pos_gn {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 : 0 + b < a + b := OrderedCommRing.add_lt_add_right ha b
  rw [CommRing.zero_add] at h1
  exact OrderedCommRing.lt_of_lt_of_le hb (OrderedCommRing.le_of_lt h1)

private theorem mul_pos_gn {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hnn : 0 ≤ a * b :=
    OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt ha) (OrderedCommRing.le_of_lt hb)
  rw [OrderedCommRing.lt_iff_le_not_le]
  refine ⟨hnn, fun hle => ?_⟩
  have h0 : a * b = 0 := OrderedCommRing.le_antisymm hle hnn
  cases OrderedField.mul_eq_zero_iff.mp h0 with
  | inl ha0 => exact (OrderedCommRing.ne_of_lt ha) ha0.symm
  | inr hb0 => exact (OrderedCommRing.ne_of_lt hb) hb0.symm

private theorem inv_pos_gn {a : α} (ha : 0 < a) : 0 < a⁻¹ := by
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

private theorem div_pos_gn {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [OrderedField.div_eq_mul_inv]
  exact mul_pos_gn ha (inv_pos_gn hb)

private theorem sub_pos_gn {a b : α} (h : b < a) : 0 < a - b := by
  have h1 : b + (-b) < a + (-b) := OrderedCommRing.add_lt_add_right h (-b)
  rw [CommRing.add_neg] at h1
  rw [CommRing.sub_eq_add_neg]
  exact h1

private theorem lt_of_sub_pos_gn {a b : α} (h : 0 < a - b) : b < a := by
  have h1 : 0 + b < (a - b) + b := OrderedCommRing.add_lt_add_right h b
  rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc,
      CommRing.neg_add, CommRing.add_zero] at h1
  exact h1

private theorem neg_add_gn (a b : α) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by ac_rfl
      _ = 0 + 0 := by rw [CommRing.add_neg, CommRing.add_neg]
      _ = 0 := CommRing.zero_add 0
  have h2 := congrArg (· + -(a + b)) h
  dsimp only at h2
  rw [CommRing.zero_add] at h2
  have h3 : (a + b) + (-a + -b) + -(a + b) = ((a + b) + -(a + b)) + (-a + -b) := by ac_rfl
  rw [h3, CommRing.add_neg, CommRing.zero_add] at h2
  exact h2.symm

private theorem neg_neg_gn (a : α) : -(-a) = a := by
  have h : -a + a = 0 := CommRing.neg_add a
  have h2 : -(-a) + (-a + a) = -(-a) + 0 := congrArg (-(-a) + ·) h
  rw [← CommRing.add_assoc, CommRing.neg_add, CommRing.zero_add, CommRing.add_zero] at h2
  exact h2.symm

private theorem mul_inv_rev_gn {a b : α} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have hab : a * b ≠ 0 := fun h => by
    cases OrderedField.mul_eq_zero_iff.mp h with
    | inl h0 => exact ha h0
    | inr h0 => exact hb h0
  have h1 : (a * b) * (b⁻¹ * a⁻¹) = 1 := by
    calc (a * b) * (b⁻¹ * a⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by ac_rfl
      _ = 1 * 1 := by rw [OrderedField.mul_inv_cancel ha, OrderedField.mul_inv_cancel hb]
      _ = 1 := CommRing.one_mul 1
  have h2 := congrArg ((a * b)⁻¹ * ·) h1
  dsimp only at h2
  rw [← CommRing.mul_assoc, CommRing.mul_comm (a * b)⁻¹, OrderedField.mul_inv_cancel hab,
      CommRing.one_mul, CommRing.mul_one] at h2
  exact h2.symm

private theorem inv_inv_gn {a : α} (ha : a ≠ 0) : (a⁻¹)⁻¹ = a := by
  have hai : a⁻¹ ≠ 0 := fun h => by
    have h1 := OrderedField.mul_inv_cancel ha
    rw [h, CommRing.mul_zero] at h1
    exact OrderedField.zero_ne_one h1
  have h1 : a⁻¹ * a = 1 := by rw [CommRing.mul_comm, OrderedField.mul_inv_cancel ha]
  have h2 := congrArg ((a⁻¹)⁻¹ * ·) h1
  dsimp only at h2
  rw [← CommRing.mul_assoc, CommRing.mul_comm (a⁻¹)⁻¹, OrderedField.mul_inv_cancel hai,
      CommRing.one_mul, CommRing.mul_one] at h2
  exact h2.symm

private theorem zero_lt_one_gn : (0 : α) < 1 := by
  rw [OrderedCommRing.lt_iff_le_not_le]
  exact ⟨zero_le_one_ring, fun h => OrderedField.zero_ne_one (OrderedCommRing.le_antisymm zero_le_one_ring h)⟩

private theorem zero_lt_c2_gn : (0 : α) < c2 α := add_pos_gn zero_lt_one_gn zero_lt_one_gn
private theorem zero_lt_c3_gn : (0 : α) < c3 α := add_pos_gn zero_lt_c2_gn zero_lt_one_gn
private theorem zero_lt_c4_gn : (0 : α) < c4 α := add_pos_gn zero_lt_c3_gn zero_lt_one_gn
private theorem zero_lt_c5_gn : (0 : α) < c5_gn α := add_pos_gn zero_lt_c4_gn zero_lt_one_gn
private theorem zero_lt_c6_gn : (0 : α) < c6_gn α := add_pos_gn zero_lt_c5_gn zero_lt_one_gn
private theorem zero_lt_c7_gn : (0 : α) < c7_gn α := add_pos_gn zero_lt_c6_gn zero_lt_one_gn
private theorem zero_lt_c10_gn : (0 : α) < c10_gn α := add_pos_gn zero_lt_c5_gn zero_lt_c5_gn

private theorem c2_mul_c2_gn : c2 α * c2 α = c4 α := by
  unfold c4 c3 c2
  rw [CommRing.left_distrib, CommRing.mul_one]
  ac_rfl

/-- Cancel `(A - (X - 1)) + X = A + 1`. -/
private theorem cancel_sub_sub_one (A X : α) : (A - (X - 1)) + X = A + 1 := by
  rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, neg_add_gn, neg_neg_gn]
  calc A + (-X + 1) + X = A + (-X + X) + 1 := by ac_rfl
    _ = A + 0 + 1 := by rw [CommRing.neg_add]
    _ = A + 1 := by rw [CommRing.add_zero]

/-- **Theorem 1 (Universal `N`-Independent Balancing Cancellation):**
    Across every body count `N`, dimension `d`, and exponent `a`, summing the
    double-encounter `P`-decay exponent and single-pair exterior `P`-exponent
    cancels `2 d N - 4 d` identically:
    `freeDoubleExp N d a + freeSinglePExp N d = (4d - 2)/a + 1`.
    The same `N`-cancellation holds for `(H, J)`-conditioned levels in `d = 2`
    (`(6/a - (4N - 11)) + (4N - 10) = 6/a + 1`) and `d = 3`
    (`(10/a - (6N - 19)) + (6N - 18) = 10/a + 1`). -/
theorem general_nbody_balance_cancellation (N d a : α) :
    freeDoubleExp N d a + freeSinglePExp N d = (c4 α * d - c2 α) / a + 1 ∧
    (c6_gn α / a - (c4 α * N - c11_gn α)) + (c4 α * N - c10_gn α) = c6_gn α / a + 1 ∧
    (c10_gn α / a - (c6_gn α * N - c19_gn α)) + (c6_gn α * N - c18_gn α) = c10_gn α / a + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold freeDoubleExp freeSinglePExp
    have h4 : c2 α * d * (N - c2 α) = c2 α * d * N - c4 α * d := by
      rw [CommRing.mul_sub]
      have h22 : c2 α * d * c2 α = c4 α * d := by
        calc c2 α * d * c2 α = (c2 α * c2 α) * d := by ac_rfl
          _ = c4 α * d := by rw [c2_mul_c2_gn]
      rw [h22]
    rw [h4]
    exact cancel_sub_sub_one ((c4 α * d - c2 α) / a) (c2 α * d * N - c4 α * d)
  · have h11 : c4 α * N - c11_gn α = (c4 α * N - c10_gn α) - 1 := by
      change c4 α * N - (c10_gn α + 1) = (c4 α * N - c10_gn α) - 1
      rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, neg_add_gn]
      ac_rfl
    rw [h11]
    exact cancel_sub_sub_one (c6_gn α / a) (c4 α * N - c10_gn α)
  · have h19 : c6_gn α * N - c19_gn α = (c6_gn α * N - c18_gn α) - 1 := by
      change c6_gn α * N - (c18_gn α + 1) = (c6_gn α * N - c18_gn α) - 1
      rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, neg_add_gn]
      ac_rfl
    rw [h19]
    exact cancel_sub_sub_one (c10_gn α / a) (c6_gn α * N - c18_gn α)

/-- **Theorem 2 (Exact Balanced Decay Exponents and Strict Positivity):**
    (a) For any `d > 1`, `0 < a < 2`, and `(2dN - 4d - 1)a < 4d - 2`,
        `thetaFree N d a > 0`.
    (b) For any `0 < a < 2` and `(4N - 11)a < 6`, `theta2D N a > 0`.
    (c) For any `0 < a < 2` and `(6N - 19)a < 10`, `theta3D N a > 0`. -/
theorem general_nbody_theta_pos {N d a : α}
    (hd : 1 < d) (ha0 : 0 < a) (ha2 : a < c2 α)
    (hfree : (c2 α * d * N - c4 α * d - 1) * a < c4 α * d - c2 α)
    (h2d : (c4 α * N - c11_gn α) * a < c6_gn α)
    (h3d : (c6_gn α * N - c19_gn α) * a < c10_gn α) :
    0 < thetaFree N d a ∧ 0 < theta2D N a ∧ 0 < theta3D N a := by
  have hd1 : 0 < d - 1 := sub_pos_gn hd
  have h2a : 0 < c2 α - a := sub_pos_gn ha2
  have h4d2 : 0 < c4 α * d - c2 α := by
    have hsub := mul_pos_gn zero_lt_c4_gn hd1
    rw [CommRing.mul_sub, CommRing.mul_one] at hsub
    have h1 : c4 α < c4 α * d := lt_of_sub_pos_gn hsub
    have h24 : c2 α < c4 α := by
      have h : (0 : α) < c2 α := zero_lt_c2_gn
      have hlt := OrderedCommRing.add_lt_add_right h (c2 α)
      rw [CommRing.zero_add] at hlt
      have heq : c2 α + c2 α = c4 α := by unfold c4 c3 c2; ac_rfl
      rw [heq] at hlt
      exact hlt
    exact sub_pos_gn (OrderedCommRing.lt_of_lt_of_le h24 (OrderedCommRing.le_of_lt h1))
  refine ⟨?_, ?_, ?_⟩
  · unfold thetaFree
    exact div_pos_gn (mul_pos_gn (mul_pos_gn hd1 h2a) (sub_pos_gn hfree))
      (mul_pos_gn ha0 (add_pos_gn h4d2 ha0))
  · unfold theta2D
    exact div_pos_gn (mul_pos_gn h2a (sub_pos_gn h2d))
      (mul_pos_gn ha0 (add_pos_gn zero_lt_c6_gn ha0))
  · unfold theta3D
    have h42a : 0 < c4 α - c2 α * a := by
      have hmul : 0 < c2 α * (c2 α - a) := mul_pos_gn zero_lt_c2_gn h2a
      rw [CommRing.mul_sub, c2_mul_c2_gn] at hmul
      exact hmul
    exact div_pos_gn (mul_pos_gn h42a (sub_pos_gn h3d))
      (mul_pos_gn ha0 (add_pos_gn zero_lt_c10_gn ha0))

/-- **Theorem 3 (Strict Sub-Explosion Ordering and Asymptotic Ratios `3/4` and `5/7`):**
    For all `N > 4`:
    (a) `α_dbl(N, 2) < α_expl(N, 2)` and `α_dbl(N, 2) / α_expl(N, 2) < 3/4`.
    (b) `α_dbl(N, 3) < α_expl(N, 3)` and `α_dbl(N, 3) / α_expl(N, 3) < 5/7`. -/
theorem general_nbody_below_explosion_frontier {N : α} (hN4 : c4 α < N) :
    alphaDbl2D N < alphaExpl2D N ∧
    alphaDbl3D N < alphaExpl3D N ∧
    alphaDbl2D N / alphaExpl2D N < c3 α / c4 α ∧
    alphaDbl3D N / alphaExpl3D N < c5_gn α / c7_gn α := by
  have hN3 : c3 α < N := by
    have h34 : c3 α < c4 α := by
      have h := OrderedCommRing.add_lt_add_right zero_lt_one_gn (c3 α)
      rw [CommRing.zero_add, CommRing.add_comm 1 (c3 α)] at h
      exact h
    exact OrderedCommRing.lt_of_lt_of_le h34 (OrderedCommRing.le_of_lt hN4)
  have hNm3 : 0 < N - c3 α := sub_pos_gn hN3
  have hNm4 : 0 < N - c4 α := sub_pos_gn hN4
  have h43 : c4 α * c3 α = c11_gn α + 1 := by
    unfold c11_gn c10_gn c5_gn c4 c3 c2
    simp only [CommRing.left_distrib, CommRing.mul_one]
    ac_rfl
  have h4N11 : 0 < c4 α * N - c11_gn α := by
    have h1 : 0 < c4 α * (N - c3 α) := mul_pos_gn zero_lt_c4_gn hNm3
    have heq : c4 α * N - c11_gn α = c4 α * (N - c3 α) + 1 := by
      rw [CommRing.mul_sub, h43, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, neg_add_gn]
      calc c4 α * N + -c11_gn α = c4 α * N + -c11_gn α + 0 := (CommRing.add_zero _).symm
        _ = c4 α * N + -c11_gn α + (-1 + 1) := by rw [CommRing.neg_add]
        _ = c4 α * N + (-c11_gn α + -1) + 1 := by ac_rfl
    rw [heq]
    exact add_pos_gn h1 zero_lt_one_gn
  have h64 : c6_gn α * c4 α = c21_gn α + c3 α := by
    unfold c21_gn c19_gn c18_gn c10_gn c6_gn c5_gn c4 c3 c2
    simp only [CommRing.left_distrib, CommRing.mul_one]
    ac_rfl
  have h6N21 : 0 < c6_gn α * N - c21_gn α := by
    have h1 : 0 < c6_gn α * (N - c4 α) := mul_pos_gn zero_lt_c6_gn hNm4
    have heq : c6_gn α * N - c21_gn α = c6_gn α * (N - c4 α) + c3 α := by
      rw [CommRing.mul_sub, h64, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, neg_add_gn]
      calc c6_gn α * N + -c21_gn α = c6_gn α * N + -c21_gn α + 0 := (CommRing.add_zero _).symm
        _ = c6_gn α * N + -c21_gn α + (-c3 α + c3 α) := by rw [CommRing.neg_add]
        _ = c6_gn α * N + (-c21_gn α + -c3 α) + c3 α := by ac_rfl
    rw [heq]
    exact add_pos_gn h1 zero_lt_c3_gn
  have h19_21 : c6_gn α * N - c19_gn α = (c6_gn α * N - c21_gn α) + c2 α := by
    change c6_gn α * N - c19_gn α = (c6_gn α * N - (c19_gn α + c2 α)) + c2 α
    rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, neg_add_gn]
    calc c6_gn α * N + -c19_gn α = c6_gn α * N + -c19_gn α + 0 := (CommRing.add_zero _).symm
      _ = c6_gn α * N + -c19_gn α + (-c2 α + c2 α) := by rw [CommRing.neg_add]
      _ = c6_gn α * N + (-c19_gn α + -c2 α) + c2 α := by ac_rfl
  have h6N19 : 0 < c6_gn α * N - c19_gn α := by
    rw [h19_21]
    exact add_pos_gn h6N21 zero_lt_c2_gn
  -- Helper: a/b < c/d for b,d > 0 iff 0 < c*b - a*d
  have hdiv_lt : ∀ {x y z w : α}, 0 < y → 0 < w → 0 < z * y - x * w → x / y < z / w := by
    intro x y z w hy hw hnum
    have hpos : 0 < (z * y - x * w) / (y * w) := div_pos_gn hnum (mul_pos_gn hy hw)
    have hyne : y ≠ 0 := fun h => (OrderedCommRing.ne_of_lt hy) h.symm
    have hwne : w ≠ 0 := fun h => (OrderedCommRing.ne_of_lt hw) h.symm
    have heq : (z * y - x * w) / (y * w) = z / w - x / y := by
      rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
          CommRing.sub_mul, mul_inv_rev_gn hyne hwne]
      have t1 : z * y * (w⁻¹ * y⁻¹) = z * w⁻¹ := by
        calc z * y * (w⁻¹ * y⁻¹) = (y * y⁻¹) * (z * w⁻¹) := by ac_rfl
          _ = 1 * (z * w⁻¹) := by rw [OrderedField.mul_inv_cancel hyne]
          _ = z * w⁻¹ := CommRing.one_mul _
      have t2 : x * w * (w⁻¹ * y⁻¹) = x * y⁻¹ := by
        calc x * w * (w⁻¹ * y⁻¹) = (w * w⁻¹) * (x * y⁻¹) := by ac_rfl
          _ = 1 * (x * y⁻¹) := by rw [OrderedField.mul_inv_cancel hwne]
          _ = x * y⁻¹ := CommRing.one_mul _
      rw [t1, t2]
    rw [heq] at hpos
    exact lt_of_sub_pos_gn hpos
  -- Ratio identities
  have h2_ne : (c2 α : α) ≠ 0 := fun h => (OrderedCommRing.ne_of_lt zero_lt_c2_gn) h.symm
  have hNm3_ne : N - c3 α ≠ 0 := fun h => (OrderedCommRing.ne_of_lt hNm3) h.symm
  have h623 : c6_gn α = c3 α * c2 α := by
    unfold c6_gn c5_gn c4 c3 c2
    simp only [CommRing.left_distrib, CommRing.mul_one]
    ac_rfl
  have hrat2 : alphaDbl2D N / alphaExpl2D N = (c3 α * (N - c3 α)) / (c4 α * N - c11_gn α) := by
    unfold alphaDbl2D alphaExpl2D
    rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
        OrderedField.div_eq_mul_inv]
    have hinv_ne : (N - c3 α)⁻¹ ≠ 0 := fun h => (OrderedCommRing.ne_of_lt (inv_pos_gn hNm3)) h.symm
    rw [mul_inv_rev_gn h2_ne hinv_ne, inv_inv_gn hNm3_ne, h623]
    calc c3 α * c2 α * (c4 α * N - c11_gn α)⁻¹ * ((N - c3 α) * (c2 α)⁻¹)
        = (c2 α * (c2 α)⁻¹) * (c3 α * (N - c3 α) * (c4 α * N - c11_gn α)⁻¹) := by ac_rfl
      _ = 1 * (c3 α * (N - c3 α) * (c4 α * N - c11_gn α)⁻¹) := by rw [OrderedField.mul_inv_cancel h2_ne]
      _ = c3 α * (N - c3 α) * (c4 α * N - c11_gn α)⁻¹ := CommRing.one_mul _
  have h14_ne : (c14_gn α : α) ≠ 0 := fun h =>
    (OrderedCommRing.ne_of_lt (add_pos_gn zero_lt_c7_gn zero_lt_c7_gn)) h.symm
  have h6N21_ne : c6_gn α * N - c21_gn α ≠ 0 := fun h => (OrderedCommRing.ne_of_lt h6N21) h.symm
  have h6N19_ne : c6_gn α * N - c19_gn α ≠ 0 := fun h => (OrderedCommRing.ne_of_lt h6N19) h.symm
  have h7_ne : (c7_gn α : α) ≠ 0 := fun h => (OrderedCommRing.ne_of_lt zero_lt_c7_gn) h.symm
  have h10_52 : c10_gn α = c5_gn α * c2 α := by
    unfold c10_gn c2; rw [CommRing.left_distrib, CommRing.mul_one]
  have h14_72 : c14_gn α = c7_gn α * c2 α := by
    unfold c14_gn c2; rw [CommRing.left_distrib, CommRing.mul_one]
  have hrat3 : alphaDbl3D N / alphaExpl3D N =
      (c5_gn α * (c6_gn α * N - c21_gn α)) / (c7_gn α * (c6_gn α * N - c19_gn α)) := by
    unfold alphaDbl3D alphaExpl3D
    rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
        OrderedField.div_eq_mul_inv]
    have hinv_ne : (c6_gn α * N - c21_gn α)⁻¹ ≠ 0 :=
      fun h => (OrderedCommRing.ne_of_lt (inv_pos_gn h6N21)) h.symm
    rw [mul_inv_rev_gn h14_ne hinv_ne, inv_inv_gn h6N21_ne, h10_52, h14_72,
        mul_inv_rev_gn h7_ne h2_ne, mul_inv_rev_gn h7_ne h6N19_ne]
    calc c5_gn α * c2 α * (c6_gn α * N - c19_gn α)⁻¹ * ((c6_gn α * N - c21_gn α) * ((c2 α)⁻¹ * (c7_gn α)⁻¹))
        = (c2 α * (c2 α)⁻¹) * (c5_gn α * (c6_gn α * N - c21_gn α) * ((c6_gn α * N - c19_gn α)⁻¹ * (c7_gn α)⁻¹)) := by ac_rfl
      _ = 1 * (c5_gn α * (c6_gn α * N - c21_gn α) * ((c6_gn α * N - c19_gn α)⁻¹ * (c7_gn α)⁻¹)) := by
          rw [OrderedField.mul_inv_cancel h2_ne]
      _ = c5_gn α * (c6_gn α * N - c21_gn α) * ((c6_gn α * N - c19_gn α)⁻¹ * (c7_gn α)⁻¹) := CommRing.one_mul _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- alphaDbl2D N < alphaExpl2D N: 2(4N - 11) - 6(N - 3) = 2(N - 3) + 2 > 0
    unfold alphaDbl2D alphaExpl2D
    apply hdiv_lt h4N11 hNm3
    have h4N11_eq : c4 α * N - c11_gn α = c4 α * (N - c3 α) + 1 := by
      rw [CommRing.mul_sub, h43, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, neg_add_gn]
      calc c4 α * N + -c11_gn α = c4 α * N + -c11_gn α + 0 := (CommRing.add_zero _).symm
        _ = c4 α * N + -c11_gn α + (-1 + 1) := by rw [CommRing.neg_add]
        _ = c4 α * N + (-c11_gn α + -1) + 1 := by ac_rfl
    have h24 : c2 α * c4 α = c6_gn α + c2 α := by
      unfold c6_gn c5_gn c4 c3 c2
      simp only [CommRing.left_distrib, CommRing.mul_one]
      ac_rfl
    have hdiff : c2 α * (c4 α * N - c11_gn α) - c6_gn α * (N - c3 α) =
        c2 α * (N - c3 α) + c2 α := by
      rw [h4N11_eq, CommRing.left_distrib, CommRing.mul_one, ← CommRing.mul_assoc, h24,
          CommRing.right_distrib, CommRing.sub_eq_add_neg]
      calc c6_gn α * (N - c3 α) + c2 α * (N - c3 α) + c2 α + -(c6_gn α * (N - c3 α))
          = (c6_gn α * (N - c3 α) + -(c6_gn α * (N - c3 α))) + (c2 α * (N - c3 α) + c2 α) := by ac_rfl
        _ = 0 + (c2 α * (N - c3 α) + c2 α) := by rw [CommRing.add_neg]
        _ = c2 α * (N - c3 α) + c2 α := CommRing.zero_add _
    rw [hdiff]
    exact add_pos_gn (mul_pos_gn zero_lt_c2_gn hNm3) zero_lt_c2_gn
  · -- alphaDbl3D N < alphaExpl3D N: 14(6N - 19) - 10(6N - 21) = 4(6N - 21) + 14*2 > 0
    unfold alphaDbl3D alphaExpl3D
    apply hdiv_lt h6N19 h6N21
    have h14_10 : c14_gn α = c10_gn α + c4 α := by
      unfold c14_gn c10_gn c7_gn c6_gn c5_gn c4 c3 c2; ac_rfl
    have hdiff : c14_gn α * (c6_gn α * N - c19_gn α) - c10_gn α * (c6_gn α * N - c21_gn α) =
        c4 α * (c6_gn α * N - c21_gn α) + c14_gn α * c2 α := by
      rw [h19_21, CommRing.left_distrib, CommRing.sub_eq_add_neg]
      have hsub : c14_gn α * (c6_gn α * N - c21_gn α) + -(c10_gn α * (c6_gn α * N - c21_gn α)) =
          c4 α * (c6_gn α * N - c21_gn α) := by
        rw [h14_10, CommRing.right_distrib]
        calc c10_gn α * (c6_gn α * N - c21_gn α) + c4 α * (c6_gn α * N - c21_gn α) +
              -(c10_gn α * (c6_gn α * N - c21_gn α))
            = (c10_gn α * (c6_gn α * N - c21_gn α) + -(c10_gn α * (c6_gn α * N - c21_gn α))) +
              c4 α * (c6_gn α * N - c21_gn α) := by ac_rfl
          _ = 0 + c4 α * (c6_gn α * N - c21_gn α) := by rw [CommRing.add_neg]
          _ = c4 α * (c6_gn α * N - c21_gn α) := CommRing.zero_add _
      calc c14_gn α * (c6_gn α * N - c21_gn α) + c14_gn α * c2 α + -(c10_gn α * (c6_gn α * N - c21_gn α))
          = (c14_gn α * (c6_gn α * N - c21_gn α) + -(c10_gn α * (c6_gn α * N - c21_gn α))) + c14_gn α * c2 α := by ac_rfl
        _ = c4 α * (c6_gn α * N - c21_gn α) + c14_gn α * c2 α := by rw [hsub]
    rw [hdiff]
    exact add_pos_gn (mul_pos_gn zero_lt_c4_gn h6N21)
      (mul_pos_gn (add_pos_gn zero_lt_c7_gn zero_lt_c7_gn) zero_lt_c2_gn)
  · -- alphaDbl2D N / alphaExpl2D N < 3/4: 3(4N - 11) - 3(N - 3)*4 = 3 > 0
    rw [hrat2]
    apply hdiv_lt h4N11 zero_lt_c4_gn
    have h4N11_eq : c4 α * N - c11_gn α = c4 α * (N - c3 α) + 1 := by
      rw [CommRing.mul_sub, h43, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, neg_add_gn]
      calc c4 α * N + -c11_gn α = c4 α * N + -c11_gn α + 0 := (CommRing.add_zero _).symm
        _ = c4 α * N + -c11_gn α + (-1 + 1) := by rw [CommRing.neg_add]
        _ = c4 α * N + (-c11_gn α + -1) + 1 := by ac_rfl
    have hdiff : c3 α * (c4 α * N - c11_gn α) - c3 α * (N - c3 α) * c4 α = c3 α := by
      rw [h4N11_eq, CommRing.left_distrib, CommRing.mul_one, CommRing.sub_eq_add_neg]
      have heq : c3 α * (c4 α * (N - c3 α)) = c3 α * (N - c3 α) * c4 α := by ac_rfl
      rw [heq]
      calc c3 α * (N - c3 α) * c4 α + c3 α + -(c3 α * (N - c3 α) * c4 α)
          = (c3 α * (N - c3 α) * c4 α + -(c3 α * (N - c3 α) * c4 α)) + c3 α := by ac_rfl
        _ = 0 + c3 α := by rw [CommRing.add_neg]
        _ = c3 α := CommRing.zero_add _
    rw [hdiff]
    exact zero_lt_c3_gn
  · -- alphaDbl3D N / alphaExpl3D N < 5/7: 5*7*(6N - 19) - 5*(6N - 21)*7 = 5*7*2 > 0
    rw [hrat3]
    apply hdiv_lt (mul_pos_gn zero_lt_c7_gn h6N19) zero_lt_c7_gn
    have hdiff : c5_gn α * (c7_gn α * (c6_gn α * N - c19_gn α)) -
        c5_gn α * (c6_gn α * N - c21_gn α) * c7_gn α = c5_gn α * (c7_gn α * c2 α) := by
      rw [h19_21, CommRing.left_distrib, CommRing.left_distrib, CommRing.sub_eq_add_neg]
      have heq : c5_gn α * (c7_gn α * (c6_gn α * N - c21_gn α)) =
          c5_gn α * (c6_gn α * N - c21_gn α) * c7_gn α := by ac_rfl
      rw [heq]
      calc c5_gn α * (c6_gn α * N - c21_gn α) * c7_gn α + c5_gn α * (c7_gn α * c2 α) +
            -(c5_gn α * (c6_gn α * N - c21_gn α) * c7_gn α)
          = (c5_gn α * (c6_gn α * N - c21_gn α) * c7_gn α +
             -(c5_gn α * (c6_gn α * N - c21_gn α) * c7_gn α)) + c5_gn α * (c7_gn α * c2 α) := by ac_rfl
        _ = 0 + c5_gn α * (c7_gn α * c2 α) := by rw [CommRing.add_neg]
        _ = c5_gn α * (c7_gn α * c2 α) := CommRing.zero_add _
    rw [hdiff]
    exact mul_pos_gn zero_lt_c5_gn (mul_pos_gn zero_lt_c7_gn zero_lt_c2_gn)

end GeneralNBodyAlgebra

/-! ## Exact Rational Witnesses in `Q` -/

private theorem q2_gn : c2 Q = Q.ofInt 2 := by unfold c2; apply Quotient.sound; rfl
private theorem q3_gn : c3 Q = Q.ofInt 3 := by unfold c3; rw [q2_gn]; apply Quotient.sound; rfl
private theorem q4_gn : c4 Q = Q.ofInt 4 := by unfold c4; rw [q3_gn]; apply Quotient.sound; rfl
private theorem q5_gn : c5_gn Q = Q.ofInt 5 := by unfold c5_gn; rw [q4_gn]; apply Quotient.sound; rfl
private theorem q6_gn : c6_gn Q = Q.ofInt 6 := by unfold c6_gn; rw [q5_gn]; apply Quotient.sound; rfl
private theorem q7_gn : c7_gn Q = Q.ofInt 7 := by unfold c7_gn; rw [q6_gn]; apply Quotient.sound; rfl
private theorem q10_gn : c10_gn Q = Q.ofInt 10 := by unfold c10_gn; rw [q5_gn]; apply Quotient.sound; rfl
private theorem q11_gn : c11_gn Q = Q.ofInt 11 := by unfold c11_gn; rw [q10_gn]; apply Quotient.sound; rfl
private theorem q14_gn : c14_gn Q = Q.ofInt 14 := by unfold c14_gn; rw [q7_gn]; apply Quotient.sound; rfl
private theorem q18_gn : c18_gn Q = Q.ofInt 18 := by unfold c18_gn; rw [q10_gn, q4_gn]; apply Quotient.sound; rfl
private theorem q19_gn : c19_gn Q = Q.ofInt 19 := by unfold c19_gn; rw [q18_gn]; apply Quotient.sound; rfl
private theorem q21_gn : c21_gn Q = Q.ofInt 21 := by unfold c21_gn; rw [q19_gn, q2_gn]; apply Quotient.sound; rfl

/-- **Theorem 4 (Exact Rational Witnesses in `Q` Across `N = 4, 6, 7, 8` and `d = 2, 3`):**
    Verifies exact threshold and decay-exponent values:
    - `N = 4, d = 2, α = 1`: `θ_{4,2}(1) = 1/7` (OpenAI Theorem 14.1 recovery),
    - `N = 6, d = 3`: `α_dbl(6,3) = 10/17`, `α_expl(6,3) = 14/15`,
      `θ_{6,3}(1/2) = 6/7`, `θ_{6,3}(1/3) = 130/31`,
    - `N = 6, d = 2`: `α_dbl(6,2) = 6/13`, `α_expl(6,2) = 2/3`,
      `θ_{6,2}(2/5) = 1/2`, `θ_{6,2}(1/3) = 25/19`,
    - `N = 7, d = 3`: `α_dbl(7,3) = 10/23`, `θ_{7,3}(1/3) = 70/31`,
    - `N = 8, d = 3`: `α_dbl(8,3) = 10/29`, `θ_{8,3}(1/4) = 154/41`. -/
theorem general_nbody_witnesses_Q :
    theta2D (Q.ofInt 4) (Q.ofInt 1) = Q.mk 1 7 (by omega) ∧
    alphaDbl3D (Q.ofInt 6) = Q.mk 10 17 (by omega) ∧
    alphaExpl3D (Q.ofInt 6) = Q.mk 14 15 (by omega) ∧
    theta3D (Q.ofInt 6) (Q.mk 1 2 (by omega)) = Q.mk 6 7 (by omega) ∧
    theta3D (Q.ofInt 6) (Q.mk 1 3 (by omega)) = Q.mk 130 31 (by omega) ∧
    alphaDbl2D (Q.ofInt 6) = Q.mk 6 13 (by omega) ∧
    alphaExpl2D (Q.ofInt 6) = Q.mk 2 3 (by omega) ∧
    theta2D (Q.ofInt 6) (Q.mk 2 5 (by omega)) = Q.mk 1 2 (by omega) ∧
    theta2D (Q.ofInt 6) (Q.mk 1 3 (by omega)) = Q.mk 25 19 (by omega) ∧
    alphaDbl3D (Q.ofInt 7) = Q.mk 10 23 (by omega) ∧
    theta3D (Q.ofInt 7) (Q.mk 1 3 (by omega)) = Q.mk 70 31 (by omega) ∧
    alphaDbl3D (Q.ofInt 8) = Q.mk 10 29 (by omega) ∧
    theta3D (Q.ofInt 8) (Q.mk 1 4 (by omega)) = Q.mk 154 41 (by omega) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | (unfold theta2D; rw [q2_gn, q4_gn, q6_gn, q11_gn]; apply Quotient.sound; rfl)
    | (unfold theta3D; rw [q2_gn, q4_gn, q6_gn, q10_gn, q19_gn]; apply Quotient.sound; rfl)
    | (unfold alphaDbl2D; rw [q4_gn, q6_gn, q11_gn]; apply Quotient.sound; rfl)
    | (unfold alphaExpl2D; rw [q2_gn, q3_gn]; apply Quotient.sound; rfl)
    | (unfold alphaDbl3D; rw [q6_gn, q10_gn, q19_gn]; apply Quotient.sound; rfl)
    | (unfold alphaExpl3D; rw [q6_gn, q14_gn, q21_gn]; apply Quotient.sound; rfl)

/-- Mandatory non-vacuity witness inhabiting all hypotheses of Theorems 1--3
    at `N = 6, d = 3, α = 1/3` over `Q`. -/
example :
    0 < thetaFree (Q.ofInt 6) (Q.ofInt 3) (Q.mk 1 3 (by omega)) ∧
    0 < theta2D (Q.ofInt 6) (Q.mk 1 3 (by omega)) ∧
    0 < theta3D (Q.ofInt 6) (Q.mk 1 3 (by omega)) ∧
    alphaDbl2D (Q.ofInt 6) < alphaExpl2D (Q.ofInt 6) ∧
    alphaDbl3D (Q.ofInt 6) < alphaExpl3D (Q.ofInt 6) := by
  have h1 := general_nbody_theta_pos (N := Q.ofInt 6) (d := Q.ofInt 3) (a := Q.mk 1 3 (by omega))
    (by rw [OrderedCommRing.lt_iff_le_not_le]; exact ⟨by show (1 : Int) * 1 ≤ 3 * 1; omega, fun h => by have : (3 : Int) * 1 ≤ 1 * 1 := h; omega⟩)
    (by rw [OrderedCommRing.lt_iff_le_not_le]; exact ⟨by show (0 : Int) * 3 ≤ 1 * 1; omega, fun h => by have : (1 : Int) * 1 ≤ 0 * 3 := h; omega⟩)
    (by rw [q2_gn, OrderedCommRing.lt_iff_le_not_le]; exact ⟨by show (1 : Int) * 1 ≤ 2 * 3; omega, fun h => by have : (2 : Int) * 3 ≤ 1 * 1 := h; omega⟩)
    (by rw [q2_gn, q4_gn, OrderedCommRing.lt_iff_le_not_le]; exact ⟨by show (23 : Int) * 1 ≤ 10 * 3; omega, fun h => by have : (10 : Int) * 3 ≤ 23 * 1 := h; omega⟩)
    (by rw [q4_gn, q6_gn, q11_gn, OrderedCommRing.lt_iff_le_not_le]; exact ⟨by show (13 : Int) * 1 ≤ 6 * 3; omega, fun h => by have : (6 : Int) * 3 ≤ 13 * 1 := h; omega⟩)
    (by rw [q6_gn, q10_gn, q19_gn, OrderedCommRing.lt_iff_le_not_le]; exact ⟨by show (17 : Int) * 1 ≤ 10 * 3; omega, fun h => by have : (10 : Int) * 3 ≤ 17 * 1 := h; omega⟩)
  have h2 := general_nbody_below_explosion_frontier (N := Q.ofInt 6)
    (by rw [q4_gn, OrderedCommRing.lt_iff_le_not_le]; exact ⟨by show (4 : Int) * 1 ≤ 6 * 1; omega, fun h => by have : (6 : Int) * 1 ≤ 4 * 1 := h; omega⟩)
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1⟩

end NBody
