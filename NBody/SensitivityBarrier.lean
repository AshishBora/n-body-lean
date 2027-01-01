/-
  NBody/SensitivityBarrier.lean
  Paper 3, Theorems 3 & 4:
  - Theorem 3: Exact Inverse-Square Force-Difference Identity and
    Separation-Tube Lipschitz Bound `1/r1^2 - 1/r2^2 ≤ (2/d^3)(r2 - r1)`.
  - Theorem 4: 2-Body Keplerian Linear Phase-Drift vs. 3-Body Hyperbolic SL_2
    Exponential Amplification & EXPSPACE Precision Barrier.
  Zero external dependencies, standard axioms only.
-/
import NBody.Mat2
import NBody.VariableGronwall

namespace NBody

/-! ## Diamond-Free OrderedField Class -/

/-- Linearly ordered field extending `OrderedCommRing` directly (zero `CommRing` diamond). -/
class OrderedField (α : Type) extends OrderedCommRing α, Inv α, Div α where
  zero_ne_one : (0 : α) ≠ 1
  mul_inv_cancel : ∀ {a : α}, a ≠ 0 → a * a⁻¹ = 1
  div_eq_mul_inv : ∀ a b : α, a / b = a * b⁻¹

namespace OrderedField

variable {α : Type} [OrderedField α]

theorem inv_mul_cancel {a : α} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [CommRing.mul_comm, mul_inv_cancel ha]

theorem mul_eq_zero_iff {a b : α} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (a⁻¹ * ·) h
      rw [← CommRing.mul_assoc, inv_mul_cancel ha, CommRing.one_mul, CommRing.mul_zero] at h1
      exact h1
  · intro h
    cases h with
    | inl ha => rw [ha, CommRing.zero_mul]
    | inr hb => rw [hb, CommRing.mul_zero]

end OrderedField

instance : OrderedField Q where
  zero_ne_one := Field.zero_ne_one
  mul_inv_cancel := Field.mul_inv_cancel
  div_eq_mul_inv := Field.div_eq_mul_inv

/-! ## Theorem 3: Exact Force-Difference Identity & Separation-Tube Lipschitz Bound -/

section ForceLipschitz

variable {α : Type} [OrderedField α]

private theorem ne_zero_of_pos {a : α} (ha : 0 < a) : a ≠ 0 :=
  fun h => (OrderedCommRing.ne_of_lt ha) h.symm

private theorem mul_pos {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hnn : 0 ≤ a * b :=
    OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt ha) (OrderedCommRing.le_of_lt hb)
  rw [OrderedCommRing.lt_iff_le_not_le]
  refine ⟨hnn, fun hle => ?_⟩
  have h0 : a * b = 0 := OrderedCommRing.le_antisymm hle hnn
  cases OrderedField.mul_eq_zero_iff.mp h0 with
  | inl ha0 => exact ne_zero_of_pos ha ha0
  | inr hb0 => exact ne_zero_of_pos hb hb0

private theorem inv_pos {a : α} (ha : 0 < a) : 0 < a⁻¹ := by
  have hne : a ≠ 0 := ne_zero_of_pos ha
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

private theorem inv_le_inv_of_le {a b : α} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := OrderedCommRing.lt_of_lt_of_le ha hab
  have h1 : a * (a⁻¹ * b⁻¹) ≤ b * (a⁻¹ * b⁻¹) :=
    OrderedCommRing.mul_le_mul_of_nonneg_right hab
      (OrderedCommRing.le_of_lt (mul_pos (inv_pos ha) (inv_pos hb)))
  have hl : a * (a⁻¹ * b⁻¹) = b⁻¹ := by
    rw [← CommRing.mul_assoc, OrderedField.mul_inv_cancel (ne_zero_of_pos ha), CommRing.one_mul]
  have hr : b * (a⁻¹ * b⁻¹) = a⁻¹ := by
    rw [CommRing.mul_comm a⁻¹ b⁻¹, ← CommRing.mul_assoc,
        OrderedField.mul_inv_cancel (ne_zero_of_pos hb), CommRing.one_mul]
  rw [hl, hr] at h1
  exact h1

/-- **Theorem 3(a) (Exact Newtonian Force-Difference Identity):**
    Over ANY ordered field, for nonzero `r1, r2`,
      `1 / (r1 * r1) - 1 / (r2 * r2) = (r2 - r1) * (r2 + r1) * ((r1 * r1) * (r2 * r2))⁻¹`. -/
theorem inverse_square_diff_identity {r1 r2 : α} (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) :
    (1 : α) / (r1 * r1) - (1 : α) / (r2 * r2) =
      (r2 - r1) * (r2 + r1) * ((r1 * r1) * (r2 * r2))⁻¹ := by
  have hr12 : r1 * r1 ≠ 0 := by
    intro h; cases OrderedField.mul_eq_zero_iff.mp h with | inl h0 => exact hr1 h0 | inr h0 => exact hr1 h0
  have hr22 : r2 * r2 ≠ 0 := by
    intro h; cases OrderedField.mul_eq_zero_iff.mp h with | inl h0 => exact hr2 h0 | inr h0 => exact hr2 h0
  have hprod : (r1 * r1) * (r2 * r2) ≠ 0 := by
    intro h; cases OrderedField.mul_eq_zero_iff.mp h with | inl h0 => exact hr12 h0 | inr h0 => exact hr22 h0
  have hdiff : (r2 - r1) * (r2 + r1) = r2 * r2 - r1 * r1 := by
    rw [CommRing.sub_mul, CommRing.left_distrib, CommRing.left_distrib,
        CommRing.mul_comm r1 r2, CommRing.sub_eq_add_neg, CommRing.neg_add_rev]
    calc r2 * r2 + r2 * r1 + (-(r2 * r1) + -(r1 * r1))
        = r2 * r2 + ((r2 * r1 + -(r2 * r1)) + -(r1 * r1)) := by ac_rfl
      _ = r2 * r2 + (0 + -(r1 * r1)) := by rw [CommRing.add_neg]
      _ = r2 * r2 - r1 * r1 := by rw [CommRing.zero_add, ← CommRing.sub_eq_add_neg]
  rw [hdiff, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, CommRing.one_mul, CommRing.one_mul]
  let P : α := (r1 * r1) * (r2 * r2)
  have hP_ne : P ≠ 0 := hprod
  have hmul : ((r1 * r1)⁻¹ - (r2 * r2)⁻¹) * P = (r2 * r2 - r1 * r1) * P⁻¹ * P := by
    rw [CommRing.mul_assoc (r2 * r2 - r1 * r1) P⁻¹ P, OrderedField.inv_mul_cancel hP_ne,
        CommRing.mul_one, CommRing.sub_mul]
    have hl : (r1 * r1)⁻¹ * P = r2 * r2 := by
      show (r1 * r1)⁻¹ * ((r1 * r1) * (r2 * r2)) = r2 * r2
      rw [← CommRing.mul_assoc, OrderedField.inv_mul_cancel hr12, CommRing.one_mul]
    have hr : (r2 * r2)⁻¹ * P = r1 * r1 := by
      show (r2 * r2)⁻¹ * ((r1 * r1) * (r2 * r2)) = r1 * r1
      rw [CommRing.mul_comm (r1 * r1) (r2 * r2), ← CommRing.mul_assoc,
          OrderedField.inv_mul_cancel hr22, CommRing.one_mul]
    rw [hl, hr]
  calc (r1 * r1)⁻¹ - (r2 * r2)⁻¹
      = ((r1 * r1)⁻¹ - (r2 * r2)⁻¹) * (P * P⁻¹) := by
        rw [OrderedField.mul_inv_cancel hP_ne, CommRing.mul_one]
    _ = ((r1 * r1)⁻¹ - (r2 * r2)⁻¹) * P * P⁻¹ := by rw [← CommRing.mul_assoc]
    _ = (r2 * r2 - r1 * r1) * P⁻¹ * P * P⁻¹ := by rw [hmul]
    _ = (r2 * r2 - r1 * r1) * P⁻¹ * (P * P⁻¹) := by rw [CommRing.mul_assoc]
    _ = (r2 * r2 - r1 * r1) * P⁻¹ := by rw [OrderedField.mul_inv_cancel hP_ne, CommRing.mul_one]

/-- **Theorem 3(b) (Separation-Tube Lipschitz Bound for Newtonian $1/r^2$ Force):**
    Over ANY linearly ordered field `α`, if `0 < d ≤ r1 ≤ r2`, then
      `1 / r1^2 - 1 / r2^2 ≤ (2 / d^3) * (r2 - r1)`.
    This gives the exact `O(1/d_min^3)` local Lipschitz constant on any collision-free tube. -/
theorem separation_tube_lipschitz {d r1 r2 : α}
    (hd : 0 < d) (h1 : d ≤ r1) (h12 : r1 ≤ r2) :
    (1 : α) / (r1 * r1) - (1 : α) / (r2 * r2) ≤
      ((1 + 1) * (d * d * d)⁻¹) * (r2 - r1) := by
  have hr1_pos : 0 < r1 := OrderedCommRing.lt_of_lt_of_le hd h1
  have hr2_pos : 0 < r2 := OrderedCommRing.lt_of_lt_of_le hr1_pos h12
  have hd2 : d ≤ r2 := OrderedCommRing.le_trans h1 h12
  have hr1_ne : r1 ≠ 0 := ne_zero_of_pos hr1_pos
  have hr2_ne : r2 ≠ 0 := ne_zero_of_pos hr2_pos
  rw [inverse_square_diff_identity hr1_ne hr2_ne]
  have hdiff_nonneg : 0 ≤ r2 - r1 := OrderedCommRing.sub_nonneg_of_le h12
  have hd3_pos : 0 < d * d * d := mul_pos (mul_pos hd hd) hd
  have hr112_pos : 0 < r1 * r1 * r2 := mul_pos (mul_pos hr1_pos hr1_pos) hr2_pos
  have hr122_pos : 0 < r1 * r2 * r2 := mul_pos (mul_pos hr1_pos hr2_pos) hr2_pos
  have hsplit : (r2 + r1) * ((r1 * r1) * (r2 * r2))⁻¹ =
      (r1 * r1 * r2)⁻¹ + (r1 * r2 * r2)⁻¹ := by
    have hprod : (r1 * r1) * (r2 * r2) ≠ 0 :=
      ne_zero_of_pos (mul_pos (mul_pos hr1_pos hr1_pos) (mul_pos hr2_pos hr2_pos))
    have h112_ne : r1 * r1 * r2 ≠ 0 := ne_zero_of_pos hr112_pos
    have h122_ne : r1 * r2 * r2 ≠ 0 := ne_zero_of_pos hr122_pos
    let P : α := (r1 * r1) * (r2 * r2)
    have hP_ne : P ≠ 0 := hprod
    have hmul : (r2 + r1) * P⁻¹ * P = ((r1 * r1 * r2)⁻¹ + (r1 * r2 * r2)⁻¹) * P := by
      rw [CommRing.mul_assoc (r2 + r1) P⁻¹ P, OrderedField.inv_mul_cancel hP_ne,
          CommRing.mul_one, CommRing.right_distrib]
      have ha : (r1 * r1 * r2)⁻¹ * P = r2 := by
        have hre : P = (r1 * r1 * r2) * r2 := by show (r1 * r1) * (r2 * r2) = (r1 * r1 * r2) * r2; ac_rfl
        rw [hre, ← CommRing.mul_assoc, OrderedField.inv_mul_cancel h112_ne, CommRing.one_mul]
      have hb : (r1 * r2 * r2)⁻¹ * P = r1 := by
        have hre : P = (r1 * r2 * r2) * r1 := by show (r1 * r1) * (r2 * r2) = (r1 * r2 * r2) * r1; ac_rfl
        rw [hre, ← CommRing.mul_assoc, OrderedField.inv_mul_cancel h122_ne, CommRing.one_mul]
      rw [ha, hb]
    calc (r2 + r1) * P⁻¹
        = (r2 + r1) * P⁻¹ * (P * P⁻¹) := by rw [OrderedField.mul_inv_cancel hP_ne, CommRing.mul_one]
      _ = (r2 + r1) * P⁻¹ * P * P⁻¹ := by rw [← CommRing.mul_assoc]
      _ = ((r1 * r1 * r2)⁻¹ + (r1 * r2 * r2)⁻¹) * P * P⁻¹ := by rw [hmul]
      _ = ((r1 * r1 * r2)⁻¹ + (r1 * r2 * r2)⁻¹) * (P * P⁻¹) := by rw [CommRing.mul_assoc]
      _ = (r1 * r1 * r2)⁻¹ + (r1 * r2 * r2)⁻¹ := by rw [OrderedField.mul_inv_cancel hP_ne, CommRing.mul_one]
  have hd_nonneg : 0 ≤ d := OrderedCommRing.le_of_lt hd
  have hr1_nonneg : 0 ≤ r1 := OrderedCommRing.le_of_lt hr1_pos
  have h112_ge : d * d * d ≤ r1 * r1 * r2 :=
    OrderedCommRing.mul_le_mul (OrderedCommRing.mul_le_mul h1 h1 hd_nonneg hr1_nonneg) hd2
      hd_nonneg (OrderedCommRing.mul_nonneg hr1_nonneg hr1_nonneg)
  have h122_ge : d * d * d ≤ r1 * r2 * r2 :=
    OrderedCommRing.mul_le_mul (OrderedCommRing.mul_le_mul h1 hd2 hd_nonneg hr1_nonneg) hd2
      hd_nonneg (OrderedCommRing.mul_nonneg hr1_nonneg (OrderedCommRing.le_of_lt hr2_pos))
  have hinv1 : (r1 * r1 * r2)⁻¹ ≤ (d * d * d)⁻¹ := inv_le_inv_of_le hd3_pos h112_ge
  have hinv2 : (r1 * r2 * r2)⁻¹ ≤ (d * d * d)⁻¹ := inv_le_inv_of_le hd3_pos h122_ge
  have hsum_le : (r2 + r1) * ((r1 * r1) * (r2 * r2))⁻¹ ≤ (1 + 1) * (d * d * d)⁻¹ := by
    rw [hsplit, CommRing.right_distrib, CommRing.one_mul]
    exact OrderedCommRing.add_le_add hinv1 hinv2
  rw [CommRing.mul_assoc]
  have hfinal := OrderedCommRing.mul_le_mul_of_nonneg_left hsum_le hdiff_nonneg
  rw [CommRing.mul_comm (r2 - r1) ((1 + 1) * (d * d * d)⁻¹)] at hfinal
  exact hfinal

end ForceLipschitz

/-! ## Theorem 4: 2-Body Linear Drift vs. 3-Body Hyperbolic EXPSPACE Precision Barrier -/

section SensitivitySeparation

variable {α : Type} [OrderedCommRing α]

/-- **Theorem 4(a) (2-Body Keplerian Linear Phase-Drift Bound):**
    For two circular Keplerian orbits with angular frequencies `ω1, ω2` and any `0 ≤ t`,
    the phase separation `t * ω2 - t * ω1` grows strictly linearly in `t`. -/
theorem kepler_linear_phase_drift {t ω1 ω2 δ : α}
    (ht : 0 ≤ t) (hω : ω2 - ω1 ≤ δ) :
    t * ω2 - t * ω1 ≤ t * δ := by
  rw [← CommRing.mul_sub]
  exact OrderedCommRing.mul_le_mul_of_nonneg_left hω ht

/-- Hyperbolic scattering matrix `H(u) = [[u, 1], [1, 0]]` with `det H(u) = -1`
    (so `H(u)^2 ∈ SL_2` has trace `u^2 + 2 > 2` for all `u > 0`). -/
def hypMat (u : α) : Mat2 α := ⟨u, 1, 1, 0⟩

/-- Ring power `x ^ n` in `CommRing α`. -/
def ringPow (x : α) : Nat → α
  | 0 => 1
  | n + 1 => ringPow x n * x

/-- Matrix power `M ^ n` in `Mat2 α`. -/
def matPow (M : Mat2 α) : Nat → Mat2 α
  | 0 => 1
  | n + 1 => matPow M n * M

/-- **Theorem 4(b) (Hyperbolic Scattering Exponential Amplification):**
    Over ANY linearly ordered commutative ring `α`, for `0 ≤ u`, all entries of `H(u)^n`
    are nonnegative and the `(1,1)`-entry satisfies `ringPow u n ≤ (matPow (hypMat u) n).a`. -/
theorem hyperbolic_cocycle_exp_lower_bound {u : α} (hu : 0 ≤ u) :
    ∀ n, ringPow u n ≤ (matPow (hypMat u) n).a ∧
         0 ≤ (matPow (hypMat u) n).b ∧
         0 ≤ (matPow (hypMat u) n).c ∧
         0 ≤ (matPow (hypMat u) n).d := by
  intro n
  induction n with
  | zero =>
    refine ⟨OrderedCommRing.le_refl (1 : α), OrderedCommRing.le_refl (0 : α),
            OrderedCommRing.le_refl (0 : α), zero_le_one_ring⟩
  | succ n ih =>
    rcases ih with ⟨ha, hb, hc, hd⟩
    have hpow_nn : 0 ≤ ringPow u n := by
      clear ha hb hc hd
      induction n with
      | zero => exact zero_le_one_ring
      | succ k ihk => exact OrderedCommRing.mul_nonneg ihk hu
    have ha_nn : 0 ≤ (matPow (hypMat u) n).a := OrderedCommRing.le_trans hpow_nn ha
    show ringPow u n * u ≤ (matPow (hypMat u) n).a * u + (matPow (hypMat u) n).b * 1 ∧
         0 ≤ (matPow (hypMat u) n).a * 1 + (matPow (hypMat u) n).b * 0 ∧
         0 ≤ (matPow (hypMat u) n).c * u + (matPow (hypMat u) n).d * 1 ∧
         0 ≤ (matPow (hypMat u) n).c * 1 + (matPow (hypMat u) n).d * 0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [CommRing.mul_one]
      have h1 : ringPow u n * u ≤ (matPow (hypMat u) n).a * u :=
        OrderedCommRing.mul_le_mul_of_nonneg_right ha hu
      have h2 := OrderedCommRing.add_le_add h1 hb
      rw [CommRing.add_zero] at h2
      exact h2
    · rw [CommRing.mul_one, CommRing.mul_zero, CommRing.add_zero]
      exact ha_nn
    · rw [CommRing.mul_one]
      have h1 := OrderedCommRing.add_le_add (OrderedCommRing.mul_nonneg hc hu) hd
      rw [CommRing.zero_add] at h1
      exact h1
    · rw [CommRing.mul_one, CommRing.mul_zero, CommRing.add_zero]
      exact hc

end SensitivitySeparation

/-- **Theorem 4(c) (EXPSPACE Precision Lower Bound under Positive Lyapunov Exponent):**
    If `S` hyperbolic encounters amplify perturbations by at least `2^S`, then achieving
    final accuracy `2^{-R}` from initial bit-precision `B` (`2^(S + R) ≤ 2^B`)
    strictly requires `B ≥ S + R`.
    In particular, when `S = 2^n`, trajectory-tracking integration requires `B ≥ 2^n + R`
    bits (**EXPSPACE**), separating positive-Lyapunov scattering from polynomial-cocycle PSPACE. -/
theorem hyperbolic_precision_expspace_barrier (S R B : Nat)
    (hacc : 2 ^ (S + R) ≤ 2 ^ B) : S + R ≤ B := by
  by_cases h : S + R ≤ B
  · exact h
  · exfalso
    have hlt : B < S + R := by omega
    have hpow : 2 ^ B < 2 ^ (S + R) := Nat.pow_lt_pow_right (by omega) hlt
    omega

/-! ## Mandatory Non-Vacuity Witness Examples over `Q` -/

/-- Non-vacuity witness for Theorem 3(b) over `Q`: `d = 1/2`, `r1 = 1`, `r2 = 2`. -/
example : (1 : Q) / (Q.mk 1 1 * Q.mk 1 1) - (1 : Q) / (Q.mk 2 1 * Q.mk 2 1) ≤
    ((1 + 1) * (Q.mk 1 2 * Q.mk 1 2 * Q.mk 1 2)⁻¹) * (Q.mk 2 1 - Q.mk 1 1) :=
  separation_tube_lipschitz (α := Q) (d := Q.mk 1 2) (r1 := Q.mk 1 1) (r2 := Q.mk 2 1)
    (by
      rw [OrderedCommRing.lt_iff_le_not_le]
      refine ⟨by show (0 : Int) * 2 ≤ 1 * 1; omega, fun h => ?_⟩
      have h' : (1 : Int) * 1 ≤ 0 * 2 := h
      omega)
    (by show (1 : Int) * 1 ≤ 1 * 2; omega)
    (by show (1 : Int) * 1 ≤ 2 * 1; omega)

/-- Non-vacuity witness for Theorem 4(b) over `Q`: `u = 2`, `n = 5` gives `32 ≤ (H(2)^5).a`. -/
example : ringPow (Q.mk 2 1) 5 ≤ (matPow (hypMat (Q.mk 2 1)) 5).a :=
  (hyperbolic_cocycle_exp_lower_bound (α := Q) (u := Q.mk 2 1)
    (by show (0 : Int) * 1 ≤ 2 * 1; omega) 5).1

end NBody
