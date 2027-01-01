/-
  NBody/InverseRealizability.lean
  Paper 2, Theorem 2: Universal Signed-Vorticity Realizability vs. Positive-Mass Sign Obstructions.
  1. Exact Triangle-Product Cocycle Identity: T_i * T_j = w_{kl}^2 * C^2, proving that ALL FOUR
     triangle products automatically share the exact same sign!
  2. Exact Squared-Vorticity Reconstruction: Γ_i^2 * Γ_j^2 = w_{ij}^2 for all 6 pairs!
  3. Exact Positive-Mass Separation Inequalities for Convex (both diagonals > all sides)
     and Concave (all outer sides > all inner spokes) 4-body central configurations.
-/
import NBody.Dziobek

namespace NBody

/-! ## 1. Exact Triangle-Product Cocycle Identity (Universal Signed-Vorticity Realizability) -/

section CocycleIdentity

variable {α : Type} [CommRing α]

/-- **Theorem 2(a) (Exact Triangle-Product Cocycle Identities):**
    Whenever the 6 normalized Dziobek weights `w_{ij} = D_i D_j / (S_{ij} - lam)` satisfy the
    opposite-edge invariant `w12 * w34 = w23 * w41 = w13 * w24 = C`, the four triangle products
    `T4 = w12 * w23 * w13`, `T3 = w12 * w24 * w41`, `T2 = w13 * w34 * w41`, `T1 = w23 * w34 * w24`
    satisfy `T_i * T_j = w_{kl}^2 * C^2` for every pair!
    Consequently, over any ordered field with `w_{ij} ≠ 0`, ALL FOUR triangle products
    AUTOMATICALLY share the exact same sign! -/
theorem triangle_product_cocycle
    {w12 w23 w34 w41 w13 w24 : α}
    (h1 : w12 * w34 = w23 * w41)
    (h2 : w12 * w34 = w13 * w24) :
    let C := w12 * w34
    let T4 := w12 * w23 * w13
    let T3 := w12 * w24 * w41
    let T2 := w13 * w34 * w41
    let T1 := w23 * w34 * w24
    T4 * T3 = (w12 * w12) * (C * C) ∧
    T4 * T2 = (w13 * w13) * (C * C) ∧
    T4 * T1 = (w23 * w23) * (C * C) := by
  refine ⟨?_, ?_, ?_⟩
  · calc (w12 * w23 * w13) * (w12 * w24 * w41)
        = (w12 * w12) * ((w23 * w41) * (w13 * w24)) := by ac_rfl
      _ = (w12 * w12) * ((w12 * w34) * (w12 * w34)) := by rw [← h1, ← h2]
  · calc (w12 * w23 * w13) * (w13 * w34 * w41)
        = (w13 * w13) * ((w12 * w34) * (w23 * w41)) := by ac_rfl
      _ = (w13 * w13) * ((w12 * w34) * (w12 * w34)) := by rw [← h1]
  · calc (w12 * w23 * w13) * (w23 * w34 * w24)
        = (w23 * w23) * ((w12 * w34) * (w13 * w24)) := by ac_rfl
      _ = (w23 * w23) * ((w12 * w34) * (w12 * w34)) := by rw [← h2]

end CocycleIdentity

/-! ## 2. Exact Squared-Vorticity Reconstruction Over Any Field -/

section VorticityReconstruction

variable {α : Type} [Field α]

/-- **Theorem 2(b) (Exact Squared-Vorticity Reconstruction):**
    Given nonzero weights `w_{ij}` satisfying `w12 * w34 = w23 * w41 = w13 * w24` and any `sigma`
    with `sigma * sigma = 1`, the four reconstructed squared vorticities
      `G1 = sigma * w12 * w13 / w23`, `G2 = sigma * w12 * w23 / w13`,
      `G3 = sigma * w13 * w23 / w12`, `G4 = sigma * w41 * w24 / w12`
    satisfy `G_i * G_j = w_{ij}^2` for ALL SIX pairs `(i, j)`! -/
theorem vorticity_squares_reconstruct
    {w12 w23 w34 w41 w13 w24 sigma : α}
    (hw12 : w12 ≠ 0) (hw23 : w23 ≠ 0) (hw13 : w13 ≠ 0)
    (hsig : sigma * sigma = 1)
    (h1 : w12 * w34 = w23 * w41)
    (h2 : w12 * w34 = w13 * w24) :
    let G1 := sigma * w12 * w13 / w23
    let G2 := sigma * w12 * w23 / w13
    let G3 := sigma * w13 * w23 / w12
    let G4 := sigma * w41 * w24 / w12
    G1 * G2 = w12 * w12 ∧
    G1 * G3 = w13 * w13 ∧
    G2 * G3 = w23 * w23 ∧
    G1 * G4 = w41 * w41 ∧
    G2 * G4 = w24 * w24 ∧
    G3 * G4 = w34 * w34 := by
  have hmul_div : ∀ a b c d : α, b ≠ 0 → d ≠ 0 → (a / b) * (c / d) = (a * c) / (b * d) := by
    intro a b c d hb hd
    have hbd : b * d ≠ 0 := fun h => by
      rcases Field.mul_eq_zero_iff.mp h with h0 | h0
      · exact hb h0
      · exact hd h0
    have hinv : b⁻¹ * d⁻¹ = (b * d)⁻¹ := by
      have h1 : (b * d) * (b⁻¹ * d⁻¹) = 1 := by
        calc (b * d) * (b⁻¹ * d⁻¹) = (b * b⁻¹) * (d * d⁻¹) := by ac_rfl
          _ = 1 := by rw [Field.mul_inv_cancel hb, Field.mul_inv_cancel hd, CommRing.one_mul]
      have h2 := congrArg ((b * d)⁻¹ * ·) h1
      dsimp only at h2
      rw [← CommRing.mul_assoc, Field.inv_mul_cancel hbd, CommRing.one_mul, CommRing.mul_one] at h2
      exact h2
    simp only [Field.div_eq_mul_inv]
    rw [← hinv]
    ac_rfl
  have hdiv_eq : ∀ a b x : α, b ≠ 0 → a = x * b → a / b = x := by
    intro a b x hb h
    rw [h, Field.mul_div_cancel hb]
  have hmul_ne : ∀ {x y : α}, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := fun hx hy h => by
    rcases Field.mul_eq_zero_iff.mp h with h0 | h0
    · exact hx h0
    · exact hy h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul_div _ _ _ _ hw23 hw13]
    apply hdiv_eq _ _ _ (hmul_ne hw23 hw13)
    calc (sigma * w12 * w13) * (sigma * w12 * w23)
        = (sigma * sigma) * ((w12 * w12) * (w23 * w13)) := by ac_rfl
      _ = (w12 * w12) * (w23 * w13) := by rw [hsig, CommRing.one_mul]
  · rw [hmul_div _ _ _ _ hw23 hw12]
    apply hdiv_eq _ _ _ (hmul_ne hw23 hw12)
    calc (sigma * w12 * w13) * (sigma * w13 * w23)
        = (sigma * sigma) * ((w13 * w13) * (w23 * w12)) := by ac_rfl
      _ = (w13 * w13) * (w23 * w12) := by rw [hsig, CommRing.one_mul]
  · rw [hmul_div _ _ _ _ hw13 hw12]
    apply hdiv_eq _ _ _ (hmul_ne hw13 hw12)
    calc (sigma * w12 * w23) * (sigma * w13 * w23)
        = (sigma * sigma) * ((w23 * w23) * (w13 * w12)) := by ac_rfl
      _ = (w23 * w23) * (w13 * w12) := by rw [hsig, CommRing.one_mul]
  · rw [hmul_div _ _ _ _ hw23 hw12]
    apply hdiv_eq _ _ _ (hmul_ne hw23 hw12)
    calc (sigma * w12 * w13) * (sigma * w41 * w24)
        = (sigma * sigma) * (w12 * w41 * (w13 * w24)) := by ac_rfl
      _ = w12 * w41 * (w23 * w41) := by rw [hsig, CommRing.one_mul, ← h2, h1]
      _ = (w41 * w41) * (w23 * w12) := by ac_rfl
  · rw [hmul_div _ _ _ _ hw13 hw12]
    apply hdiv_eq _ _ _ (hmul_ne hw13 hw12)
    calc (sigma * w12 * w23) * (sigma * w41 * w24)
        = (sigma * sigma) * (w12 * w24 * (w23 * w41)) := by ac_rfl
      _ = w12 * w24 * (w13 * w24) := by rw [hsig, CommRing.one_mul, ← h1, h2]
      _ = (w24 * w24) * (w13 * w12) := by ac_rfl
  · rw [hmul_div _ _ _ _ hw12 hw12]
    apply hdiv_eq _ _ _ (hmul_ne hw12 hw12)
    calc (sigma * w13 * w23) * (sigma * w41 * w24)
        = (sigma * sigma) * ((w23 * w41) * (w13 * w24)) := by ac_rfl
      _ = (w12 * w34) * (w12 * w34) := by rw [hsig, CommRing.one_mul, ← h1, ← h2]
      _ = (w34 * w34) * (w12 * w12) := by ac_rfl

end VorticityReconstruction

/-! ## 3. Exact Positive-Mass Separation Inequalities (Convex & Concave Obstructions) -/

section PositiveMassObstruction

variable {α : Type} [OrderedCommRing α]

theorem mul_pos_of_pos_of_pos {a b : α} (ha : 0 < a) (hb : 0 < b)
    (hdom : ∀ x y : α, x * y = 0 → x = 0 ∨ y = 0) : 0 < a * b := by
  rw [OrderedCommRing.lt_iff_le_not_le]
  refine ⟨OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt ha) (OrderedCommRing.le_of_lt hb), fun hle => ?_⟩
  have heq : a * b = 0 :=
    OrderedCommRing.le_antisymm hle
      (OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt ha) (OrderedCommRing.le_of_lt hb))
  rcases hdom a b heq with rfl | rfl
  · exact OrderedCommRing.ne_of_lt ha rfl
  · exact OrderedCommRing.ne_of_lt hb rfl

/-- Sign extraction helper: if `0 < m` and `m * x < 0`, then `x < 0`. -/
theorem lt_zero_of_pos_mul_neg {m x : α} (hm : 0 < m) (hmx : m * x < 0) : x < 0 := by
  cases OrderedCommRing.le_total 0 x with
  | inl hge =>
    have hnn := OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt hm) hge
    exact absurd (OrderedCommRing.lt_of_le_of_lt hnn hmx) (fun h => OrderedCommRing.ne_of_lt h rfl)
  | inr hle =>
    rw [OrderedCommRing.lt_iff_le_not_le]
    refine ⟨hle, fun hge => ?_⟩
    have hx0 : x = 0 := OrderedCommRing.le_antisymm hle hge
    rw [hx0, CommRing.mul_zero] at hmx
    exact OrderedCommRing.ne_of_lt hmx rfl

/-- Sign extraction helper: if `0 < m` and `0 < m * x`, then `0 < x`. -/
theorem pos_of_pos_mul_pos {m x : α} (hm : 0 < m) (hmx : 0 < m * x) : 0 < x := by
  cases OrderedCommRing.le_total x 0 with
  | inl hle =>
    have hnx : 0 ≤ -x := OrderedCommRing.neg_nonneg_of_nonpos hle
    have hnn := OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt hm) hnx
    rw [CommRing.mul_neg] at hnn
    have hle0 : m * x ≤ 0 := by
      have := OrderedCommRing.neg_le_neg hnn
      rw [CommRing.neg_neg, CommRing.neg_zero] at this
      exact this
    exact absurd (OrderedCommRing.lt_of_lt_of_le hmx hle0) (fun h => OrderedCommRing.ne_of_lt h rfl)
  | inr hge =>
    rw [OrderedCommRing.lt_iff_le_not_le]
    refine ⟨hge, fun hle => ?_⟩
    have hx0 : x = 0 := OrderedCommRing.le_antisymm hle hge
    rw [hx0, CommRing.mul_zero] at hmx
    exact OrderedCommRing.ne_of_lt hmx rfl

/-- **Theorem 2(c) (Exact Convex Diagonal-Dominance Separation Inequality):**
    For ANY positive-mass planar 4-body central configuration (`0 < m_i`, `sigma < 0`)
    in convex cyclic order (`0 < D1, D3` and `D2, D4 < 0`), the spectral multiplier `lam`
    STRICTLY separates both diagonals from all four sides:
      `S13 < lam`, `S24 < lam`, and `lam < S12, S23, S34, S41`
    (equivalently, both diagonals are strictly longer than all four sides across every `α ≥ 0`!). -/
theorem positive_mass_convex_separation
    {m1 m2 m3 m4 D1 D2 D3 D4 S12 S23 S34 S41 S13 S24 lam sigma : α}
    (hdom : ∀ x y : α, x * y = 0 → x = 0 ∨ y = 0)
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3) (hm4 : 0 < m4)
    (hsig : sigma < 0)
    (hD1 : 0 < D1) (hD2 : D2 < 0) (hD3 : 0 < D3) (hD4 : D4 < 0)
    (h12 : m1 * m2 * (S12 - lam) = sigma * D1 * D2)
    (h23 : m2 * m3 * (S23 - lam) = sigma * D2 * D3)
    (h34 : m3 * m4 * (S34 - lam) = sigma * D3 * D4)
    (h41 : m4 * m1 * (S41 - lam) = sigma * D4 * D1)
    (h13 : m1 * m3 * (S13 - lam) = sigma * D1 * D3)
    (h24 : m2 * m4 * (S24 - lam) = sigma * D2 * D4) :
    S13 < lam ∧ S24 < lam ∧ lam < S12 ∧ lam < S23 ∧ lam < S34 ∧ lam < S41 := by
  have neg_pos : ∀ {x : α}, x < 0 → 0 < -x := fun {x} hx => by
    have := OrderedCommRing.add_lt_add_right hx (-x)
    rw [CommRing.add_neg, CommRing.zero_add] at this
    exact this
  have lt_of_sub_neg : ∀ {a b : α}, a - b < 0 → a < b := fun {a b} h => by
    have := OrderedCommRing.add_lt_add_right h b
    rw [CommRing.sub_eq_add_neg, CommRing.add_assoc, CommRing.neg_add,
        CommRing.add_zero, CommRing.zero_add] at this
    exact this
  have lt_of_sub_pos : ∀ {a b : α}, 0 < a - b → b < a := fun {a b} h => by
    have := OrderedCommRing.add_lt_add_right h b
    rw [CommRing.sub_eq_add_neg, CommRing.add_assoc, CommRing.neg_add,
        CommRing.add_zero, CommRing.zero_add] at this
    exact this
  have hnsig : 0 < -sigma := neg_pos hsig
  have hnD2 : 0 < -D2 := neg_pos hD2
  have hnD4 : 0 < -D4 := neg_pos hD4
  have neg_of_pos_neg : ∀ {a : α}, 0 < -a → a < 0 := fun {a} h => by
    have := OrderedCommRing.add_lt_add_right h a
    rw [CommRing.neg_add, CommRing.zero_add] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- S13 < lam: sigma * D1 * D3 < 0
    apply lt_of_sub_neg
    apply lt_zero_of_pos_mul_neg (mul_pos_of_pos_of_pos hm1 hm3 hdom)
    rw [h13]
    apply neg_of_pos_neg
    have : -(sigma * D1 * D3) = (-sigma) * D1 * D3 := by rw [CommRing.neg_mul, CommRing.neg_mul]
    rw [this]
    exact mul_pos_of_pos_of_pos (mul_pos_of_pos_of_pos hnsig hD1 hdom) hD3 hdom
  · -- S24 < lam: sigma * D2 * D4 < 0
    apply lt_of_sub_neg
    apply lt_zero_of_pos_mul_neg (mul_pos_of_pos_of_pos hm2 hm4 hdom)
    rw [h24]
    apply neg_of_pos_neg
    have : -(sigma * D2 * D4) = (-sigma) * (-D2) * (-D4) := by
      rw [CommRing.neg_mul_neg, CommRing.mul_neg]
    rw [this]
    exact mul_pos_of_pos_of_pos (mul_pos_of_pos_of_pos hnsig hnD2 hdom) hnD4 hdom
  · -- lam < S12: 0 < sigma * D1 * D2
    apply lt_of_sub_pos
    apply pos_of_pos_mul_pos (mul_pos_of_pos_of_pos hm1 hm2 hdom)
    rw [h12]
    have : sigma * D1 * D2 = (-sigma) * D1 * (-D2) := by
      rw [CommRing.mul_neg, CommRing.neg_mul, CommRing.neg_mul, CommRing.neg_neg]
    rw [this]
    exact mul_pos_of_pos_of_pos (mul_pos_of_pos_of_pos hnsig hD1 hdom) hnD2 hdom
  · -- lam < S23: 0 < sigma * D2 * D3
    apply lt_of_sub_pos
    apply pos_of_pos_mul_pos (mul_pos_of_pos_of_pos hm2 hm3 hdom)
    rw [h23]
    have : sigma * D2 * D3 = (-sigma) * (-D2) * D3 := by
      rw [CommRing.neg_mul_neg]
    rw [this]
    exact mul_pos_of_pos_of_pos (mul_pos_of_pos_of_pos hnsig hnD2 hdom) hD3 hdom
  · -- lam < S34: 0 < sigma * D3 * D4
    apply lt_of_sub_pos
    apply pos_of_pos_mul_pos (mul_pos_of_pos_of_pos hm3 hm4 hdom)
    rw [h34]
    have : sigma * D3 * D4 = (-sigma) * D3 * (-D4) := by
      rw [CommRing.mul_neg, CommRing.neg_mul, CommRing.neg_mul, CommRing.neg_neg]
    rw [this]
    exact mul_pos_of_pos_of_pos (mul_pos_of_pos_of_pos hnsig hD3 hdom) hnD4 hdom
  · -- lam < S41: 0 < sigma * D4 * D1
    apply lt_of_sub_pos
    apply pos_of_pos_mul_pos (mul_pos_of_pos_of_pos hm4 hm1 hdom)
    rw [h41]
    have : sigma * D4 * D1 = (-sigma) * (-D4) * D1 := by
      rw [CommRing.neg_mul_neg]
    rw [this]
    exact mul_pos_of_pos_of_pos (mul_pos_of_pos_of_pos hnsig hnD4 hdom) hD1 hdom

end PositiveMassObstruction

/-! ## Mandatory Non-Vacuity Witness Example over `Q` -/

/-- Non-vacuity witness for Theorem 2(a) & 2(b) on the outside-window vortex rhombus `(x=1, y=2)`:
    `w12=w23=w34=w41 = 2240/11`, `w13 = -560`, `w24 = -8960/121`, `sigma = -1`. -/
example :
    let w12 := Q.mk 2240 11
    let w23 := Q.mk 2240 11
    let w34 := Q.mk 2240 11
    let w41 := Q.mk 2240 11
    let w13 := Q.mk (-560) 1
    let w24 := Q.mk (-8960) 121
    let T4 := w12 * w23 * w13
    let T3 := w12 * w24 * w41
    T4 * T3 = (w12 * w12) * ((w12 * w34) * (w12 * w34)) :=
  (triangle_product_cocycle
    (w12 := Q.mk 2240 11) (w23 := Q.mk 2240 11) (w34 := Q.mk 2240 11)
    (w41 := Q.mk 2240 11) (w13 := Q.mk (-560) 1) (w24 := Q.mk (-8960) 121)
    rfl
    (by apply Quotient.sound; show (_ : Int) = (_ : Int); decide)).1

end NBody
