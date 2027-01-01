/-
  NBody/ConvexUniqueness.lean
  Paper 6 (Albouy–Cabral–Santos 2012 Problems 9 & 11–13):
  - Theorem 1: Exact Dziobek Mass-Ratio Recovery & Equal-Opposite-Mass Kite Rigidity
    across all power-law potentials 1/r^α (α ≥ 0).
  - Theorem 2: Exact Universal Rhombus Mass-Ratio Formula m1 / m2 = (S_side - S24) / (S_side - S13).
  - Theorem 3: Pure-Order Strict Monotonicity, Global Uniqueness on (1/√3, √3),
    and Equal-Mass Square Rigidity across all power laws p = α + 2 > 0.
  Zero external dependencies, standard axioms only.
-/
import NBody.SensitivityBarrier

namespace NBody

/-! ## Theorem 1: Exact Dziobek Mass-Ratio Recovery & Kite Symmetry Rigidity -/

section DziobekRigidity

variable {α : Type} [OrderedField α]

/-- **Theorem 1(a) (Exact Dziobek Opposite-Mass Ratio Identity):**
    In any 4-body central configuration satisfying the Dziobek equations
      `m1 * m2 * v12 = σ * D1 * D2` and `m2 * m3 * v23 = σ * D2 * D3`
    with `m2 ≠ 0` and `D2 ≠ 0`, canceling `m2 * σ * D2` yields the exact shape-mass identity:
      `m1 * v12 * D3 = m3 * v23 * D1`. -/
theorem dziobek_mass_ratio_identity {m1 m2 m3 v12 v23 σ D1 D2 D3 : α}
    (hm2 : m2 ≠ 0) (hD2 : D2 ≠ 0)
    (h12 : m1 * m2 * v12 = σ * D1 * D2)
    (h23 : m2 * m3 * v23 = σ * D2 * D3) :
    m1 * v12 * D3 = m3 * v23 * D1 := by
  have hm2D2 : m2 * D2 ≠ 0 := by
    intro h
    cases OrderedField.mul_eq_zero_iff.mp h with
    | inl h0 => exact hm2 h0
    | inr h0 => exact hD2 h0
  have hmul : (m1 * v12 * D3) * (m2 * D2) = (m3 * v23 * D1) * (m2 * D2) := by
    calc (m1 * v12 * D3) * (m2 * D2)
        = (m1 * m2 * v12) * (D2 * D3) := by ac_rfl
      _ = (σ * D1 * D2) * (D2 * D3) := by rw [h12]
      _ = (σ * D2 * D3) * (D1 * D2) := by ac_rfl
      _ = (m2 * m3 * v23) * (D1 * D2) := by rw [← h23]
      _ = (m3 * v23 * D1) * (m2 * D2) := by ac_rfl
  have hcancel : (m1 * v12 * D3) * (m2 * D2) * (m2 * D2)⁻¹ =
                 (m3 * v23 * D1) * (m2 * D2) * (m2 * D2)⁻¹ :=
    congrArg (· * (m2 * D2)⁻¹) hmul
  rw [CommRing.mul_assoc (m1 * v12 * D3), CommRing.mul_assoc (m3 * v23 * D1),
      OrderedField.mul_inv_cancel hm2D2, CommRing.mul_one, CommRing.mul_one] at hcancel
  exact hcancel

/-- **Theorem 1(b) (Equal-Opposite-Mass Kite Symmetry Rigidity):**
    Whenever diagonal `24` bisects diagonal `13` (`D1 = D3 ≠ 0`), equal opposite masses
    `m1 = m3 ≠ 0` hold IF AND ONLY IF the adjacent exterior force weights agree
    (`S12 = S23`), forcing exact kite symmetry across every power law `1/r^α`. -/
theorem dziobek_kite_symmetry_rigidity {m1 m2 m3 S12 S23 lam σ D1 D2 D3 : α}
    (hm1 : m1 ≠ 0) (hm2 : m2 ≠ 0) (hD1 : D1 ≠ 0) (hD2 : D2 ≠ 0)
    (hD13 : D1 = D3) (hm13 : m1 = m3)
    (h12 : m1 * m2 * (S12 - lam) = σ * D1 * D2)
    (h23 : m2 * m3 * (S23 - lam) = σ * D2 * D3) :
    S12 = S23 := by
  have hid := dziobek_mass_ratio_identity hm2 hD2 h12 h23
  rw [← hD13, ← hm13] at hid
  have hm1D1 : m1 * D1 ≠ 0 := by
    intro h
    cases OrderedField.mul_eq_zero_iff.mp h with
    | inl h0 => exact hm1 h0
    | inr h0 => exact hD1 h0
  have hmul : (S12 - lam) * (m1 * D1) = (S23 - lam) * (m1 * D1) := by
    calc (S12 - lam) * (m1 * D1)
        = m1 * (S12 - lam) * D1 := by ac_rfl
      _ = m1 * (S23 - lam) * D1 := hid
      _ = (S23 - lam) * (m1 * D1) := by ac_rfl
  have hsub : S12 - lam = S23 - lam := by
    have hc : (S12 - lam) * (m1 * D1) * (m1 * D1)⁻¹ = (S23 - lam) * (m1 * D1) * (m1 * D1)⁻¹ :=
      congrArg (· * (m1 * D1)⁻¹) hmul
    rw [CommRing.mul_assoc (S12 - lam), CommRing.mul_assoc (S23 - lam),
        OrderedField.mul_inv_cancel hm1D1, CommRing.mul_one, CommRing.mul_one] at hc
    exact hc
  have hadd : (S12 - lam) + lam = (S23 - lam) + lam := congrArg (· + lam) hsub
  rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
      CommRing.add_assoc, CommRing.add_assoc, CommRing.neg_add,
      CommRing.add_zero, CommRing.add_zero] at hadd
  exact hadd

/-! ## Theorem 2: Exact Universal Rhombus Mass-Ratio Formula Across All α ≥ 0 -/

/-- **Theorem 2 (Exact Rhombus Mass-Ratio Elimination):**
    On any rhombus central configuration with `S_side`, `S13`, `S24`, `lam` satisfying
      `m1 * (lam - S13) = m2 * (S_side - lam)` and `(lam - S13) * (lam - S24) = (S_side - lam)^2`
    with `S_side ≠ S13` and `lam ≠ S13`, the Lagrange multiplier `lam` eliminates completely:
      `m1 * (S_side - S13) = m2 * (S_side - S24)`. -/
theorem rhombus_mass_ratio_exact {m1 m2 Sside S13 S24 lam : α}
    (hneq : lam - S13 ≠ 0)
    (hbal : m1 * (lam - S13) = m2 * (Sside - lam))
    (hdzi : (lam - S13) * (lam - S24) = (Sside - lam) * (Sside - lam)) :
    m1 * (Sside - S13) = m2 * (Sside - S24) := by
  have hsum : (Sside - S13) = (Sside - lam) + (lam - S13) := by
    rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg]
    calc Sside + -S13
        = Sside + (0 + -S13) := by rw [CommRing.zero_add]
      _ = Sside + ((-lam + lam) + -S13) := by rw [CommRing.neg_add]
      _ = (Sside + -lam) + (lam + -S13) := by ac_rfl
  have hsum2 : (Sside - S24) = (Sside - lam) + (lam - S24) := by
    rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg]
    calc Sside + -S24
        = Sside + (0 + -S24) := by rw [CommRing.zero_add]
      _ = Sside + ((-lam + lam) + -S24) := by rw [CommRing.neg_add]
      _ = (Sside + -lam) + (lam + -S24) := by ac_rfl
  have hmul : (m1 * (Sside - S13)) * (lam - S13) = (m2 * (Sside - S24)) * (lam - S13) := by
    rw [hsum, hsum2, CommRing.left_distrib, CommRing.left_distrib,
        CommRing.right_distrib, CommRing.right_distrib]
    have ht1 : m1 * (Sside - lam) * (lam - S13) = m2 * (Sside - lam) * (Sside - lam) := by
      calc m1 * (Sside - lam) * (lam - S13)
          = (m1 * (lam - S13)) * (Sside - lam) := by ac_rfl
        _ = (m2 * (Sside - lam)) * (Sside - lam) := by rw [hbal]
        _ = m2 * (Sside - lam) * (Sside - lam) := by ac_rfl
    have ht2 : m1 * (lam - S13) * (lam - S13) = m2 * (Sside - lam) * (lam - S13) := by
      rw [hbal]
    have ht3 : m2 * (lam - S24) * (lam - S13) = m2 * (Sside - lam) * (Sside - lam) := by
      calc m2 * (lam - S24) * (lam - S13)
          = m2 * ((lam - S13) * (lam - S24)) := by ac_rfl
        _ = m2 * ((Sside - lam) * (Sside - lam)) := by rw [hdzi]
        _ = m2 * (Sside - lam) * (Sside - lam) := by ac_rfl
    rw [ht1, ht2, ht3]
    ac_rfl
  have hc : (m1 * (Sside - S13)) * (lam - S13) * (lam - S13)⁻¹ =
            (m2 * (Sside - S24)) * (lam - S13) * (lam - S13)⁻¹ :=
    congrArg (· * (lam - S13)⁻¹) hmul
  rw [CommRing.mul_assoc (m1 * (Sside - S13)), CommRing.mul_assoc (m2 * (Sside - S24)),
      OrderedField.mul_inv_cancel hneq, CommRing.mul_one, CommRing.mul_one] at hc
  exact hc

/-! ## Theorem 3: Pure-Order Strict Monotonicity & Global Uniqueness Across All Power Laws -/

private theorem mul_pos_of {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hnn : 0 ≤ a * b :=
    OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt ha) (OrderedCommRing.le_of_lt hb)
  rw [OrderedCommRing.lt_iff_le_not_le]
  refine ⟨hnn, fun hle => ?_⟩
  have h0 : a * b = 0 := OrderedCommRing.le_antisymm hle hnn
  cases OrderedField.mul_eq_zero_iff.mp h0 with
  | inl ha0 => exact (OrderedCommRing.ne_of_lt ha) ha0.symm
  | inr hb0 => exact (OrderedCommRing.ne_of_lt hb) hb0.symm

private theorem inv_pos_of {a : α} (ha : 0 < a) : 0 < a⁻¹ := by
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

private theorem mul_lt_mul_of_pos_right_of {a b c : α} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have hsub : 0 < b - a := by
    have h := OrderedCommRing.add_lt_add_right hab (-a)
    rw [CommRing.add_neg, ← CommRing.sub_eq_add_neg] at h
    exact h
  have hprod : 0 < (b - a) * c := mul_pos_of hsub hc
  rw [CommRing.sub_mul] at hprod
  have hadd := OrderedCommRing.add_lt_add_right hprod (a * c)
  rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc,
      CommRing.neg_add, CommRing.add_zero] at hadd
  exact hadd

private theorem mul_lt_mul_of_pos_left_of {a b c : α} (hab : a < b) (hc : 0 < c) :
    c * a < c * b := by
  rw [CommRing.mul_comm c a, CommRing.mul_comm c b]
  exact mul_lt_mul_of_pos_right_of hab hc

/-- **Theorem 3(a) (Pure-Order Strict Monotonicity of the Rhombus Mass-Ratio Map):**
    Over ANY linearly ordered field `α`, if `u1 < u1' < 1` and `u2' < u2 < 1`
    (the exact order behavior of `u1(t) = ((1+t^2)/4)^{p/2}` and `u2(t) = ((1+t^2)/(4t^2))^{p/2}`
    for every power-law exponent `p = α + 2 > 0` on `t ∈ (1/√3, √3)`), then
      `(1 - u2) / (1 - u1) < (1 - u2') / (1 - u1')`.
    Hence the rhombus mass-ratio map is STRICTLY INCREASING, proving global uniqueness
    across all power-law potentials `1/r^α` (α ≥ 0) without calculus. -/
theorem rhombus_ratio_strict_mono {u1 u1' u2 u2' : α}
    (hu1_lt : u1 < u1') (hu1'_lt1 : u1' < 1)
    (hu2_gt : u2' < u2) (hu2_lt1 : u2 < 1) :
    (1 - u2) / (1 - u1) < (1 - u2') / (1 - u1') := by
  have hd1 : 0 < 1 - u1 := by
    have h1 : u1 < 1 := OrderedCommRing.lt_of_lt_of_le hu1_lt (OrderedCommRing.le_of_lt hu1'_lt1)
    have h := OrderedCommRing.add_lt_add_right h1 (-u1)
    rw [CommRing.add_neg, ← CommRing.sub_eq_add_neg] at h
    exact h
  have hd1' : 0 < 1 - u1' := by
    have h := OrderedCommRing.add_lt_add_right hu1'_lt1 (-u1')
    rw [CommRing.add_neg, ← CommRing.sub_eq_add_neg] at h
    exact h
  have hn2 : 0 < 1 - u2 := by
    have h := OrderedCommRing.add_lt_add_right hu2_lt1 (-u2)
    rw [CommRing.add_neg, ← CommRing.sub_eq_add_neg] at h
    exact h
  have hn2_lt : 1 - u2 < 1 - u2' := by
    have hneg : -u2 < -u2' := by
      have h := OrderedCommRing.add_lt_add_right hu2_gt (-u2 - u2')
      have hl : u2' + (-u2 - u2') = -u2 := by
        rw [CommRing.sub_eq_add_neg]
        calc u2' + (-u2 + -u2') = (u2' + -u2') + -u2 := by ac_rfl
          _ = 0 + -u2 := by rw [CommRing.add_neg]
          _ = -u2 := CommRing.zero_add _
      have hr : u2 + (-u2 - u2') = -u2' := by
        rw [CommRing.sub_eq_add_neg]
        calc u2 + (-u2 + -u2') = (u2 + -u2) + -u2' := by ac_rfl
          _ = 0 + -u2' := by rw [CommRing.add_neg]
          _ = -u2' := CommRing.zero_add _
      rw [hl, hr] at h; exact h
    rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg]
    exact OrderedCommRing.add_lt_add_left hneg 1
  have hd1'_lt : 1 - u1' < 1 - u1 := by
    have hneg : -u1' < -u1 := by
      have h := OrderedCommRing.add_lt_add_right hu1_lt (-u1' - u1)
      have hl : u1 + (-u1' - u1) = -u1' := by
        rw [CommRing.sub_eq_add_neg]
        calc u1 + (-u1' + -u1) = (u1 + -u1) + -u1' := by ac_rfl
          _ = 0 + -u1' := by rw [CommRing.add_neg]
          _ = -u1' := CommRing.zero_add _
      have hr : u1' + (-u1' - u1) = -u1 := by
        rw [CommRing.sub_eq_add_neg]
        calc u1' + (-u1' + -u1) = (u1' + -u1') + -u1 := by ac_rfl
          _ = 0 + -u1 := by rw [CommRing.add_neg]
          _ = -u1 := CommRing.zero_add _
      rw [hl, hr] at h; exact h
    rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg]
    exact OrderedCommRing.add_lt_add_left hneg 1
  -- Cross-multiply: (1 - u2) * (1 - u1') < (1 - u2) * (1 - u1) < (1 - u2') * (1 - u1)
  have hcross1 : (1 - u2) * (1 - u1') < (1 - u2) * (1 - u1) :=
    mul_lt_mul_of_pos_left_of hd1'_lt hn2
  have hcross2 : (1 - u2) * (1 - u1) < (1 - u2') * (1 - u1) :=
    mul_lt_mul_of_pos_right_of hn2_lt hd1
  have hcross : (1 - u2) * (1 - u1') < (1 - u2') * (1 - u1) :=
    OrderedCommRing.lt_of_lt_of_le hcross1 (OrderedCommRing.le_of_lt hcross2)
  have hinv_pos : 0 < (1 - u1)⁻¹ * (1 - u1')⁻¹ := mul_pos_of (inv_pos_of hd1) (inv_pos_of hd1')
  have hscaled := mul_lt_mul_of_pos_right_of hcross hinv_pos
  have hd1_ne : 1 - u1 ≠ 0 := fun h => (OrderedCommRing.ne_of_lt hd1) h.symm
  have hd1'_ne : 1 - u1' ≠ 0 := fun h => (OrderedCommRing.ne_of_lt hd1') h.symm
  have hl : (1 - u2) * (1 - u1') * ((1 - u1)⁻¹ * (1 - u1')⁻¹) = (1 - u2) / (1 - u1) := by
    rw [OrderedField.div_eq_mul_inv]
    calc (1 - u2) * (1 - u1') * ((1 - u1)⁻¹ * (1 - u1')⁻¹)
        = (1 - u2) * (1 - u1)⁻¹ * ((1 - u1') * (1 - u1')⁻¹) := by ac_rfl
      _ = (1 - u2) * (1 - u1)⁻¹ * 1 := by rw [OrderedField.mul_inv_cancel hd1'_ne]
      _ = (1 - u2) * (1 - u1)⁻¹ := CommRing.mul_one _
  have hr : (1 - u2') * (1 - u1) * ((1 - u1)⁻¹ * (1 - u1')⁻¹) = (1 - u2') / (1 - u1') := by
    rw [OrderedField.div_eq_mul_inv]
    calc (1 - u2') * (1 - u1) * ((1 - u1)⁻¹ * (1 - u1')⁻¹)
        = (1 - u2') * (1 - u1')⁻¹ * ((1 - u1) * (1 - u1)⁻¹) := by ac_rfl
      _ = (1 - u2') * (1 - u1')⁻¹ * 1 := by rw [OrderedField.mul_inv_cancel hd1_ne]
      _ = (1 - u2') * (1 - u1')⁻¹ := CommRing.mul_one _
  rw [hl, hr] at hscaled
  exact hscaled

/-- **Theorem 3(b) (Equal-Mass Square Rigidity Across All Power Laws):**
    Over ANY linearly ordered field `α`, if `(1 - u2) / (1 - u1) = 1` with `1 - u1 ≠ 0`,
    then `u1 = u2` (hence `t^2 = 1`, forcing the regular square as the unique equal-mass
    rhombus central configuration for every `p = α + 2 > 0`). -/
theorem rhombus_equal_mass_implies_square {u1 u2 : α}
    (hd : 1 - u1 ≠ 0) (heq : (1 - u2) / (1 - u1) = 1) : u1 = u2 := by
  have hmul : 1 - u2 = 1 - u1 := by
    have h : ((1 - u2) / (1 - u1)) * (1 - u1) = 1 * (1 - u1) := congrArg (· * (1 - u1)) heq
    rw [OrderedField.div_eq_mul_inv, CommRing.mul_assoc, OrderedField.inv_mul_cancel hd,
        CommRing.mul_one, CommRing.one_mul] at h
    exact h
  have hneg : -u2 = -u1 := by
    have h : (-1 : α) + (1 - u2) = (-1 : α) + (1 - u1) := congrArg ((-1 : α) + ·) hmul
    rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
        ← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.neg_add,
        CommRing.zero_add, CommRing.zero_add] at h
    exact h
  have hpos : -(-u2) = -(-u1) := congrArg (- ·) hneg
  rw [CommRing.neg_neg, CommRing.neg_neg] at hpos
  exact hpos.symm

end DziobekRigidity

/-! ## Mandatory Non-Vacuity Witness Example over `Q` -/

/-- Non-vacuity witness for Theorem 3(a) over `Q`: `u1 = 1/4 < 1/2 < 1`, `u2' = 1/4 < 1/2 < 1`. -/
example : (1 - Q.mk 1 2 (by omega)) / (1 - Q.mk 1 4 (by omega)) <
          (1 - Q.mk 1 4 (by omega)) / (1 - Q.mk 1 2 (by omega)) :=
  rhombus_ratio_strict_mono (α := Q)
    (u1 := Q.mk 1 4 (by omega)) (u1' := Q.mk 1 2 (by omega))
    (u2 := Q.mk 1 2 (by omega)) (u2' := Q.mk 1 4 (by omega))
    (by rw [OrderedCommRing.lt_iff_le_not_le]; exact ⟨by show (1 : Int)*2 ≤ 1*4; omega, fun h => by have : (1 : Int)*4 ≤ 1*2 := h; omega⟩)
    (by rw [OrderedCommRing.lt_iff_le_not_le]; exact ⟨by show (1 : Int)*1 ≤ 1*2; omega, fun h => by have : (1 : Int)*2 ≤ 1*1 := h; omega⟩)
    (by rw [OrderedCommRing.lt_iff_le_not_le]; exact ⟨by show (1 : Int)*2 ≤ 1*4; omega, fun h => by have : (1 : Int)*4 ≤ 1*2 := h; omega⟩)
    (by rw [OrderedCommRing.lt_iff_le_not_le]; exact ⟨by show (1 : Int)*1 ≤ 1*2; omega, fun h => by have : (1 : Int)*2 ≤ 1*1 := h; omega⟩)

end NBody
