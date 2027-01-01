/-
  NBody/Dziobek.lean
  Paper 2, Theorem 1: Exact Dziobek–Laura–Andoyer Linear-λ Elimination
  and the 3×3 Dziobek–Albouy–Moeckel Compatibility Determinant.
  Holds over ANY CommRing / Field α (covering all power-law 1/r^α potentials
  and 2D logarithmic point vortices simultaneously).
-/
import NBody.Algebra

namespace NBody

/-! ## 1. Dziobek Equations & Three-Way Mutual-Product Invariant -/

section DziobekRing

variable {α : Type} [CommRing α]

/-- The 3×3 Dziobek–Albouy–Moeckel compatibility determinant
    `det [[1, s1, P1], [1, s2, P2], [1, s3, P3]] = (s2 - s1)*(P3 - P1) - (s3 - s1)*(P2 - P1)`. -/
def dziobekDet (s1 P1 s2 P2 s3 P3 : α) : α :=
  (s2 - s1) * (P3 - P1) - (s3 - s1) * (P2 - P1)

/-- Quadratic expansion identity: `(a - lam) * (b - lam) = lam^2 - (a + b) * lam + a * b`. -/
theorem pair_prod_expand (a b lam : α) :
    (a - lam) * (b - lam) = lam * lam - (a + b) * lam + a * b := by
  simp only [CommRing.sub_eq_add_neg, CommRing.left_distrib, CommRing.right_distrib,
             CommRing.mul_neg, CommRing.neg_mul, CommRing.neg_neg, CommRing.neg_add_rev]
  ac_rfl

/-- Difference of two opposite-pair products is LINEAR in `lam` (the `lam^2` terms cancel identically!). -/
theorem pair_prod_sub (a b c d lam : α) :
    (a - lam) * (b - lam) - (c - lam) * (d - lam) =
      ((c + d) - (a + b)) * lam + (a * b - c * d) := by
  rw [pair_prod_expand a b lam, pair_prod_expand c d lam, CommRing.sub_mul (c + d) (a + b) lam]
  simp only [CommRing.sub_eq_add_neg, CommRing.neg_add_rev, CommRing.neg_neg]
  calc lam * lam + -((a + b) * lam) + a * b +
        (-(lam * lam) + (c + d) * lam + -(c * d))
      = (lam * lam + -(lam * lam)) + ((c + d) * lam + -((a + b) * lam) + (a * b + -(c * d))) := by ac_rfl
    _ = (c + d) * lam + -((a + b) * lam) + (a * b + -(c * d)) := by rw [CommRing.add_neg, CommRing.zero_add]

/-- **Theorem 1(a) (Necessity of the 3×3 Compatibility Determinant):**
    If there exists `lam` such that all three opposite-edge products agree:
    `(S12 - lam)*(S34 - lam) = (S23 - lam)*(S41 - lam) = (S13 - lam)*(S24 - lam)`,
    then `dziobekDet (S12+S34) (S12*S34) (S23+S41) (S23*S41) (S13+S24) (S13*S24) = 0`. -/
theorem dziobek_compat_det_zero_of_exists_lam
    {S12 S23 S34 S41 S13 S24 lam : α}
    (h12 : (S12 - lam) * (S34 - lam) = (S23 - lam) * (S41 - lam))
    (h13 : (S12 - lam) * (S34 - lam) = (S13 - lam) * (S24 - lam)) :
    dziobekDet (S12 + S34) (S12 * S34) (S23 + S41) (S23 * S41) (S13 + S24) (S13 * S24) = 0 := by
  have eq12 : (S23 + S41 - (S12 + S34)) * lam = S23 * S41 - S12 * S34 := by
    have hsub : (S12 - lam) * (S34 - lam) - (S23 - lam) * (S41 - lam) = 0 := by
      rw [h12, CommRing.sub_self]
    rw [pair_prod_sub] at hsub
    have h := CommRing.neg_eq_of_add_eq_zero hsub
    have hneg : -(S12 * S34 - S23 * S41) = -(-((S23 + S41 - (S12 + S34)) * lam)) := congrArg (- ·) h
    rw [CommRing.neg_neg] at hneg
    rw [← hneg]
    simp only [CommRing.sub_eq_add_neg, CommRing.neg_add_rev, CommRing.neg_neg]
    ac_rfl
  have eq13 : (S13 + S24 - (S12 + S34)) * lam = S13 * S24 - S12 * S34 := by
    have hsub : (S12 - lam) * (S34 - lam) - (S13 - lam) * (S24 - lam) = 0 := by
      rw [h13, CommRing.sub_self]
    rw [pair_prod_sub] at hsub
    have h := CommRing.neg_eq_of_add_eq_zero hsub
    have hneg : -(S12 * S34 - S13 * S24) = -(-((S13 + S24 - (S12 + S34)) * lam)) := congrArg (- ·) h
    rw [CommRing.neg_neg] at hneg
    rw [← hneg]
    simp only [CommRing.sub_eq_add_neg, CommRing.neg_add_rev, CommRing.neg_neg]
    ac_rfl
  unfold dziobekDet
  rw [← eq12, ← eq13]
  have hcomm : (S23 + S41 - (S12 + S34)) * ((S13 + S24 - (S12 + S34)) * lam) =
               (S13 + S24 - (S12 + S34)) * ((S23 + S41 - (S12 + S34)) * lam) := by ac_rfl
  rw [hcomm, CommRing.sub_self]

end DziobekRing

/-! ## 2. Field-Level Dziobek Product Derivation & Rational `λ` Reconstruction -/

section DziobekField

variable {α : Type} [Field α]

/-- **Theorem 1(b) (Dziobek Equations Imply the Three-Way Product Invariant):**
    If nonzero masses/vorticities `m1, m2, m3, m4` satisfy `m_i * m_j * (S_{ij} - lam) = sigma * D_i * D_j`
    for all 6 pairs, then all three opposite-edge products `(S_{ij} - lam)*(S_{kl} - lam)` are equal. -/
theorem dziobek_product_invariants
    {m1 m2 m3 m4 D1 D2 D3 D4 S12 S23 S34 S41 S13 S24 lam sigma : α}
    (hm1 : m1 ≠ 0) (hm2 : m2 ≠ 0) (hm3 : m3 ≠ 0) (hm4 : m4 ≠ 0)
    (h12 : m1 * m2 * (S12 - lam) = sigma * D1 * D2)
    (h23 : m2 * m3 * (S23 - lam) = sigma * D2 * D3)
    (h34 : m3 * m4 * (S34 - lam) = sigma * D3 * D4)
    (h41 : m4 * m1 * (S41 - lam) = sigma * D4 * D1)
    (h13 : m1 * m3 * (S13 - lam) = sigma * D1 * D3)
    (h24 : m2 * m4 * (S24 - lam) = sigma * D2 * D4) :
    (S12 - lam) * (S34 - lam) = (S23 - lam) * (S41 - lam) ∧
    (S12 - lam) * (S34 - lam) = (S13 - lam) * (S24 - lam) := by
  have hm : m1 * m2 * m3 * m4 ≠ 0 := by
    intro h
    rcases Field.mul_eq_zero_iff.mp h with h123 | h4
    · rcases Field.mul_eq_zero_iff.mp h123 with h12' | h3
      · rcases Field.mul_eq_zero_iff.mp h12' with h1 | h2
        · exact hm1 h1
        · exact hm2 h2
      · exact hm3 h3
    · exact hm4 h4
  have cancel_m : ∀ x y : α, (m1 * m2 * m3 * m4) * x = (m1 * m2 * m3 * m4) * y → x = y := by
    intro x y h
    let M := m1 * m2 * m3 * m4
    have h1 : M⁻¹ * (M * x) = M⁻¹ * (M * y) := congrArg (M⁻¹ * ·) h
    rw [← CommRing.mul_assoc M⁻¹ M x, ← CommRing.mul_assoc M⁻¹ M y, Field.inv_mul_cancel hm,
        CommRing.one_mul, CommRing.one_mul] at h1
    exact h1
  constructor
  · apply cancel_m
    calc (m1 * m2 * m3 * m4) * ((S12 - lam) * (S34 - lam))
        = (m1 * m2 * (S12 - lam)) * (m3 * m4 * (S34 - lam)) := by ac_rfl
      _ = (sigma * D1 * D2) * (sigma * D3 * D4) := by rw [h12, h34]
      _ = (sigma * D2 * D3) * (sigma * D4 * D1) := by ac_rfl
      _ = (m2 * m3 * (S23 - lam)) * (m4 * m1 * (S41 - lam)) := by rw [← h23, ← h41]
      _ = (m1 * m2 * m3 * m4) * ((S23 - lam) * (S41 - lam)) := by ac_rfl
  · apply cancel_m
    calc (m1 * m2 * m3 * m4) * ((S12 - lam) * (S34 - lam))
        = (m1 * m2 * (S12 - lam)) * (m3 * m4 * (S34 - lam)) := by ac_rfl
      _ = (sigma * D1 * D2) * (sigma * D3 * D4) := by rw [h12, h34]
      _ = (sigma * D1 * D3) * (sigma * D2 * D4) := by ac_rfl
      _ = (m1 * m3 * (S13 - lam)) * (m2 * m4 * (S24 - lam)) := by rw [← h13, ← h24]
      _ = (m1 * m2 * m3 * m4) * ((S13 - lam) * (S24 - lam)) := by ac_rfl

/-- **Theorem 1(c) (Exact Rational Reconstruction of `λ` and Sufficiency of `dziobekDet = 0`):**
    Whenever `Σ2 - Σ1 ≠ 0` and `dziobekDet Σ1 P1 Σ2 P2 Σ3 P3 = 0`, the unique rational multiplier
    `lam = (P2 - P1) / (Σ2 - Σ1)` satisfies BOTH opposite-pair product equalities. -/
theorem dziobek_lambda_from_det
    {S12 S23 S34 S41 S13 S24 : α}
    (hne : (S23 + S41) - (S12 + S34) ≠ 0)
    (hdet : dziobekDet (S12 + S34) (S12 * S34) (S23 + S41) (S23 * S41) (S13 + S24) (S13 * S24) = 0) :
    let lam := (S23 * S41 - S12 * S34) / ((S23 + S41) - (S12 + S34))
    (S12 - lam) * (S34 - lam) = (S23 - lam) * (S41 - lam) ∧
    (S12 - lam) * (S34 - lam) = (S13 - lam) * (S24 - lam) := by
  intro lam
  have h12_sub : (S12 - lam) * (S34 - lam) - (S23 - lam) * (S41 - lam) = 0 := by
    rw [pair_prod_sub]
    have hmul : ((S23 + S41) - (S12 + S34)) * lam = S23 * S41 - S12 * S34 := by
      dsimp only [lam]
      rw [CommRing.mul_comm, Field.div_mul_cancel hne]
    rw [hmul]
    simp only [CommRing.sub_eq_add_neg]
    calc S23 * S41 + -(S12 * S34) + (S12 * S34 + -(S23 * S41))
        = (S23 * S41 + -(S23 * S41)) + (S12 * S34 + -(S12 * S34)) := by ac_rfl
      _ = 0 := by rw [CommRing.add_neg, CommRing.add_neg, CommRing.zero_add]
  have h12 : (S12 - lam) * (S34 - lam) = (S23 - lam) * (S41 - lam) := by
    have h := congrArg (· + (S23 - lam) * (S41 - lam)) h12_sub
    dsimp only at h
    rw [CommRing.sub_eq_add_neg, CommRing.add_assoc, CommRing.neg_add,
        CommRing.add_zero, CommRing.zero_add] at h
    exact h
  have hdet_eq : ((S23 + S41) - (S12 + S34)) * (S13 * S24 - S12 * S34) =
                 ((S13 + S24) - (S12 + S34)) * (S23 * S41 - S12 * S34) := by
    unfold dziobekDet at hdet
    have h := congrArg (· + ((S13 + S24) - (S12 + S34)) * (S23 * S41 - S12 * S34)) hdet
    dsimp only at h
    rw [CommRing.sub_eq_add_neg, CommRing.add_assoc, CommRing.neg_add,
        CommRing.add_zero, CommRing.zero_add] at h
    exact h
  have h13_mul : ((S13 + S24) - (S12 + S34)) * lam = S13 * S24 - S12 * S34 := by
    have hcancel : ∀ x y : α, ((S23 + S41) - (S12 + S34)) * x = ((S23 + S41) - (S12 + S34)) * y → x = y := by
      intro x y h
      have h1 : ((S23 + S41) - (S12 + S34))⁻¹ * (((S23 + S41) - (S12 + S34)) * x) =
                ((S23 + S41) - (S12 + S34))⁻¹ * (((S23 + S41) - (S12 + S34)) * y) :=
        congrArg (((S23 + S41) - (S12 + S34))⁻¹ * ·) h
      rw [← CommRing.mul_assoc, ← CommRing.mul_assoc, Field.inv_mul_cancel hne,
          CommRing.one_mul, CommRing.one_mul] at h1
      exact h1
    apply hcancel
    dsimp only [lam]
    calc ((S23 + S41) - (S12 + S34)) * (((S13 + S24) - (S12 + S34)) *
            ((S23 * S41 - S12 * S34) / ((S23 + S41) - (S12 + S34))))
        = ((S13 + S24) - (S12 + S34)) * (((S23 * S41 - S12 * S34) /
            ((S23 + S41) - (S12 + S34))) * ((S23 + S41) - (S12 + S34))) := by ac_rfl
      _ = ((S13 + S24) - (S12 + S34)) * (S23 * S41 - S12 * S34) := by rw [Field.div_mul_cancel hne]
      _ = ((S23 + S41) - (S12 + S34)) * (S13 * S24 - S12 * S34) := hdet_eq.symm
  have h13_sub : (S12 - lam) * (S34 - lam) - (S13 - lam) * (S24 - lam) = 0 := by
    rw [pair_prod_sub, h13_mul]
    simp only [CommRing.sub_eq_add_neg]
    calc S13 * S24 + -(S12 * S34) + (S12 * S34 + -(S13 * S24))
        = (S13 * S24 + -(S13 * S24)) + (S12 * S34 + -(S12 * S34)) := by ac_rfl
      _ = 0 := by rw [CommRing.add_neg, CommRing.add_neg, CommRing.zero_add]
  have h13 : (S12 - lam) * (S34 - lam) = (S13 - lam) * (S24 - lam) := by
    have h := congrArg (· + (S13 - lam) * (S24 - lam)) h13_sub
    dsimp only at h
    rw [CommRing.sub_eq_add_neg, CommRing.add_assoc, CommRing.neg_add,
        CommRing.add_zero, CommRing.zero_add] at h
    exact h
  exact ⟨h12, h13⟩

end DziobekField

/-! ## Mandatory Non-Vacuity Witness Example over `Q` -/

/-- Non-vacuity witness: On the `(x=1, y=2)` vortex rhombus (`S_side = 1/5`, `S13 = 1/4`, `S24 = 1/16`),
    the Dziobek compatibility determinant vanishes identically. -/
example :
    dziobekDet
      (Q.mk 1 5 + Q.mk 1 5) (Q.mk 1 5 * Q.mk 1 5)
      (Q.mk 1 5 + Q.mk 1 5) (Q.mk 1 5 * Q.mk 1 5)
      (Q.mk 1 4 + Q.mk 1 16) (Q.mk 1 4 * Q.mk 1 16) = 0 := by
  unfold dziobekDet
  rw [CommRing.sub_self, CommRing.zero_mul, CommRing.sub_self, CommRing.mul_zero, CommRing.sub_self]

end NBody
