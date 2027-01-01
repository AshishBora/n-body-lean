/-
  NBody/TraceParabolicity.lean
  Theorem 1 (Exact Trace-Parabolicity Law & Antisymmetry Characterization) and
  Theorem 2 (Universal Realization Across Power-Law, Logarithmic Point-Vortex,
  Curved Spherical S^2, Curved Hyperbolic H^2, and Rational Pythagorean Scattering Laws).
-/
import NBody.Mat2

namespace NBody

namespace CommRing

variable {α : Type} [CommRing α]

theorem add_cancel_neg_left (a b : α) : (-a) + (a + b) = b := by
  rw [← add_assoc, neg_add, zero_add]

theorem add_cancel_neg_right (a b : α) : (a + b) + (-b) = a := by
  rw [add_assoc, add_neg, add_zero]

theorem add_sub_cancel (a b : α) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_cancel_neg_right]

theorem sub_add_cancel (a b : α) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add, add_zero]

end CommRing

/-! ## 1. The 5-Step Symmetric Encounter Block & Antisymmetry Characterization -/

section BlockMap

variable {α : Type} [CommRing α]

/-- One symmetric 5-step encounter block for an arbitrary scattering deflection law `f : α → α`
    and evaluation radius `t : α`, with diagonal shifts `(s, s)`. -/
def blockMap (f : α → α) (t : α) (z : α × α) : α × α :=
  let s1 := 1 - t
  let s2 := (t + t) + f t - (1 + 1)
  let s3 := 1 - t
  let z1 := (z.1 + s1, z.2 + s1)
  let z2 := (z1.1, z1.2 + f z1.1)
  let z3 := (z2.1 + s2, z2.2 + s2)
  let z4 := (z3.1 - f z3.2, z3.2)
  (z4.1 + s3, z4.2 + s3)

/-- Total diagonal translation of a single 5-step block equals `f t`. -/
theorem blockMap_total_shift (f : α → α) (t : α) :
    (1 - t) + ((t + t) + f t - (1 + 1)) + (1 - t) = f t := by
  simp only [CommRing.sub_eq_add_neg, CommRing.neg_add_rev]
  calc (1 + -t) + (t + t + f t + (-1 + -1)) + (1 + -t)
      = ((1 + -1) + (1 + -1)) + ((t + -t) + (t + -t)) + f t := by ac_rfl
    _ = f t := by simp only [CommRing.add_neg, CommRing.zero_add]

/-- **Theorem 1(a) (Antisymmetry Characterization of the 5-Step Fixed Point):**
    For any odd scattering law (`f (-t) + f t = 0`), `blockMap f t` fixes `(-1, 1)`. -/
theorem blockMap_fixes_neg_one_one (f : α → α) (t : α) (hodd : f (-t) + f t = 0) :
    blockMap f t (-1, 1) = (-1, 1) := by
  dsimp only [blockMap]
  have h_x1 : (-1 : α) + (1 - t) = -t := by
    rw [CommRing.sub_eq_add_neg, ← CommRing.add_assoc, CommRing.neg_add, CommRing.zero_add]
  have h_y3 : ((1 : α) + (1 - t) + f (-1 + (1 - t))) + (t + t + f t - (1 + 1)) = t := by
    rw [h_x1]
    simp only [CommRing.sub_eq_add_neg]
    calc (1 + (1 + -t) + f (-t)) + (t + t + f t + -(1 + 1))
        = ((1 + 1) + -(1 + 1)) + (t + -t) + (f (-t) + f t) + t := by ac_rfl
      _ = t := by rw [CommRing.add_neg, CommRing.add_neg, hodd, CommRing.zero_add,
                      CommRing.zero_add, CommRing.zero_add]
  rw [h_y3, h_x1]
  simp only [Prod.mk.injEq, CommRing.sub_eq_add_neg, CommRing.neg_add_rev]
  constructor
  · calc -t + (t + t + f t + (-1 + -1)) + -f t + (1 + -t)
        = (t + -t) + (t + -t) + (f t + -f t) + (1 + -1) + -1 := by ac_rfl
      _ = -1 := by simp only [CommRing.add_neg, CommRing.zero_add]
  · calc t + (1 + -t)
        = (t + -t) + 1 := by ac_rfl
      _ = 1 := by rw [CommRing.add_neg, CommRing.zero_add]

end BlockMap

/-! ## 2. Exact Trace-Parabolicity Law -/

section TraceLaw

variable {α : Type} [CommRing α]

/-- **Theorem 1(b) (Exact Trace-Parabolicity Law):**
    Over ANY commutative ring `α`, the two-block Jacobian `M(u2) * M(u1)` satisfies
    `tr (M(u2) * M(u1)) = 2 + (u1 * u2)^2 - (u1 + u2)^2`. -/
theorem trace_twoBlock (u1 u2 : α) :
    Mat2.tr (Mat2.blockJac u2 * Mat2.blockJac u1) =
      (1 + 1) + (u1 * u2) * (u1 * u2) - (u1 + u2) * (u1 + u2) := by
  simp only [Mat2.tr, Mat2.mul_a, Mat2.mul_d, Mat2.blockJac]
  rw [CommRing.sub_mul, CommRing.one_mul, CommRing.mul_sub, CommRing.mul_one,
      CommRing.mul_neg, CommRing.neg_mul, CommRing.one_mul,
      CommRing.left_distrib, CommRing.right_distrib, CommRing.right_distrib]
  simp only [CommRing.sub_eq_add_neg, CommRing.neg_add_rev, CommRing.neg_neg]
  have h1 : (u2 * u2) * (u1 * u1) = (u1 * u2) * (u1 * u2) := by ac_rfl
  have h2 : u2 * u1 = u1 * u2 := by ac_rfl
  rw [h1, h2]
  ac_rfl

/-- Difference-of-squares factorization of `tr (M(u2) * M(u1)) - 2`. -/
theorem trace_twoBlock_sub_two (u1 u2 : α) :
    Mat2.tr (Mat2.blockJac u2 * Mat2.blockJac u1) - (1 + 1) =
      (u1 * u2 - (u1 + u2)) * (u1 * u2 + (u1 + u2)) := by
  rw [trace_twoBlock]
  have hrhs : (u1 * u2 - (u1 + u2)) * (u1 * u2 + (u1 + u2)) =
              (u1 * u2) * (u1 * u2) - (u1 + u2) * (u1 + u2) := by
    rw [CommRing.sub_mul, CommRing.left_distrib (u1 * u2), CommRing.left_distrib (u1 + u2)]
    simp only [CommRing.sub_eq_add_neg, CommRing.neg_add_rev]
    have h1 : (u1 + u2) * (u1 * u2) = (u1 * u2) * (u1 + u2) := by ac_rfl
    rw [h1]
    calc (u1 * u2) * (u1 * u2) + (u1 * u2) * (u1 + u2) +
          (-((u1 * u2) * (u1 + u2)) + -((u1 + u2) * (u1 + u2)))
        = ((u1 * u2) * (u1 + u2) + -((u1 * u2) * (u1 + u2))) +
          ((u1 * u2) * (u1 * u2) + -((u1 + u2) * (u1 + u2))) := by ac_rfl
      _ = (u1 * u2) * (u1 * u2) + -((u1 + u2) * (u1 + u2)) := by
          rw [CommRing.add_neg, CommRing.zero_add]
  rw [hrhs]
  simp only [CommRing.sub_eq_add_neg, CommRing.neg_add_rev]
  calc (1 + 1) + (u1 * u2) * (u1 * u2) + -((u1 + u2) * (u1 + u2)) + (-1 + -1)
      = ((1 + -1) + (1 + -1)) + ((u1 * u2) * (u1 * u2) + -((u1 + u2) * (u1 + u2))) := by ac_rfl
    _ = (u1 * u2) * (u1 * u2) + -((u1 + u2) * (u1 + u2)) := by
        simp only [CommRing.add_neg, CommRing.zero_add]

end TraceLaw

/-! ## 3. Exact Parabolic-Shear Conjugation in Eigenbasis `S_y = [[1, y], [y, 1]]` -/

section ShearConjugation

variable {α : Type} [Field α]

/-- Eigenbasis matrix `S_y = [[1, y], [y, 1]]`. -/
def eigenBasis (y : α) : Mat2 α := ⟨1, y, y, 1⟩

/-- Universal parabolic shear strength `c(y) = (y + 1)^3 * (y - 1) / y^2`. -/
def shearStrength (y : α) : α :=
  (y + 1) * (y + 1) * (y + 1) * (y - 1) / (y * y)

theorem det_eigenBasis (y : α) : Mat2.det (eigenBasis y) = 1 - y * y := by
  simp [Mat2.det, eigenBasis, CommRing.one_mul]

/-- Key algebraic identity: `(1 + y) * (1 + y⁻¹) = (1 + y) + (1 + y⁻¹)` for `y ≠ 0`. -/
theorem parabolic_pair_eq {y : α} (hy : y ≠ 0) :
    (1 + y) * (1 + y⁻¹) = (1 + y) + (1 + y⁻¹) := by
  rw [CommRing.left_distrib, CommRing.right_distrib, CommRing.right_distrib,
      CommRing.one_mul, CommRing.mul_one, CommRing.one_mul, Field.mul_inv_cancel hy]
  ac_rfl

/-- **Theorem 1(c) (Exact Upper-Shear Conjugation):**
    For `u1 = 1 + y`, `u2 = 1 + y⁻¹` (`y ≠ 0`),
    `(M(u2) * M(u1)) * S_y = S_y * shearU (c(y))`. -/
theorem twoBlock_conjugate_shearU {y : α} (hy : y ≠ 0) :
    (Mat2.blockJac (1 + y⁻¹) * Mat2.blockJac (1 + y)) * eigenBasis y =
      eigenBasis y * Mat2.shearU (shearStrength y) := by
  have hy2 : y * y ≠ 0 := fun h => by
    rcases Field.mul_eq_zero_iff.mp h with h0 | h0 <;> exact hy h0
  have cancel_y2 : ∀ a b : α, a * (y * y) = b * (y * y) → a = b := fun a b h => by
    have h1 : a * (y * y) * (y * y)⁻¹ = b * (y * y) * (y * y)⁻¹ := congrArg (· * (y * y)⁻¹) h
    rw [CommRing.mul_assoc a (y * y) (y * y)⁻¹, CommRing.mul_assoc b (y * y) (y * y)⁻¹,
        Field.mul_inv_cancel hy2, CommRing.mul_one, CommRing.mul_one] at h1
    exact h1
  have hu2y : (1 + y⁻¹) * y = 1 + y := by
    rw [CommRing.right_distrib, CommRing.one_mul, Field.inv_mul_cancel hy, CommRing.add_comm]
  have hprod : (1 + y⁻¹) * (1 + y) = (1 + y) + (1 + y⁻¹) := by
    rw [CommRing.mul_comm, parabolic_pair_eq hy]
  have hcol1_step1 : Mat2.applyVec (Mat2.blockJac (1 + y)) (1, y) = (-y, -1) := by
    simp only [Mat2.applyVec, Mat2.blockJac, Prod.mk.injEq]
    constructor
    · rw [CommRing.mul_one, CommRing.sub_eq_add_neg, CommRing.left_distrib, CommRing.mul_one,
          CommRing.neg_add_rev]
      calc 1 + (-(1 + y) + -((1 + y) * y)) + (1 + y) * y
          = 1 + -(1 + y) + (((1 + y) * y) + -((1 + y) * y)) := by ac_rfl
        _ = 1 + (-1 + -y) := by rw [CommRing.add_neg, CommRing.add_zero, CommRing.neg_add_rev]
        _ = -y := by rw [← CommRing.add_assoc, CommRing.add_neg, CommRing.zero_add]
    · rw [CommRing.mul_one, CommRing.one_mul, CommRing.neg_add_rev]
      calc -1 + -y + y = -1 + (y + -y) := by ac_rfl
        _ = -1 := by rw [CommRing.add_neg, CommRing.add_zero]
  have hcol1_step2 : Mat2.applyVec (Mat2.blockJac (1 + y⁻¹)) (-y, -1) = (1, y) := by
    simp only [Mat2.applyVec, Mat2.blockJac, Prod.mk.injEq]
    constructor
    · rw [CommRing.sub_mul, CommRing.one_mul, CommRing.mul_neg, CommRing.mul_neg,
          CommRing.mul_one, CommRing.mul_assoc, hu2y, hprod, CommRing.sub_eq_add_neg, CommRing.neg_neg]
      calc -y + ((1 + y) + (1 + y⁻¹)) + -(1 + y⁻¹)
          = (y + -y) + ((1 + y⁻¹) + -(1 + y⁻¹)) + 1 := by ac_rfl
        _ = 1 := by simp only [CommRing.add_neg, CommRing.zero_add]
    · rw [CommRing.neg_mul_neg, hu2y, CommRing.one_mul]
      calc 1 + y + -1 = (1 + -1) + y := by ac_rfl
        _ = y := by rw [CommRing.add_neg, CommRing.zero_add]
  have h_linearity : ∀ (M : Mat2 α) (s t : α) (v w : α × α),
      Mat2.applyVec M (s * v.1 + t * w.1, s * v.2 + t * w.2) =
      (s * (Mat2.applyVec M v).1 + t * (Mat2.applyVec M w).1,
       s * (Mat2.applyVec M v).2 + t * (Mat2.applyVec M w).2) := by
    intro M s t v w
    simp only [Mat2.applyVec, Prod.mk.injEq, CommRing.left_distrib]
    constructor <;> ac_rfl
  have h01 : Mat2.applyVec (Mat2.blockJac (1 + y⁻¹)) (Mat2.applyVec (Mat2.blockJac (1 + y)) (0, 1)) =
             (-((1 + y⁻¹) * (1 + y⁻¹)), 1 - ((1 + y⁻¹) * (1 + y⁻¹)) * y) := by
    have s1 : Mat2.applyVec (Mat2.blockJac (1 + y)) (0, 1) = (1 + y, 1) := by
      simp [Mat2.applyVec, Mat2.blockJac, CommRing.mul_zero, CommRing.mul_one, CommRing.zero_add]
    rw [s1]
    simp only [Mat2.applyVec, Mat2.blockJac, Prod.mk.injEq]
    constructor
    · rw [CommRing.sub_mul, CommRing.one_mul, CommRing.mul_one, CommRing.mul_assoc, hprod,
          CommRing.left_distrib, CommRing.sub_eq_add_neg, CommRing.neg_add_rev]
      calc 1 + y + (-((1 + y⁻¹) * (1 + y)) + -((1 + y⁻¹) * (1 + y⁻¹))) + (1 + y⁻¹)
          = ((1 + y) + (1 + y⁻¹) + -((1 + y⁻¹) * (1 + y))) + -((1 + y⁻¹) * (1 + y⁻¹)) := by ac_rfl
        _ = -((1 + y⁻¹) * (1 + y⁻¹)) := by rw [← hprod, CommRing.add_neg, CommRing.zero_add]
    · rw [CommRing.neg_mul, CommRing.one_mul, CommRing.mul_assoc, hu2y,
          CommRing.add_comm, CommRing.sub_eq_add_neg]
  have hdecomp : (y, (1 : α)) = (y * 1 + (1 - y * y) * 0, y * y + (1 - y * y) * 1) := by
    simp only [Prod.mk.injEq, CommRing.mul_one, CommRing.mul_zero, CommRing.add_zero]
    exact ⟨trivial, by rw [CommRing.add_comm, CommRing.sub_add_cancel]⟩
  have hc_eq : (1 - y * y) * (-((1 + y⁻¹) * (1 + y⁻¹))) = shearStrength y := by
    apply cancel_y2
    simp only [shearStrength]
    rw [Field.div_mul_cancel hy2]
    have hdiff : y * y - 1 = (y + 1) * (y - 1) := by
      rw [CommRing.sub_eq_add_neg (y * y), CommRing.sub_eq_add_neg y,
          CommRing.left_distrib, CommRing.right_distrib, CommRing.right_distrib,
          CommRing.mul_neg, CommRing.mul_one, CommRing.one_mul, CommRing.one_mul]
      calc y * y + -1 = y * y + (y + -y) + -1 := by rw [CommRing.add_neg, CommRing.add_zero]
        _ = (y * y + y) + (-y + -1) := by ac_rfl
    have hneg_sub : -(1 - y * y) = y * y - 1 := by
      simp only [CommRing.sub_eq_add_neg, CommRing.neg_add_rev, CommRing.neg_neg]
      ac_rfl
    calc (1 - y * y) * -((1 + y⁻¹) * (1 + y⁻¹)) * (y * y)
        = -(1 - y * y) * (((1 + y⁻¹) * y) * ((1 + y⁻¹) * y)) := by
          rw [CommRing.mul_neg, CommRing.neg_mul, CommRing.neg_mul]
          congr 1; ac_rfl
      _ = (y * y - 1) * ((1 + y) * (1 + y)) := by rw [hneg_sub, hu2y]
      _ = ((y + 1) * (y - 1)) * ((y + 1) * (y + 1)) := by rw [hdiff, CommRing.add_comm 1 y]
      _ = (y + 1) * (y + 1) * (y + 1) * (y - 1) := by ac_rfl
  have hcol1 : Mat2.applyVec (Mat2.blockJac (1 + y⁻¹) * Mat2.blockJac (1 + y)) (1, y) = (1, y) := by
    rw [Mat2.applyVec_mul, hcol1_step1, hcol1_step2]
  have hcol2 : Mat2.applyVec (Mat2.blockJac (1 + y⁻¹) * Mat2.blockJac (1 + y)) (y, 1) =
               (y + shearStrength y, 1 + y * shearStrength y) := by
    rw [hdecomp, h_linearity (Mat2.blockJac (1 + y⁻¹) * Mat2.blockJac (1 + y)) y (1 - y * y) (1, y) (0, 1)]
    rw [hcol1, Mat2.applyVec_mul, h01]
    simp only [Prod.mk.injEq, CommRing.mul_one]
    constructor
    · rw [hc_eq]
    · rw [CommRing.mul_sub, CommRing.mul_one, CommRing.sub_eq_add_neg]
      have hterm : -((1 - y * y) * ((1 + y⁻¹) * (1 + y⁻¹) * y)) = y * shearStrength y := by
        rw [← hc_eq, CommRing.mul_neg, CommRing.mul_neg]
        congr 1; ac_rfl
      rw [hterm]
      calc y * y + (1 - y * y + y * shearStrength y)
          = ((1 - y * y) + y * y) + y * shearStrength y := by ac_rfl
        _ = 1 + y * shearStrength y := by rw [CommRing.sub_add_cancel]
  ext
  · have h := congrArg Prod.fst hcol1
    simp only [Mat2.applyVec, Mat2.mul_a, eigenBasis, Mat2.shearU,
               CommRing.mul_one, CommRing.mul_zero, CommRing.add_zero] at h ⊢
    exact h
  · have h := congrArg Prod.fst hcol2
    simp only [Mat2.applyVec, Mat2.mul_b, eigenBasis, Mat2.shearU,
               CommRing.mul_one, CommRing.one_mul] at h ⊢
    rw [CommRing.add_comm (shearStrength y) y]
    exact h
  · have h := congrArg Prod.snd hcol1
    simp only [Mat2.applyVec, Mat2.mul_c, eigenBasis, Mat2.shearU,
               CommRing.mul_one, CommRing.mul_zero, CommRing.add_zero] at h ⊢
    exact h
  · have h := congrArg Prod.snd hcol2
    simp only [Mat2.applyVec, Mat2.mul_d, eigenBasis, Mat2.shearU,
               CommRing.mul_one] at h ⊢
    rw [CommRing.add_comm (y * shearStrength y) 1]
    exact h

/-- **Theorem 1(d) (Exact Lower-Shear Conjugation):**
    Swapping the block order `M(1+y) * M(1+y⁻¹)` conjugates in the SAME eigenbasis `S_y`
    to the exact lower parabolic shear `shearL (c(y))`. -/
theorem twoBlock_conjugate_shearL {y : α} (hy : y ≠ 0) :
    (Mat2.blockJac (1 + y) * Mat2.blockJac (1 + y⁻¹)) * eigenBasis y =
      eigenBasis y * Mat2.shearL (shearStrength y) := by
  have hyinv : y⁻¹ ≠ 0 := fun h => by
    have h1 := Field.mul_inv_cancel hy
    rw [h, CommRing.mul_zero] at h1
    exact Field.zero_ne_one h1
  have hinv_inv : (y⁻¹)⁻¹ = y := by
    have h1 := Field.mul_inv_cancel hyinv
    have h2 : y * (y⁻¹ * (y⁻¹)⁻¹) = y * 1 := congrArg (y * ·) h1
    rw [← CommRing.mul_assoc, Field.mul_inv_cancel hy, CommRing.one_mul, CommRing.mul_one] at h2
    exact h2
  have hc_inv : shearStrength (y⁻¹) = -shearStrength y := by
    simp only [shearStrength]
    have hy2 : y * y ≠ 0 := fun h => by
      rcases Field.mul_eq_zero_iff.mp h with h0 | h0 <;> exact hy h0
    have hyinv2 : y⁻¹ * y⁻¹ ≠ 0 := fun h => by
      rcases Field.mul_eq_zero_iff.mp h with h0 | h0 <;> exact hyinv h0
    have h_inv_mul : (y⁻¹ * y⁻¹) * (y * y) = 1 := by
      calc (y⁻¹ * y⁻¹) * (y * y) = (y⁻¹ * y) * (y⁻¹ * y) := by ac_rfl
        _ = 1 := by rw [Field.inv_mul_cancel hy, CommRing.one_mul]
    have h_u1 : (y⁻¹ + 1) * y = y + 1 := by
      rw [CommRing.right_distrib, Field.inv_mul_cancel hy, CommRing.one_mul, CommRing.add_comm]
    have h_u2 : (y⁻¹ - 1) * y = -(y - 1) := by
      rw [CommRing.sub_mul, Field.inv_mul_cancel hy, CommRing.one_mul,
          CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.neg_add_rev,
          CommRing.neg_neg, CommRing.add_comm]
    have hcancel : ∀ a b : α, a * (y * y) = b * (y * y) → a = b := fun a b h => by
      have h1 : a * (y * y) * (y * y)⁻¹ = b * (y * y) * (y * y)⁻¹ := congrArg (· * (y * y)⁻¹) h
      rw [CommRing.mul_assoc a (y * y) (y * y)⁻¹, CommRing.mul_assoc b (y * y) (y * y)⁻¹,
          Field.mul_inv_cancel hy2, CommRing.mul_one, CommRing.mul_one] at h1
      exact h1
    apply hcancel
    rw [CommRing.neg_mul, Field.div_mul_cancel hy2]
    have hdiv : ∀ z : α, z / (y⁻¹ * y⁻¹) = z * (y * y) := fun z => by
      rw [Field.div_eq_mul_inv]
      congr 1
      have h1 := Field.mul_inv_cancel hyinv2
      have h2 : (y * y) * (y⁻¹ * y⁻¹ * (y⁻¹ * y⁻¹)⁻¹) = (y * y) * 1 := congrArg ((y * y) * ·) h1
      rw [← CommRing.mul_assoc, CommRing.mul_comm (y * y) (y⁻¹ * y⁻¹), h_inv_mul,
          CommRing.one_mul, CommRing.mul_one] at h2
      exact h2
    rw [hdiv]
    calc (y⁻¹ + 1) * (y⁻¹ + 1) * (y⁻¹ + 1) * (y⁻¹ - 1) * (y * y) * (y * y)
        = ((y⁻¹ + 1) * y) * ((y⁻¹ + 1) * y) * ((y⁻¹ + 1) * y) * ((y⁻¹ - 1) * y) := by ac_rfl
      _ = (y + 1) * (y + 1) * (y + 1) * -(y - 1) := by rw [h_u1, h_u2]
      _ = -((y + 1) * (y + 1) * (y + 1) * (y - 1)) := by rw [CommRing.mul_neg]
  have hU := twoBlock_conjugate_shearU hyinv
  rw [hinv_inv, hc_inv] at hU
  let R : Mat2 α := ⟨0, y, y, 0⟩
  have hSR : eigenBasis y⁻¹ * R = eigenBasis y := by
    ext
    · simp [eigenBasis, R, CommRing.mul_zero, CommRing.zero_add, Field.inv_mul_cancel hy]
    · simp [eigenBasis, R, CommRing.one_mul, CommRing.mul_zero, CommRing.add_zero]
    · simp [eigenBasis, R, CommRing.mul_zero, CommRing.one_mul, CommRing.zero_add]
    · simp [eigenBasis, R, CommRing.mul_zero, CommRing.add_zero, Field.inv_mul_cancel hy]
  have hUR : Mat2.shearU (-shearStrength y) * R = R * Mat2.shearL (shearStrength y) := by
    ext
    · simp [Mat2.shearU, Mat2.shearL, R, CommRing.mul_neg, CommRing.mul_comm]
    · simp [Mat2.shearU, Mat2.shearL, R, CommRing.one_mul, CommRing.mul_one,
            CommRing.mul_zero, CommRing.add_zero, CommRing.zero_add]
    · simp [Mat2.shearU, Mat2.shearL, R, CommRing.zero_mul, CommRing.one_mul,
            CommRing.mul_one, CommRing.mul_zero, CommRing.add_zero, CommRing.zero_add]
    · simp [Mat2.shearU, Mat2.shearL, R, CommRing.zero_mul, CommRing.mul_zero, CommRing.add_zero]
  calc (Mat2.blockJac (1 + y) * Mat2.blockJac (1 + y⁻¹)) * eigenBasis y
      = (Mat2.blockJac (1 + y) * Mat2.blockJac (1 + y⁻¹)) * (eigenBasis y⁻¹ * R) := by rw [hSR]
    _ = ((Mat2.blockJac (1 + y) * Mat2.blockJac (1 + y⁻¹)) * eigenBasis y⁻¹) * R := by rw [← Mat2.mul_assoc]
    _ = (eigenBasis y⁻¹ * Mat2.shearU (-shearStrength y)) * R := by rw [hU]
    _ = eigenBasis y⁻¹ * (Mat2.shearU (-shearStrength y) * R) := by rw [Mat2.mul_assoc]
    _ = eigenBasis y⁻¹ * (R * Mat2.shearL (shearStrength y)) := by rw [hUR]
    _ = (eigenBasis y⁻¹ * R) * Mat2.shearL (shearStrength y) := by rw [Mat2.mul_assoc]
    _ = eigenBasis y * Mat2.shearL (shearStrength y) := by rw [hSR]

end ShearConjugation

/-! ## 4. Theorem 2: Universal Realization Across All Four Physical Regimes -/

section UniversalRealizations

variable {α : Type} [Field α]

/-- **Theorem 2(i) (Power-Law `1/r^α` Realization):**
    If `t1_pow + t2_pow = α_exp` (with all three nonzero), then `u1 = α_exp / t1_pow` and
    `u2 = α_exp / t2_pow` satisfy the exact parabolicity law `u1 * u2 = u1 + u2`. -/
theorem powerLaw_parabolic {aExp t1p t2p : α}
    (h1 : t1p ≠ 0) (h2 : t2p ≠ 0) (hsum : t1p + t2p = aExp) :
    (aExp / t1p) * (aExp / t2p) = (aExp / t1p) + (aExp / t2p) := by
  have h12 : t1p * t2p ≠ 0 := fun h => by
    rcases Field.mul_eq_zero_iff.mp h with h0 | h0
    · exact h1 h0
    · exact h2 h0
  have hcancel : ∀ x y : α, x * (t1p * t2p) = y * (t1p * t2p) → x = y := fun x y h => by
    have h' : x * (t1p * t2p) * (t1p * t2p)⁻¹ = y * (t1p * t2p) * (t1p * t2p)⁻¹ :=
      congrArg (· * (t1p * t2p)⁻¹) h
    rw [CommRing.mul_assoc x (t1p * t2p) (t1p * t2p)⁻¹,
        CommRing.mul_assoc y (t1p * t2p) (t1p * t2p)⁻¹,
        Field.mul_inv_cancel h12, CommRing.mul_one, CommRing.mul_one] at h'
    exact h'
  apply hcancel
  rw [CommRing.right_distrib]
  have eL : (aExp / t1p) * (aExp / t2p) * (t1p * t2p) = aExp * aExp := by
    calc (aExp / t1p) * (aExp / t2p) * (t1p * t2p)
        = ((aExp / t1p) * t1p) * ((aExp / t2p) * t2p) := by ac_rfl
      _ = aExp * aExp := by rw [Field.div_mul_cancel h1, Field.div_mul_cancel h2]
  have eR1 : (aExp / t1p) * (t1p * t2p) = aExp * t2p := by
    rw [← CommRing.mul_assoc, Field.div_mul_cancel h1]
  have eR2 : (aExp / t2p) * (t1p * t2p) = aExp * t1p := by
    rw [CommRing.mul_comm t1p t2p, ← CommRing.mul_assoc, Field.div_mul_cancel h2]
  rw [eL, eR1, eR2, ← CommRing.left_distrib, CommRing.add_comm t2p t1p, hsum]

/-- **Theorem 2(ii) (Logarithmic Point-Vortex Realization):**
    For any `q ≠ 0, 1 - q ≠ 0`, `u1 = q⁻¹` and `u2 = (1 - q)⁻¹` satisfy `u1 * u2 = u1 + u2`. -/
theorem vortex_parabolic {q : α} (hq : q ≠ 0) (hq1 : 1 - q ≠ 0) :
    (1 / q) * (1 / (1 - q)) = (1 / q) + (1 / (1 - q)) :=
  powerLaw_parabolic (aExp := 1) (t1p := q) (t2p := 1 - q) hq hq1
    (by rw [CommRing.add_comm, CommRing.sub_add_cancel])

/-- **Theorem 2(iii) (Curved Spherical `S^2` / Hyperbolic `H^2` / Pythagorean Realization):**
    Whenever `s1^2 + s2^2 = 1` (`s1, s2 ≠ 0`), `u1 = 1 / s1^2` and `u2 = 1 / s2^2`
    satisfy `u1 * u2 = u1 + u2`. -/
theorem unit_circle_parabolic {s1 s2 : α}
    (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (hsum : s1 * s1 + s2 * s2 = 1) :
    (1 / (s1 * s1)) * (1 / (s2 * s2)) = (1 / (s1 * s1)) + (1 / (s2 * s2)) :=
  powerLaw_parabolic (aExp := 1) (t1p := s1 * s1) (t2p := s2 * s2)
    (fun h => by rcases Field.mul_eq_zero_iff.mp h with h0 | h0 <;> exact h1 h0)
    (fun h => by rcases Field.mul_eq_zero_iff.mp h with h0 | h0 <;> exact h2 h0)
    hsum

end UniversalRealizations

/-! ## 5. Mandatory Non-Vacuity Witness Examples over `Q` -/

/-- Non-vacuity witness: Rational Pythagorean Newtonian realization `(3/5, 4/5)` gives `y = 16/9`
    and exact shear strength `c(16/9) = 109375 / 20736`. -/
example : shearStrength (Q.mk 16 9) = Q.mk 109375 20736 := by
  unfold shearStrength
  apply Quotient.sound
  show ((_ : Int) = (_ : Int))
  decide

/-- Non-vacuity witness: Rational point-vortex realization `q = 1/3` gives `y = 2`
    and exact shear strength `c(2) = 27 / 4`. -/
example : shearStrength (Q.mk 2 1) = Q.mk 27 4 := by
  unfold shearStrength
  apply Quotient.sound
  show ((_ : Int) = (_ : Int))
  decide

end NBody
