/-
  NBody/Mat2.lean
  2x2 matrices over any CommRing α: multiplication, identity, trace, determinant,
  adjugate/inverse for SL₂, Frobenius norm squared, and basic algebraic identities.
-/
import NBody.Algebra

namespace NBody

/-- 2×2 matrix over `α`. -/
@[ext]
structure Mat2 (α : Type) where
  a : α
  b : α
  c : α
  d : α

namespace Mat2

section RingOps

variable {α : Type} [CommRing α]

def id : Mat2 α := ⟨1, 0, 0, 1⟩

def mul (M N : Mat2 α) : Mat2 α :=
  ⟨M.a * N.a + M.b * N.c,
   M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c,
   M.c * N.b + M.d * N.d⟩

instance : One (Mat2 α) := ⟨Mat2.id⟩
instance : Mul (Mat2 α) := ⟨Mat2.mul⟩

@[simp] theorem one_a : (1 : Mat2 α).a = 1 := rfl
@[simp] theorem one_b : (1 : Mat2 α).b = 0 := rfl
@[simp] theorem one_c : (1 : Mat2 α).c = 0 := rfl
@[simp] theorem one_d : (1 : Mat2 α).d = 1 := rfl

@[simp] theorem mul_a (M N : Mat2 α) : (M * N).a = M.a * N.a + M.b * N.c := rfl
@[simp] theorem mul_b (M N : Mat2 α) : (M * N).b = M.a * N.b + M.b * N.d := rfl
@[simp] theorem mul_c (M N : Mat2 α) : (M * N).c = M.c * N.a + M.d * N.c := rfl
@[simp] theorem mul_d (M N : Mat2 α) : (M * N).d = M.c * N.b + M.d * N.d := rfl

def tr (M : Mat2 α) : α := M.a + M.d

def det (M : Mat2 α) : α := M.a * M.d - M.b * M.c

/-- Adjugate (which equals the inverse whenever `det M = 1`). -/
def adj (M : Mat2 α) : Mat2 α := ⟨M.d, -M.b, -M.c, M.a⟩

/-- Squared Frobenius norm: `a^2 + b^2 + c^2 + d^2`. -/
def frobSq (M : Mat2 α) : α := M.a * M.a + M.b * M.b + M.c * M.c + M.d * M.d

/-- Upper parabolic shear `[[1, t], [0, 1]]`. -/
def shearU (t : α) : Mat2 α := ⟨1, t, 0, 1⟩

/-- Lower parabolic shear `[[1, 0], [-t, 1]]`. -/
def shearL (t : α) : Mat2 α := ⟨1, 0, -t, 1⟩

/-- Symmetric 5-step scattering-block Jacobian `M(u) = shearU(u) * shearL(u) = [[1 - u^2, u], [-u, 1]]`. -/
def blockJac (u : α) : Mat2 α := ⟨1 - u * u, u, -u, 1⟩

/-- Action of a 2×2 matrix on a column vector `(x, y)`. -/
def applyVec (M : Mat2 α) (v : α × α) : α × α :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

theorem one_mul (M : Mat2 α) : (1 : Mat2 α) * M = M := by
  ext <;> simp [CommRing.one_mul, CommRing.zero_mul, CommRing.add_zero, CommRing.zero_add]

theorem mul_one (M : Mat2 α) : M * (1 : Mat2 α) = M := by
  ext <;> simp [CommRing.mul_one, CommRing.mul_zero, CommRing.add_zero, CommRing.zero_add]

theorem mul_assoc (M N P : Mat2 α) : (M * N) * P = M * (N * P) := by
  ext <;>
  · simp only [mul_a, mul_b, mul_c, mul_d, CommRing.left_distrib, CommRing.right_distrib,
               CommRing.mul_assoc]
    rw [CommRing.add_assoc, CommRing.add_assoc]
    congr 1
    rw [← CommRing.add_assoc, CommRing.add_comm (_ * (N.c * _)), CommRing.add_assoc]

theorem det_one : det (1 : Mat2 α) = 1 := by
  simp [det, CommRing.one_mul, CommRing.zero_mul, CommRing.sub_eq_add_neg,
        CommRing.neg_zero, CommRing.add_zero]

theorem det_shearU (t : α) : det (shearU t) = 1 := by
  simp [det, shearU, CommRing.one_mul, CommRing.mul_zero, CommRing.sub_eq_add_neg,
        CommRing.neg_zero, CommRing.add_zero]

theorem det_shearL (t : α) : det (shearL t) = 1 := by
  simp [det, shearL, CommRing.one_mul, CommRing.zero_mul, CommRing.sub_eq_add_neg,
        CommRing.neg_zero, CommRing.add_zero]

theorem blockJac_eq_shearU_mul_shearL (u : α) :
    blockJac u = shearU u * shearL u := by
  ext
  · simp [blockJac, shearU, shearL, CommRing.one_mul, CommRing.mul_neg, CommRing.sub_eq_add_neg]
  · simp [blockJac, shearU, shearL, CommRing.mul_zero, CommRing.mul_one, CommRing.zero_add]
  · simp [blockJac, shearU, shearL, CommRing.zero_mul, CommRing.one_mul, CommRing.zero_add]
  · simp [blockJac, shearU, shearL, CommRing.zero_mul, CommRing.one_mul, CommRing.zero_add]

theorem det_blockJac (u : α) : det (blockJac u) = 1 := by
  simp only [det, blockJac, CommRing.mul_one, CommRing.mul_neg, CommRing.sub_eq_add_neg,
             CommRing.neg_neg]
  rw [CommRing.add_assoc, CommRing.neg_add, CommRing.add_zero]

theorem frobSq_adj (M : Mat2 α) : frobSq (adj M) = frobSq M := by
  simp only [frobSq, adj, CommRing.neg_mul_neg]
  rw [CommRing.add_comm (M.d * M.d + M.b * M.b + M.c * M.c) (M.a * M.a)]
  simp only [CommRing.add_assoc]
  congr 1
  rw [CommRing.add_comm (M.d * M.d) (M.b * M.b + M.c * M.c), CommRing.add_assoc]

theorem mul_adj_eq_id_of_det_one {M : Mat2 α} (h : det M = 1) : M * adj M = 1 := by
  ext
  · simp only [mul_a, one_a, adj, CommRing.mul_neg]
    rw [← CommRing.sub_eq_add_neg]
    exact h
  · simp only [mul_b, one_b, adj, CommRing.mul_neg]
    rw [CommRing.mul_comm M.b M.a, CommRing.neg_add]
  · simp only [mul_c, one_c, adj, CommRing.mul_neg]
    rw [CommRing.mul_comm M.d M.c, CommRing.add_neg]
  · simp only [mul_d, one_d, adj, CommRing.mul_neg]
    rw [CommRing.mul_comm M.c M.b, CommRing.mul_comm M.d M.a, CommRing.add_comm,
        ← CommRing.sub_eq_add_neg]
    exact h

theorem shearU_mul_shearU (s t : α) : shearU s * shearU t = shearU (s + t) := by
  ext
  · simp [shearU, CommRing.one_mul, CommRing.mul_zero, CommRing.add_zero]
  · simp [shearU, CommRing.one_mul, CommRing.mul_one, CommRing.add_comm]
  · simp [shearU, CommRing.zero_mul, CommRing.mul_zero, CommRing.add_zero]
  · simp [shearU, CommRing.zero_mul, CommRing.one_mul, CommRing.zero_add]

theorem shearL_mul_shearL (s t : α) : shearL s * shearL t = shearL (s + t) := by
  ext
  · simp [shearL, CommRing.one_mul, CommRing.zero_mul, CommRing.add_zero]
  · simp [shearL, CommRing.mul_zero, CommRing.zero_mul, CommRing.add_zero]
  · simp [shearL, CommRing.mul_one, CommRing.one_mul, CommRing.neg_add_rev]
  · simp [shearL, CommRing.mul_zero, CommRing.one_mul, CommRing.zero_add]

theorem applyVec_mul (M N : Mat2 α) (v : α × α) :
    applyVec (M * N) v = applyVec M (applyVec N v) := by
  simp only [applyVec, mul_a, mul_b, mul_c, mul_d, Prod.mk.injEq]
  constructor <;>
  · simp only [CommRing.left_distrib, CommRing.right_distrib, CommRing.mul_assoc]
    rw [CommRing.add_assoc, CommRing.add_assoc]
    congr 1
    rw [← CommRing.add_assoc, CommRing.add_comm (_ * (N.c * _)), CommRing.add_assoc]

end RingOps

end Mat2
end NBody
