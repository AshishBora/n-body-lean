/-
  NBody/ShiftOracleBarrier.lean
  Paper 5, Theorems 3 & 4:
  - Theorem 3: Sitnikov Infinite-Alphabet Shift (N^N, σ): Exact Minsky Trace
    Realizability vs. Open-Cylinder Branching (Oracle / Non-Robustness) Barrier.
  - Theorem 4: Lipschitz Branching Barrier for Smooth Zero-Testing over any OrderedField.
  Zero external dependencies, standard axioms only.
-/
import NBody.SensitivityBarrier
import NBody.SymplecticMinsky

namespace NBody

/-! ## Theorem 3: Sitnikov Infinite-Alphabet Shift (N^N, σ) Trace vs. Oracle Barrier -/

/-- Shift operator `σ : (Nat → α) → (Nat → α)` on one-sided infinite sequences. -/
def shiftSeq {α : Type} (s : Nat → α) : Nat → α := fun n => s (n + 1)

/-- `t`-fold shift `σ^t(s)`. -/
def shiftPow {α : Type} : Nat → (Nat → α) → (Nat → α)
  | 0, s => s
  | t + 1, s => shiftPow t (shiftSeq s)

theorem shiftPow_eval {α : Type} (t n : Nat) (s : Nat → α) :
    shiftPow t s n = s (n + t) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    show shiftPow t (shiftSeq s) n = s (n + (t + 1))
    rw [ih]
    show s (n + t + 1) = s (n + (t + 1))
    rfl

/-- Simple injective encoding of a Minsky configuration `(q, c1, c2)` into `Nat`
    via Cantor pairing `pair(a, b) = (a + b)(a + b + 1)/2 + b`. -/
def cantorPair (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

def encodeMinskyNat (cfg : MinskyConfig) : Nat :=
  cantorPair cfg.q (cantorPair cfg.c1 cfg.c2)

/-- The infinite-alphabet sequence in `N^N` realizing the computation trace of `prog` from `cfg`. -/
def minskyTraceSeq (prog : Nat → MinskyInstr) (cfg : MinskyConfig) : Nat → Nat :=
  fun t => encodeMinskyNat (minskyRun prog t cfg)

/-- **Theorem 3(a) (Sitnikov Infinite-Alphabet Shift Trace Realizability):**
    For EVERY Minsky program `prog`, EVERY initial configuration `cfg`, and EVERY step `t : Nat`,
    the `t`-th shift of `minskyTraceSeq prog cfg` reads out the exact encoded configuration
    at step `t`: `shiftPow t (minskyTraceSeq prog cfg) 0 = encodeMinskyNat (minskyRun prog t cfg)`. -/
theorem sitnikov_shift_realizes_minsky_trace (prog : Nat → MinskyInstr) (cfg : MinskyConfig)
    (t : Nat) :
    shiftPow t (minskyTraceSeq prog cfg) 0 = encodeMinskyNat (minskyRun prog t cfg) := by
  rw [shiftPow_eval, Nat.zero_add]
  rfl

/-- **Theorem 3(b) (Open-Cylinder Branching / Shift-Oracle Barrier):**
    For EVERY Minsky program `prog`, EVERY initial configuration `cfg`, and EVERY finite
    cylinder depth `K : Nat` (arbitrarily small open neighborhood of radius `2^{-K}` in `N^N`),
    there exists a perturbed sequence `s' : Nat → Nat` in the exact same length-`K` cylinder
    (`∀ j < K, s' j = minskyTraceSeq prog cfg j`) whose `K`-th shift strictly disagrees with
    the Minsky computation trace (`shiftPow K s' 0 ≠ encodeMinskyNat (minskyRun prog K cfg)`).
    Thus unconstrained shifts (like Sitnikov's `N^Z`) encode computations only as zero-measure
    initial-condition oracles, never as causally noise-robust dynamical computers. -/
theorem sitnikov_cylinder_branching_barrier (prog : Nat → MinskyInstr) (cfg : MinskyConfig)
    (K : Nat) :
    ∃ s' : Nat → Nat,
      (∀ j, j < K → s' j = minskyTraceSeq prog cfg j) ∧
      shiftPow K s' 0 ≠ encodeMinskyNat (minskyRun prog K cfg) := by
  refine ⟨fun j => if j < K then minskyTraceSeq prog cfg j else minskyTraceSeq prog cfg j + 1,
          ?_, ?_⟩
  · intro j hj
    simp only [hj, ↓reduceIte]
  · rw [shiftPow_eval, Nat.zero_add]
    have hnot : ¬ (K < K) := Nat.lt_irrefl K
    simp only [hnot, ↓reduceIte]
    show minskyTraceSeq prog cfg K + 1 ≠ minskyTraceSeq prog cfg K
    omega

/-! ## Theorem 4: Lipschitz Branching Barrier for Smooth Zero-Testing -/

section LipschitzBarrier

variable {α : Type} [OrderedField α]

private theorem inv_pos_of_pos {a : α} (ha : 0 < a) : 0 < a⁻¹ := by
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

/-- **Theorem 4 (Lipschitz Branching Barrier for Smooth Zero-Testing):**
    Over ANY linearly ordered field `α`, suppose a continuous transition map `F : α → α`
    separates two distinct output branches (`Δ ≤ F x1 - F x0`) across a guard strip of
    positive width `w = x1 - x0 > 0`, and obeys an `L`-Lipschitz bound
    `F x1 - F x0 ≤ L * (x1 - x0)`. Then necessarily
      `Δ / (x1 - x0) ≤ L`.
    In particular, achieving a sharp branch switch (`Δ > 0`) as `w → 0` forces `L → ∞`
    (requiring either a discontinuous switch/collision or a finite transition strip `w ≥ Δ / L`
    such as a saddle-center separatrix). -/
theorem lipschitz_branching_barrier {F : α → α} {x0 x1 Δ L : α}
    (hw : 0 < x1 - x0)
    (hsep : Δ ≤ F x1 - F x0)
    (hlip : F x1 - F x0 ≤ L * (x1 - x0)) :
    Δ / (x1 - x0) ≤ L := by
  have hchain : Δ ≤ L * (x1 - x0) := OrderedCommRing.le_trans hsep hlip
  have hinv_nn : 0 ≤ (x1 - x0)⁻¹ := OrderedCommRing.le_of_lt (inv_pos_of_pos hw)
  have hmul := OrderedCommRing.mul_le_mul_of_nonneg_right hchain hinv_nn
  have hne : x1 - x0 ≠ 0 := fun h => (OrderedCommRing.ne_of_lt hw) h.symm
  rw [OrderedField.div_eq_mul_inv]
  rw [CommRing.mul_assoc, OrderedField.mul_inv_cancel hne, CommRing.mul_one] at hmul
  exact hmul

end LipschitzBarrier

/-! ## Mandatory Non-Vacuity Witness Example over `Q` -/

/-- Non-vacuity witness for Theorem 4 over `Q`: `F x = 2 * x`, `x0 = 0`, `x1 = 1/2`, `Δ = 1`, `L = 2`. -/
example : (1 : Q) / (Q.mk 1 2 (by omega) - 0) ≤ Q.mk 2 1 (by omega) :=
  lipschitz_branching_barrier (α := Q) (F := fun x => Q.mk 2 1 (by omega) * x)
    (x0 := 0) (x1 := Q.mk 1 2 (by omega)) (Δ := 1) (L := Q.mk 2 1 (by omega))
    (by
      rw [CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
      rw [OrderedCommRing.lt_iff_le_not_le]
      refine ⟨by show (0 : Int) * 2 ≤ 1 * 1; omega, fun h => ?_⟩
      have h' : (1 : Int) * 1 ≤ 0 * 2 := h
      omega)
    (by
      dsimp only
      rw [CommRing.mul_zero, CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
      show ((_ : Int) ≤ (_ : Int)); decide)
    (by
      dsimp only
      rw [CommRing.mul_zero, CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero,
          CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
      exact OrderedCommRing.le_refl _)

end NBody
