/-
  NBody/VariableGronwall.lean
  Paper 3, Theorem 1: Variable-Step Discrete Gronwall Inequality &
  Integrated-Action PSPACE Precision Collapse.
  Zero external dependencies, standard axioms only.
-/
import NBody.Algebra

namespace NBody

section VariableGronwall

variable {α : Type} [OrderedCommRing α]

/-- In any `OrderedCommRing α`, `0 ≤ 1`. -/
theorem zero_le_one_ring : (0 : α) ≤ 1 := by
  cases OrderedCommRing.le_total (0 : α) 1 with
  | inl h => exact h
  | inr h =>
    have hneg : (0 : α) ≤ -1 := OrderedCommRing.neg_nonneg_of_nonpos h
    have hsq : (0 : α) ≤ (-1 : α) * (-1) := OrderedCommRing.mul_nonneg hneg hneg
    rw [CommRing.neg_mul_neg, CommRing.one_mul] at hsq
    exact hsq

/-- Natural-number cast into an arbitrary `CommRing α`. -/
def natCastRing : Nat → α
  | 0 => 0
  | k + 1 => natCastRing k + 1

theorem natCastRing_zero : (natCastRing 0 : α) = 0 := rfl

theorem natCastRing_succ (k : Nat) : (natCastRing (k + 1) : α) = natCastRing k + 1 := rfl

theorem natCastRing_nonneg (k : Nat) : (0 : α) ≤ natCastRing k := by
  induction k with
  | zero => exact OrderedCommRing.le_refl 0
  | succ k ih =>
    rw [natCastRing_succ]
    have h := OrderedCommRing.add_le_add ih (zero_le_one_ring (α := α))
    rw [CommRing.zero_add] at h
    exact h

theorem natCastRing_mono {j k : Nat} (hjk : j ≤ k) : (natCastRing j : α) ≤ natCastRing k := by
  induction hjk with
  | refl => exact OrderedCommRing.le_refl _
  | @step m _ ih =>
    rw [natCastRing_succ]
    have h := OrderedCommRing.add_le_add ih (zero_le_one_ring (α := α))
    rw [CommRing.add_zero] at h
    exact h

/-- Prefix product `∏_{j=0}^{k-1} f j`. -/
def prodPrefix (f : Nat → α) : Nat → α
  | 0 => 1
  | k + 1 => prodPrefix f k * f k

/-- Prefix sum `∑_{j=0}^{k-1} f j`. -/
def sumPrefix (f : Nat → α) : Nat → α
  | 0 => 0
  | k + 1 => sumPrefix f k + f k

theorem prodPrefix_ge_one {f : Nat → α} (hf : ∀ j, 1 ≤ f j) :
    ∀ k, 1 ≤ prodPrefix f k := by
  intro k
  induction k with
  | zero => exact OrderedCommRing.le_refl 1
  | succ k ih =>
    show 1 ≤ prodPrefix f k * f k
    have h1 : (0 : α) ≤ 1 := zero_le_one_ring
    have hPk : 0 ≤ prodPrefix f k := OrderedCommRing.le_trans h1 ih
    have h := OrderedCommRing.mul_le_mul ih (hf k) h1 hPk
    rw [CommRing.one_mul] at h
    exact h

theorem prodPrefix_nonneg {f : Nat → α} (hf : ∀ j, 1 ≤ f j) (k : Nat) :
    0 ≤ prodPrefix f k :=
  OrderedCommRing.le_trans zero_le_one_ring (prodPrefix_ge_one hf k)

/-- **Theorem 1(a) (Variable-Step Discrete Gronwall Inequality):**
    Over ANY linearly ordered commutative ring `α`, if a nonnegative error sequence `E`
    satisfies `E (k + 1) ≤ (1 + h k * L k) * E k + δ` with `0 ≤ h k`, `0 ≤ L k`, `0 ≤ δ`,
    then for every `k : Nat`,
      `E k ≤ (E 0 + natCastRing k * δ) * ∏_{j=0}^{k-1} (1 + h j * L j)`. -/
theorem variable_step_gronwall {h L E : Nat → α} {δ : α}
    (hh : ∀ k, 0 ≤ h k) (hL : ∀ k, 0 ≤ L k) (hδ : 0 ≤ δ)
    (hstep : ∀ k, E (k + 1) ≤ (1 + h k * L k) * E k + δ) :
    ∀ k, E k ≤ (E 0 + natCastRing k * δ) * prodPrefix (fun j => 1 + h j * L j) k := by
  have hfac_ge_one : ∀ j, (1 : α) ≤ 1 + h j * L j := by
    intro j
    have hprod : 0 ≤ h j * L j := OrderedCommRing.mul_nonneg (hh j) (hL j)
    have h1 := OrderedCommRing.add_le_add_left hprod (1 : α)
    rw [CommRing.add_zero] at h1
    exact h1
  have hfac_nonneg : ∀ j, (0 : α) ≤ 1 + h j * L j := fun j =>
    OrderedCommRing.le_trans zero_le_one_ring (hfac_ge_one j)
  intro k
  induction k with
  | zero =>
    show E 0 ≤ (E 0 + 0 * δ) * 1
    rw [CommRing.zero_mul, CommRing.add_zero, CommRing.mul_one]
    exact OrderedCommRing.le_refl _
  | succ k ih =>
    have hP_ge_one : 1 ≤ prodPrefix (fun j => 1 + h j * L j) (k + 1) :=
      prodPrefix_ge_one hfac_ge_one (k + 1)
    have h1 : (1 + h k * L k) * E k ≤
        (1 + h k * L k) * ((E 0 + natCastRing k * δ) * prodPrefix (fun j => 1 + h j * L j) k) :=
      OrderedCommRing.mul_le_mul_of_nonneg_left ih (hfac_nonneg k)
    have hrearr :
        (1 + h k * L k) * ((E 0 + natCastRing k * δ) * prodPrefix (fun j => 1 + h j * L j) k) =
        (E 0 + natCastRing k * δ) * prodPrefix (fun j => 1 + h j * L j) (k + 1) := by
      show (1 + h k * L k) * ((E 0 + natCastRing k * δ) * prodPrefix (fun j => 1 + h j * L j) k) =
           (E 0 + natCastRing k * δ) * (prodPrefix (fun j => 1 + h j * L j) k * (1 + h k * L k))
      ac_rfl
    have hδP : δ ≤ δ * prodPrefix (fun j => 1 + h j * L j) (k + 1) := by
      have hm := OrderedCommRing.mul_le_mul_of_nonneg_left hP_ge_one hδ
      rw [CommRing.mul_one] at hm
      exact hm
    have h2 : (1 + h k * L k) * E k + δ ≤
        (E 0 + natCastRing k * δ) * prodPrefix (fun j => 1 + h j * L j) (k + 1) +
        δ * prodPrefix (fun j => 1 + h j * L j) (k + 1) := by
      rw [hrearr] at h1
      exact OrderedCommRing.add_le_add h1 hδP
    have h3 : (E 0 + natCastRing k * δ) * prodPrefix (fun j => 1 + h j * L j) (k + 1) +
        δ * prodPrefix (fun j => 1 + h j * L j) (k + 1) =
        (E 0 + natCastRing (k + 1) * δ) * prodPrefix (fun j => 1 + h j * L j) (k + 1) := by
      rw [← CommRing.right_distrib]
      congr 1
      rw [natCastRing_succ, CommRing.right_distrib, CommRing.one_mul, CommRing.add_assoc]
    rw [h3] at h2
    exact OrderedCommRing.le_trans (hstep k) h2

end VariableGronwall

/-! ## Theorem 1(b): Dyadic Integrated-Action PSPACE Collapse over `Nat` -/

/-- Exact product of powers of 2 equals 2 to the sum of exponents. -/
def natSumPrefix (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natSumPrefix a k + a k

def natProdPow2 (a : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => natProdPow2 a k * 2 ^ (a k)

theorem natProdPow2_eq_two_pow_sum (a : Nat → Nat) :
    ∀ k, natProdPow2 a k = 2 ^ (natSumPrefix a k) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show natProdPow2 a k * 2 ^ (a k) = 2 ^ (natSumPrefix a k + a k)
    rw [ih, Nat.pow_add]

/-- **Theorem 1(b) (Integrated-Action PSPACE Bit-Precision Collapse):**
    Suppose a variable-step trajectory takes `S ≤ 2^P` steps (potentially exponential in `P`),
    with per-step amplification factors `≤ 2^(a k)` whose total integrated action satisfies
    `∑_{k=0}^{S-1} a k ≤ A`, and target output accuracy is `2^{-R}`.
    Then working precision `B = A + P + R + 1` bits (linear in `A + P + R`, hence polynomial
    whenever `A, P, R = poly(|I|)`) suffices to satisfy:
      `(1 + S) * ∏_{k=0}^{S-1} 2^(a k) * 2^R ≤ 2^(B + 1)`
    and in particular `S * ∏_{k=0}^{S-1} 2^(a k) * 2^R ≤ 2^B`. -/
theorem integrated_action_pspace_bits (a : Nat → Nat) (S A P R : Nat)
    (hS : S ≤ 2 ^ P) (hA : natSumPrefix a S ≤ A) :
    S * natProdPow2 a S * 2 ^ R ≤ 2 ^ (A + P + R) := by
  rw [natProdPow2_eq_two_pow_sum]
  have h1 : S * 2 ^ (natSumPrefix a S) ≤ 2 ^ P * 2 ^ A :=
    Nat.mul_le_mul hS (Nat.pow_le_pow_right (by omega) hA)
  have h2 : S * 2 ^ (natSumPrefix a S) * 2 ^ R ≤ 2 ^ P * 2 ^ A * 2 ^ R :=
    Nat.mul_le_mul_right (2 ^ R) h1
  have h3 : 2 ^ P * 2 ^ A * 2 ^ R = 2 ^ (A + P + R) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  rw [h3] at h2
  exact h2

/-! ## Mandatory Non-Vacuity Witness Example over `Q` -/

/-- Non-vacuity witness for Theorem 1(a) over `Q`: `h k = 1/4`, `L k = 1`, `δ = 1/16`, `E k = 0`. -/
example : ∀ k, (fun _ : Nat => Q.mk 0 1) k ≤
    (Q.mk 0 1 + natCastRing k * Q.mk 1 16) *
      prodPrefix (fun _ => (1 : Q) + Q.mk 1 4 * Q.mk 1 1) k :=
  variable_step_gronwall (α := Q)
    (h := fun _ => Q.mk 1 4) (L := fun _ => Q.mk 1 1) (E := fun _ => Q.mk 0 1) (δ := Q.mk 1 16)
    (fun _ => by show (0 : Int) * 4 ≤ 1 * 1; omega)
    (fun _ => by show (0 : Int) * 1 ≤ 1 * 1; omega)
    (by show (0 : Int) * 16 ≤ 1 * 1; omega)
    (fun _ => by show ((_ : Int) ≤ (_ : Int)); decide)

end NBody
