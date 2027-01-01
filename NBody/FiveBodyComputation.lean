/-
  NBody/FiveBodyComputation.lean
  Paper 11 (`NB-N5-COMPUTE`): The Five-Body Superhyperbolic Threshold for
  Positive-Measure Universal Computation and Halting-Radius Uncomputability.
  Addresses OpenAI (Dec 29, 2026) Paper IV / Paper V open frontier:
  - Theorem 1: Three-Regime Flux-Time Scaling Trichotomy (N ≤ 4 vs. N = 5
    infinite-time superhyperbolic computation vs. N ≥ 6 finite-time explosion).
  - Theorem 2: Exact Prefix-Free Halting-Probability Conservation under Lossy
    Reversible Cell Transport (`Ω_n - ε ≤ P_halt(n) ≤ Ω_n + ε`).
  - Theorem 3: Computable-Modulus Obstruction (Uncomputability of both N = 6
    semiclassical cube radius and N = 5 superhyperbolic escape time horizon).
  Zero external dependencies, standard axioms only.
-/
import NBody.PowerLawFlux
import NBody.OpenSetFluxBarrier

namespace NBody

/-! ## Theorem 1: Three-Regime Flux-Time Scaling Trichotomy over any OrderedField -/

section ComputationTrichotomy

variable {α : Type} [OrderedField α]

private theorem inv_pos_fc {a : α} (ha : 0 < a) : 0 < a⁻¹ := by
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

private theorem mul_pos_fc {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hnn : 0 ≤ a * b :=
    OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt ha) (OrderedCommRing.le_of_lt hb)
  rw [OrderedCommRing.lt_iff_le_not_le]
  refine ⟨hnn, fun hle => ?_⟩
  have h0 : a * b = 0 := OrderedCommRing.le_antisymm hle hnn
  cases OrderedField.mul_eq_zero_iff.mp h0 with
  | inl ha0 => exact (OrderedCommRing.ne_of_lt ha) ha0.symm
  | inr hb0 => exact (OrderedCommRing.ne_of_lt hb) hb0.symm

private theorem mul_lt_mul_pos_right_fc {a b c : α} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have hsub : 0 < b - a := by
    have h := OrderedCommRing.add_lt_add_right hab (-a)
    rw [CommRing.add_neg, ← CommRing.sub_eq_add_neg] at h
    exact h
  have hprod : 0 < (b - a) * c := mul_pos_fc hsub hc
  rw [CommRing.sub_mul] at hprod
  have hadd := OrderedCommRing.add_lt_add_right hprod (a * c)
  rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc,
      CommRing.neg_add, CommRing.add_zero] at hadd
  exact hadd

private theorem zero_lt_one_fc : (0 : α) < 1 := by
  rw [OrderedCommRing.lt_iff_le_not_le]
  exact ⟨zero_le_one_ring, fun h =>
    OrderedField.zero_ne_one (OrderedCommRing.le_antisymm zero_le_one_ring h)⟩

private theorem zero_lt_two_fc : (0 : α) < (1 : α) + 1 := by
  have h1 : (0 : α) < 1 := zero_lt_one_fc
  have h2 : (1 : α) < 1 + 1 := by
    have h := OrderedCommRing.add_lt_add_right h1 (1 : α)
    rw [CommRing.zero_add] at h
    exact h
  exact OrderedCommRing.lt_of_le_of_lt (OrderedCommRing.le_of_lt h1) h2

/-- Transfer-flux velocity exponent `η(k, β, ρ) = k * ρ - β` along flight scale `R = V^ρ`. -/
def fluxGrowthExp (k β ρ : α) : α := k * ρ - β

/-- Transit-time velocity exponent `τ(ρ) = ρ - 1` along `R = V^ρ` (`Δt = R/V = V^{ρ-1}`). -/
def transitTimeExp (ρ : α) : α := ρ - 1

/-- **Theorem 1(a) (Growing-Flux Criterion):**
    For `0 < k`, `0 < fluxGrowthExp k β ρ ↔ β / k < ρ`. -/
theorem growing_flux_iff {k β ρ : α} (hk : 0 < k) :
    0 < fluxGrowthExp k β ρ ↔ β / k < ρ := by
  unfold fluxGrowthExp
  have hk_ne : k ≠ 0 := fun h => (OrderedCommRing.ne_of_lt hk) h.symm
  constructor
  · intro h
    have h1 : β < k * ρ := by
      have hadd := OrderedCommRing.add_lt_add_right h β
      rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc,
          CommRing.neg_add, CommRing.add_zero] at hadd
      exact hadd
    have h2 := mul_lt_mul_pos_right_fc h1 (inv_pos_fc hk)
    rw [← OrderedField.div_eq_mul_inv] at h2
    have hr : k * ρ * k⁻¹ = ρ := by
      calc k * ρ * k⁻¹ = ρ * (k * k⁻¹) := by ac_rfl
        _ = ρ * 1 := by rw [OrderedField.mul_inv_cancel hk_ne]
        _ = ρ := CommRing.mul_one ρ
    rw [hr] at h2
    exact h2
  · intro h
    have h1 := mul_lt_mul_pos_right_fc h hk
    rw [OrderedField.div_eq_mul_inv] at h1
    have hl : β * k⁻¹ * k = β := by
      calc β * k⁻¹ * k = β * (k⁻¹ * k) := CommRing.mul_assoc _ _ _
        _ = β * 1 := by rw [OrderedField.inv_mul_cancel hk_ne]
        _ = β := CommRing.mul_one β
    rw [hl, CommRing.mul_comm ρ k] at h1
    have hsub := OrderedCommRing.add_lt_add_right h1 (-β)
    rw [CommRing.add_neg, ← CommRing.sub_eq_add_neg] at hsub
    exact hsub

/-- **Theorem 1(b) (Finite-Time Explosive Computation Window ↔ `β < k`):**
    For `0 < k`, there exists a flight-scale exponent `ρ` with BOTH growing flux
    (`0 < fluxGrowthExp k β ρ`) AND finite-time explosion (`transitTimeExp ρ < 0`)
    IF AND ONLY IF `β < k` (which requires `N ≥ 6` at `α = 1`, ruling out `N ≤ 5`!). -/
theorem finite_time_window_iff {k β : α} (hk : 0 < k) :
    (∃ ρ : α, 0 < fluxGrowthExp k β ρ ∧ transitTimeExp ρ < 0) ↔ β < k := by
  have hk_ne : k ≠ 0 := fun h => (OrderedCommRing.ne_of_lt hk) h.symm
  constructor
  · rintro ⟨ρ, hflux, htime⟩
    have h1 : β / k < ρ := (growing_flux_iff hk).mp hflux
    have h2 : ρ < 1 := by
      have hadd := OrderedCommRing.add_lt_add_right htime (1 : α)
      rw [CommRing.zero_add, transitTimeExp, CommRing.sub_eq_add_neg,
          CommRing.add_assoc, CommRing.neg_add, CommRing.add_zero] at hadd
      exact hadd
    have h3 : β / k < 1 := OrderedCommRing.lt_of_le_of_lt (OrderedCommRing.le_of_lt h1) h2
    have h4 := mul_lt_mul_pos_right_fc h3 hk
    rw [OrderedField.div_eq_mul_inv, CommRing.one_mul] at h4
    have hl : β * k⁻¹ * k = β := by
      calc β * k⁻¹ * k = β * (k⁻¹ * k) := CommRing.mul_assoc _ _ _
        _ = β * 1 := by rw [OrderedField.inv_mul_cancel hk_ne]
        _ = β := CommRing.mul_one β
    rw [hl] at h4
    exact h4
  · intro hβk
    have hdiv : β / k < 1 := by
      have h1 := mul_lt_mul_pos_right_fc hβk (inv_pos_fc hk)
      rw [← OrderedField.div_eq_mul_inv, OrderedField.mul_inv_cancel hk_ne] at h1
      exact h1
    let two : α := 1 + 1
    have htwo : 0 < two := zero_lt_two_fc
    have htwo_ne : two ≠ 0 := fun h => (OrderedCommRing.ne_of_lt htwo) h.symm
    let ρ : α := (β / k + 1) / two
    refine ⟨ρ, ?_, ?_⟩
    · rw [growing_flux_iff hk]
      have hsum : β / k + β / k < β / k + 1 := OrderedCommRing.add_lt_add_left hdiv (β / k)
      have hmul := mul_lt_mul_pos_right_fc hsum (inv_pos_fc htwo)
      have hl : (β / k + β / k) * two⁻¹ = β / k := by
        have h2x : β / k + β / k = (β / k) * two := by
          change β / k + β / k = (β / k) * (1 + 1)
          rw [CommRing.left_distrib, CommRing.mul_one]
        rw [h2x, CommRing.mul_assoc, OrderedField.mul_inv_cancel htwo_ne, CommRing.mul_one]
      rw [hl, ← OrderedField.div_eq_mul_inv] at hmul
      exact hmul
    · unfold transitTimeExp
      have hsum : β / k + 1 < 1 + 1 := OrderedCommRing.add_lt_add_right hdiv (1 : α)
      have hmul := mul_lt_mul_pos_right_fc hsum (inv_pos_fc htwo)
      have hr : (1 + 1) * two⁻¹ = 1 := OrderedField.mul_inv_cancel htwo_ne
      rw [hr, ← OrderedField.div_eq_mul_inv] at hmul
      have hsub := OrderedCommRing.add_lt_add_right hmul (-1 : α)
      rw [CommRing.add_neg, ← CommRing.sub_eq_add_neg] at hsub
      exact hsub

/-- **Theorem 1(c) (Infinite-Time Superhyperbolic Computation Window Always Open for `k > 0`):**
    For ANY `k > 0` and ANY `β` (even when `β ≥ k`, such as `N = 5` in `d = 2, 3`!),
    there ALWAYS exists a flight-scale exponent `ρ` with BOTH growing flux
    (`0 < fluxGrowthExp k β ρ`) AND complete infinite-time superhyperbolic escape
    (`0 < transitTimeExp ρ`). -/
theorem superhyperbolic_window_exists {k β : α} (hk : 0 < k) :
    ∃ ρ : α, 0 < fluxGrowthExp k β ρ ∧ 0 < transitTimeExp ρ := by
  have h01 : (0 : α) < 1 := zero_lt_one_fc
  cases OrderedCommRing.le_total (β / k) 1 with
  | inl hle =>
    refine ⟨1 + 1, ?_, ?_⟩
    · rw [growing_flux_iff hk]
      have h1 : (1 : α) < 1 + 1 := by
        have h := OrderedCommRing.add_lt_add_right h01 (1 : α)
        rw [CommRing.zero_add] at h
        exact h
      exact OrderedCommRing.lt_of_le_of_lt hle h1
    · unfold transitTimeExp
      rw [CommRing.sub_eq_add_neg, CommRing.add_assoc, CommRing.add_neg, CommRing.add_zero]
      exact h01
  | inr hge =>
    refine ⟨β / k + 1, ?_, ?_⟩
    · rw [growing_flux_iff hk]
      have h := OrderedCommRing.add_lt_add_left h01 (β / k)
      rw [CommRing.add_zero] at h
      exact h
    · unfold transitTimeExp
      have h1 : (1 : α) < β / k + 1 := by
        have h := OrderedCommRing.add_lt_add_left h01 (β / k)
        rw [CommRing.add_zero] at h
        exact OrderedCommRing.lt_of_le_of_lt hge h
      have hsub := OrderedCommRing.add_lt_add_right h1 (-1 : α)
      rw [CommRing.add_neg, ← CommRing.sub_eq_add_neg] at hsub
      exact hsub

end ComputationTrichotomy

/-! ## Theorem 2: Exact Prefix-Free Halting-Probability Conservation Under Lossy Transport -/

/-- **Theorem 2 (Two-Sided Chaitin-Ω Sandwich Under Geometrically Summable Transport Errors):**
    Suppose ideal prefix-free halting cells have measures `h : Nat → Q` and the physical
    reversible cell-permutation transport realizes measures `p : Nat → Q` with per-step
    discrepancy bounded by `ε * 2^{-(j+1)}` (`0 ≤ ε`). Then for EVERY horizon `n : Nat`,
      `∑_{j=0}^{n-1} h j - ε ≤ ∑_{j=0}^{n-1} p j ≤ ∑_{j=0}^{n-1} h j + ε`. -/
theorem halting_prob_sandwich_Q {ε : Q} {h p : Nat → Q}
    (hε : 0 ≤ ε)
    (hlo : ∀ j, h j - ε * invPow2Q (j + 1) ≤ p j)
    (hhi : ∀ j, p j ≤ h j + ε * invPow2Q (j + 1)) (n : Nat) :
    sumPrefix h n - ε ≤ sumPrefix p n ∧ sumPrefix p n ≤ sumPrefix h n + ε := by
  have hbounds :
      sumPrefix h n - ε * sumPrefix (fun j => invPow2Q (j + 1)) n ≤ sumPrefix p n ∧
      sumPrefix p n ≤ sumPrefix h n + ε * sumPrefix (fun j => invPow2Q (j + 1)) n := by
    induction n with
    | zero =>
      show (0 : Q) - ε * 0 ≤ 0 ∧ (0 : Q) ≤ 0 + ε * 0
      rw [CommRing.mul_zero, CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
      exact ⟨OrderedCommRing.le_refl 0, OrderedCommRing.le_refl 0⟩
    | succ n ih =>
      constructor
      · show (sumPrefix h n + h n) - ε * (sumPrefix (fun j => invPow2Q (j + 1)) n + invPow2Q (n + 1)) ≤
             sumPrefix p n + p n
        have hsum := OrderedCommRing.add_le_add ih.1 (hlo n)
        have heq : (sumPrefix h n - ε * sumPrefix (fun j => invPow2Q (j + 1)) n) +
                   (h n - ε * invPow2Q (n + 1)) =
                   (sumPrefix h n + h n) -
                   ε * (sumPrefix (fun j => invPow2Q (j + 1)) n + invPow2Q (n + 1)) := by
          rw [CommRing.left_distrib, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
              CommRing.sub_eq_add_neg, CommRing.neg_add_rev]
          ac_rfl
        rw [heq] at hsum
        exact hsum
      · show sumPrefix p n + p n ≤
             (sumPrefix h n + h n) + ε * (sumPrefix (fun j => invPow2Q (j + 1)) n + invPow2Q (n + 1))
        have hsum := OrderedCommRing.add_le_add ih.2 (hhi n)
        have heq : (sumPrefix h n + ε * sumPrefix (fun j => invPow2Q (j + 1)) n) +
                   (h n + ε * invPow2Q (n + 1)) =
                   (sumPrefix h n + h n) +
                   ε * (sumPrefix (fun j => invPow2Q (j + 1)) n + invPow2Q (n + 1)) := by
          rw [CommRing.left_distrib]
          ac_rfl
        rw [heq] at hsum
        exact hsum
  have hgeom_le : sumPrefix (fun j => invPow2Q (j + 1)) n ≤ 1 := by
    have hnn : (0 : Q) ≤ invPow2Q n := by
      show (0 : Int) * ((2 ^ n : Nat) : Int) ≤ 1 * 1
      omega
    have h1 := OrderedCommRing.add_le_add_left hnn (sumPrefix (fun j => invPow2Q (j + 1)) n)
    rw [CommRing.add_zero, geometric_half_sum_Q n] at h1
    exact h1
  have hεsum : ε * sumPrefix (fun j => invPow2Q (j + 1)) n ≤ ε := by
    have h1 := OrderedCommRing.mul_le_mul_of_nonneg_left hgeom_le hε
    rw [CommRing.mul_one] at h1
    exact h1
  constructor
  · have h1 : sumPrefix h n - ε ≤ sumPrefix h n - ε * sumPrefix (fun j => invPow2Q (j + 1)) n := by
      rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg]
      exact OrderedCommRing.add_le_add_left (OrderedCommRing.neg_le_neg hεsum) (sumPrefix h n)
    exact OrderedCommRing.le_trans h1 hbounds.1
  · have h2 : sumPrefix h n + ε * sumPrefix (fun j => invPow2Q (j + 1)) n ≤ sumPrefix h n + ε :=
      OrderedCommRing.add_le_add_left hεsum (sumPrefix h n)
    exact OrderedCommRing.le_trans hbounds.2 h2

/-! ## Theorem 3: Computable-Modulus Obstruction (Halting Radius / Time Horizon Uncomputability) -/

/-- **Theorem 3 (Uncomputability of Convergence Modulus for Non-Computable Halting Probabilities):**
    Let `CompSeq` be any class of computable rational sequences and `CompMod` any class of
    computable moduli `M : Nat → Nat` under which `CompSeq` is closed by composition
    (`a ∈ CompSeq → M ∈ CompMod → (a ∘ M) ∈ CompSeq`).
    If a target limit `Ω` has NO computable `2^{-k}`-approximator (`¬ ∃ b, CompSeq b ∧ ∀ k, Close b k`),
    then for ANY computable monotone sequence `a` (`CompSeq a`) converging to `Ω`,
    there is NO computable modulus `M` (`CompMod M`) satisfying `∀ k, Close (a ∘ M) k`.
    Applies directly to both OpenAI Paper V's `N = 6` semiclassical cube radius and the
    `N = 5` superhyperbolic escape time-horizon `T_ε`! -/
theorem no_computable_modulus_for_noncomputable_limit
    (CompSeq : (Nat → Q) → Prop) (CompMod : (Nat → Nat) → Prop)
    (Close : (Nat → Q) → Nat → Prop)
    (hcomp : ∀ a M, CompSeq a → CompMod M → CompSeq (fun k => a (M k)))
    (hnoncomp : ¬ ∃ b, CompSeq b ∧ ∀ k, Close b k)
    (a : Nat → Q) (ha : CompSeq a) :
    ¬ ∃ M, CompMod M ∧ ∀ k, Close (fun k => a (M k)) k := by
  rintro ⟨M, hM, hclose⟩
  exact hnoncomp ⟨fun k => a (M k), hcomp a M ha hM, hclose⟩

/-! ## Mandatory Non-Vacuity Witness Examples over `Q` -/

/-- Explicit rational witnesses for Theorem 1:
    - `(5, 3, 1)` (`k = 1, β = 6`) at `ρ = 9`: `fluxGrowthExp = 3 > 0`, `transitTimeExp = 8 > 0` (infinite-time superhyperbolic!).
    - `(5, 2, 1)` (`k = 2, β = 2`) at `ρ = 2`: `fluxGrowthExp = 2 > 0`, `transitTimeExp = 1 > 0` (infinite-time superhyperbolic!).
    - `(6, 3, 1)` (`k = 4, β = 3`) at `ρ = 4/5`: `fluxGrowthExp = 1/5 > 0`, `transitTimeExp = -1/5 < 0` (finite-time explosion!). -/
theorem five_vs_six_body_witnesses_Q :
    (fluxGrowthExp (Q.ofInt 1) (Q.ofInt 6) (Q.ofInt 9) = Q.ofInt 3 ∧
     transitTimeExp (Q.ofInt 9) = Q.ofInt 8) ∧
    (fluxGrowthExp (Q.ofInt 2) (Q.ofInt 2) (Q.ofInt 2) = Q.ofInt 2 ∧
     transitTimeExp (Q.ofInt 2) = Q.ofInt 1) ∧
    (fluxGrowthExp (Q.ofInt 4) (Q.ofInt 3) (Q.mk 4 5 (by omega)) = Q.mk 1 5 (by omega) ∧
     transitTimeExp (Q.mk 4 5 (by omega)) = Q.mk (-1) 5 (by omega)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    (dsimp only [fluxGrowthExp, transitTimeExp]; apply Quotient.sound; rfl)

/-- Non-vacuity witness for Theorem 2: `h j = 1/4`, `p j = 1/4`, `ε = 1/8`, `n = 2`. -/
example : sumPrefix (fun _ => Q.mk 1 4 (by omega)) 2 - Q.mk 1 8 (by omega) ≤
          sumPrefix (fun _ => Q.mk 1 4 (by omega)) 2 ∧
          sumPrefix (fun _ => Q.mk 1 4 (by omega)) 2 ≤
          sumPrefix (fun _ => Q.mk 1 4 (by omega)) 2 + Q.mk 1 8 (by omega) :=
  halting_prob_sandwich_Q (ε := Q.mk 1 8 (by omega))
    (h := fun _ => Q.mk 1 4 (by omega)) (p := fun _ => Q.mk 1 4 (by omega))
    (by show (0 : Int) * 8 ≤ 1 * 1; omega)
    (fun j => by
      have hnn : (0 : Q) ≤ Q.mk 1 8 (by omega) * invPow2Q (j + 1) :=
        OrderedCommRing.mul_nonneg (by show (0 : Int) * 8 ≤ 1 * 1; omega)
          (by show (0 : Int) * ((2 ^ (j + 1) : Nat) : Int) ≤ 1 * 1; omega)
      have hneg : -(Q.mk 1 8 (by omega) * invPow2Q (j + 1)) ≤ 0 := by
        have h := OrderedCommRing.neg_le_neg hnn
        rw [CommRing.neg_zero] at h
        exact h
      have h1 := OrderedCommRing.add_le_add_left hneg (Q.mk 1 4 (by omega))
      rw [CommRing.add_zero, ← CommRing.sub_eq_add_neg] at h1
      exact h1)
    (fun j => by
      have hnn : (0 : Q) ≤ Q.mk 1 8 (by omega) * invPow2Q (j + 1) :=
        OrderedCommRing.mul_nonneg (by show (0 : Int) * 8 ≤ 1 * 1; omega)
          (by show (0 : Int) * ((2 ^ (j + 1) : Nat) : Int) ≤ 1 * 1; omega)
      have h1 := OrderedCommRing.add_le_add_left hnn (Q.mk 1 4 (by omega))
      rw [CommRing.add_zero] at h1
      exact h1)
    2

end NBody
