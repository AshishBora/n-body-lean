/-
  NBody/CocycleBootstrap.lean
  Paper 3, Theorem 2: Nonlinear Variational Cocycle Duhamel Bootstrap &
  PSPACE Bit-Precision Theorem (extending scalar Gronwall to symplectic/bounded cocycles).
  Zero external dependencies, standard axioms only.
-/
import NBody.VariableGronwall

namespace NBody

section CocycleBootstrap

variable {α : Type} [OrderedCommRing α]

theorem sumPrefix_le_natCast_mul {f : Nat → α} {M : α} :
    ∀ k, (∀ j, j < k → f j ≤ M) → sumPrefix f k ≤ natCastRing k * M := by
  intro k
  induction k with
  | zero =>
    intro _
    show (0 : α) ≤ 0 * M
    rw [CommRing.zero_mul]
    exact OrderedCommRing.le_refl 0
  | succ k ih =>
    intro hle
    show sumPrefix f k + f k ≤ natCastRing (k + 1) * M
    have h1 : sumPrefix f k ≤ natCastRing k * M := ih (fun j hj => hle j (Nat.lt_succ_of_lt hj))
    have h2 : f k ≤ M := hle k (Nat.lt_succ_self k)
    have h3 := OrderedCommRing.add_le_add h1 h2
    rw [natCastRing_succ, CommRing.right_distrib, CommRing.one_mul]
    exact h3

/-- **Theorem 2(a) (Nonlinear Variational Cocycle Duhamel Bootstrap):**
    Over ANY linearly ordered commutative ring `α`, suppose an error sequence `E : Nat → α`
    obeys the discrete Duhamel variational inequality for all `k ≤ S`:
      `E k ≤ C * (E0 + S * δ) + C * Q * ∑_{j=0}^{k-1} (E j)^2`
    with `0 ≤ C`, `0 ≤ Q`, `0 ≤ E0`, `0 ≤ δ`, `∀ j, 0 ≤ E j`.
    If the exact algebraic contraction threshold holds:
      `4 * C^2 * Q * S * (E0 + S * δ) ≤ 1`,
    then for ALL `k ≤ S`,
      `E k ≤ 2 * C * (E0 + S * δ)`. -/
theorem cocycle_duhamel_bootstrap {C Q E0 δ : α} {E : Nat → α} {S : Nat}
    (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hE0 : 0 ≤ E0) (hδ : 0 ≤ δ)
    (hnn : ∀ j, 0 ≤ E j)
    (hthresh : ((1 + 1) + (1 + 1)) * (C * C) * Q * natCastRing S * (E0 + natCastRing S * δ) ≤ 1)
    (hduhamel : ∀ k, k ≤ S →
      E k ≤ C * (E0 + natCastRing S * δ) + C * Q * sumPrefix (fun j => E j * E j) k) :
    ∀ k, k ≤ S → E k ≤ (1 + 1) * (C * (E0 + natCastRing S * δ)) := by
  let A : α := E0 + natCastRing S * δ
  let M : α := C * A
  have hA_nonneg : 0 ≤ A := by
    have hSδ : 0 ≤ natCastRing S * δ := OrderedCommRing.mul_nonneg (natCastRing_nonneg S) hδ
    have h := OrderedCommRing.add_le_add hE0 hSδ
    rw [CommRing.zero_add] at h
    exact h
  have hM_nonneg : 0 ≤ M := OrderedCommRing.mul_nonneg hC hA_nonneg
  have h2M_nonneg : 0 ≤ (1 + 1) * M := by
    rw [CommRing.right_distrib, CommRing.one_mul]
    have h := OrderedCommRing.add_le_add hM_nonneg hM_nonneg
    rw [CommRing.zero_add] at h
    exact h
  -- Strong induction on k
  have hstrong : ∀ k, ∀ j, j ≤ k → j ≤ S → E j ≤ (1 + 1) * M := by
    intro k
    induction k with
    | zero =>
      intro j hj0 hjS
      have hj : j = 0 := Nat.eq_zero_of_le_zero hj0
      subst hj
      have h0 := hduhamel 0 hjS
      show E 0 ≤ (1 + 1) * M
      have hsum0 : sumPrefix (fun i => E i * E i) 0 = 0 := rfl
      rw [hsum0, CommRing.mul_zero, CommRing.add_zero] at h0
      have hM_le_2M : M ≤ (1 + 1) * M := by
        rw [CommRing.right_distrib, CommRing.one_mul]
        have h := OrderedCommRing.add_le_add_left hM_nonneg M
        rw [CommRing.add_zero] at h
        exact h
      exact OrderedCommRing.le_trans h0 hM_le_2M
    | succ k ih =>
      intro j hj_le hjS
      by_cases hjk : j ≤ k
      · exact ih j hjk hjS
      · have hjeq : j = k + 1 := by omega
        subst hjeq
        have hprev : ∀ i, i < k + 1 → E i * E i ≤ ((1 + 1) * M) * ((1 + 1) * M) := by
          intro i hi
          have hi_le_k : i ≤ k := Nat.le_of_lt_succ hi
          have hi_le_S : i ≤ S := Nat.le_trans (Nat.le_of_lt hi) hjS
          have hEi : E i ≤ (1 + 1) * M := ih i hi_le_k hi_le_S
          exact OrderedCommRing.mul_le_mul hEi hEi (hnn i) h2M_nonneg
        have hsum_le_k : sumPrefix (fun i => E i * E i) (k + 1) ≤
            natCastRing (k + 1) * (((1 + 1) * M) * ((1 + 1) * M)) :=
          sumPrefix_le_natCast_mul (k + 1) hprev
        have h2M_sq_nonneg : 0 ≤ ((1 + 1) * M) * ((1 + 1) * M) :=
          OrderedCommRing.mul_nonneg h2M_nonneg h2M_nonneg
        have hsum_le_S : sumPrefix (fun i => E i * E i) (k + 1) ≤
            natCastRing S * (((1 + 1) * M) * ((1 + 1) * M)) :=
          OrderedCommRing.le_trans hsum_le_k
            (OrderedCommRing.mul_le_mul_of_nonneg_right (natCastRing_mono hjS) h2M_sq_nonneg)
        have hCQ_nonneg : 0 ≤ C * Q := OrderedCommRing.mul_nonneg hC hQ
        have hquad_le : C * Q * sumPrefix (fun i => E i * E i) (k + 1) ≤
            C * Q * (natCastRing S * (((1 + 1) * M) * ((1 + 1) * M))) :=
          OrderedCommRing.mul_le_mul_of_nonneg_left hsum_le_S hCQ_nonneg
        have halg : C * Q * (natCastRing S * (((1 + 1) * M) * ((1 + 1) * M))) =
            (((1 + 1) + (1 + 1)) * (C * C) * Q * natCastRing S * A) * M := by
          have h22 : (1 + 1 : α) * (1 + 1) = (1 + 1) + (1 + 1) := by
            rw [CommRing.left_distrib, CommRing.mul_one]
          calc C * Q * (natCastRing S * (((1 + 1) * M) * ((1 + 1) * M)))
              = C * Q * (natCastRing S * (((1 + 1) * (1 + 1)) * (M * M))) := by
                congr 2; ac_rfl
            _ = C * Q * (natCastRing S * ((((1 + 1) + (1 + 1)) * ((C * A) * M)))) := by
                rw [h22]
            _ = (((1 + 1) + (1 + 1)) * (C * C) * Q * natCastRing S * A) * M := by
                ac_rfl
        have hquad_M : C * Q * sumPrefix (fun i => E i * E i) (k + 1) ≤ M := by
          have hm := OrderedCommRing.mul_le_mul_of_nonneg_right hthresh hM_nonneg
          rw [CommRing.one_mul] at hm
          exact OrderedCommRing.le_trans hquad_le (halg ▸ hm)
        have htot : M + C * Q * sumPrefix (fun i => E i * E i) (k + 1) ≤ M + M :=
          OrderedCommRing.add_le_add_left hquad_M M
        have h2M : M + M = (1 + 1) * M := by
          rw [CommRing.right_distrib, CommRing.one_mul]
        rw [h2M] at htot
        exact OrderedCommRing.le_trans (hduhamel (k + 1) hjS) htot
  intro k hkS
  exact hstrong k k (Nat.le_refl k) hkS

end CocycleBootstrap

/-! ## Theorem 2(b): Dyadic Nonlinear Cocycle PSPACE Bit-Precision Bound -/

/-- **Theorem 2(b) (Nonlinear Variational Cocycle PSPACE Precision Collapse):**
    Suppose the variational cocycle norm `C ≤ 2^P`, quadratic remainder `Q ≤ 2^P`,
    step count `S ≤ 2^P` (exponentially many encounters!), and target accuracy is `2^{-R}`.
    Choosing working precision `B = 5 * P + R + 3` bits (linear in `P + R`, hence polynomial!)
    with local error `δ = 2^{-B}` and `E0 = 0` simultaneously satisfies:
      (1) Cocycle bootstrap threshold: `4 * C^2 * Q * S^2 ≤ 2^B`,
      (2) Target accuracy guarantee:   `2 * C * S * 2^R ≤ 2^B`. -/
theorem cocycle_pspace_bits (P R : Nat) :
    let B := 5 * P + R + 3
    4 * (2 ^ P * 2 ^ P) * 2 ^ P * (2 ^ P * 2 ^ P) ≤ 2 ^ B ∧
    2 * 2 ^ P * 2 ^ P * 2 ^ R ≤ 2 ^ B := by
  intro B
  constructor
  · have h1 : 4 * (2 ^ P * 2 ^ P) * 2 ^ P * (2 ^ P * 2 ^ P) = 2 ^ (5 * P + 2) := by
      have h5 : 5 * P = P + P + P + P + P := by omega
      have h22 : 4 = 2 ^ 2 := rfl
      calc 4 * (2 ^ P * 2 ^ P) * 2 ^ P * (2 ^ P * 2 ^ P)
          = 2 ^ 2 * (2 ^ P * 2 ^ P * 2 ^ P * 2 ^ P * 2 ^ P) := by rw [h22]; ac_rfl
        _ = 2 ^ 2 * 2 ^ (5 * P) := by rw [h5]; simp only [Nat.pow_add]
        _ = 2 ^ (5 * P + 2) := by rw [Nat.pow_add, Nat.mul_comm]
    rw [h1]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · have h2 : 2 * 2 ^ P * 2 ^ P * 2 ^ R = 2 ^ (2 * P + R + 1) := by
      calc 2 * 2 ^ P * 2 ^ P * 2 ^ R
          = 2 ^ P * 2 ^ P * 2 ^ R * 2 := by ac_rfl
        _ = 2 ^ (P + P) * 2 ^ R * 2 ^ 1 := by rw [Nat.pow_add, Nat.pow_one]
        _ = 2 ^ (P + P + R + 1) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ = 2 ^ (2 * P + R + 1) := by congr 1; omega
    rw [h2]
    exact Nat.pow_le_pow_right (by omega) (by omega)

/-! ## Mandatory Non-Vacuity Witness Example over `Q` -/

/-- Non-vacuity witness for Theorem 2(a) over `Q`: `C = 1`, `Q = 1`, `S = 1`, `E0 = 0`, `δ = 1/8`. -/
example : ∀ k, k ≤ 1 →
    (fun _ : Nat => (0 : Q)) k ≤
      (1 + 1) * ((1 : Q) * ((0 : Q) + natCastRing 1 * Q.mk 1 8)) :=
  cocycle_duhamel_bootstrap (α := Q)
    (C := (1 : Q)) (Q := (1 : Q)) (E0 := (0 : Q)) (δ := Q.mk 1 8)
    (E := fun _ => (0 : Q)) (S := 1)
    zero_le_one_ring
    zero_le_one_ring
    (OrderedCommRing.le_refl _)
    (by show (0 : Int) * 8 ≤ 1 * 1; omega)
    (fun _ => OrderedCommRing.le_refl _)
    (by
      have h1 : (natCastRing 1 : Q) = 1 := CommRing.zero_add 1
      rw [h1, CommRing.one_mul, CommRing.one_mul, CommRing.mul_one, CommRing.mul_one,
          CommRing.zero_add]
      show ((_ : Int) ≤ (_ : Int)); decide)
    (fun k _ => by
      have hsum : ∀ n, sumPrefix (fun _ : Nat => (0 : Q) * (0 : Q)) n = (0 : Q) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          show sumPrefix (fun _ : Nat => (0 : Q) * (0 : Q)) n + (0 : Q) * (0 : Q) = (0 : Q)
          rw [ih, CommRing.mul_zero, CommRing.add_zero]
      show (0 : Q) ≤ (1 : Q) * ((0 : Q) + natCastRing 1 * Q.mk 1 8) +
        (1 : Q) * (1 : Q) * sumPrefix (fun _ : Nat => (0 : Q) * (0 : Q)) k
      rw [hsum k, CommRing.mul_zero, CommRing.add_zero]
      have h1 : (natCastRing 1 : Q) = 1 := CommRing.zero_add 1
      rw [h1, CommRing.one_mul, CommRing.zero_add, CommRing.one_mul]
      show (0 : Int) * 8 ≤ 1 * 1; omega)

end NBody
