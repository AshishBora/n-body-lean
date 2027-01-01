/-
  NBody/RationalObstruction.lean
  Theorem 3(a): Exact Arithmetic Obstruction for Unit-Reciprocal Shears.
  For every rational y = p/q > 1 (p, q coprime positive integers),
  c(p/q) = (p + q)^3 * (p - q) / (p^2 * q^2) is ALREADY in lowest terms
  with numerator >= 27, so c(y) != 1/k for all positive integers k.
-/
import NBody.Algebra

namespace NBody

/-- Coprimality helper: if `gcd a b = 1`, then `gcd (a + b) a = 1`. -/
theorem gcd_add_left_of_gcd_one {a b : Nat} (h : Nat.gcd a b = 1) :
    Nat.gcd (a + b) a = 1 := by
  rw [Nat.gcd_comm, Nat.add_comm, Nat.gcd_add_self_right, h]

/-- Coprimality helper: if `gcd a b = 1`, then `gcd (a + b) b = 1`. -/
theorem gcd_add_right_of_gcd_one {a b : Nat} (h : Nat.gcd a b = 1) :
    Nat.gcd (a + b) b = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_comm, h]

/-- Coprimality helper: if `b ≤ a` and `gcd a b = 1`, then `gcd (a - b) a = 1`. -/
theorem gcd_sub_left_of_gcd_one {a b : Nat} (hle : b ≤ a) (h : Nat.gcd a b = 1) :
    Nat.gcd (a - b) a = 1 := by
  have h1 : Nat.gcd (a - b) (b + (a - b)) = Nat.gcd (a - b) b :=
    Nat.gcd_add_self_right (a - b) b
  rw [Nat.add_comm b (a - b), Nat.sub_add_cancel hle] at h1
  rw [h1]
  have h2 : Nat.gcd b ((a - b) + b) = Nat.gcd b (a - b) :=
    Nat.gcd_add_self_right b (a - b)
  rw [Nat.sub_add_cancel hle, Nat.gcd_comm b a, h] at h2
  rw [Nat.gcd_comm, ← h2]

/-- Coprimality helper: if `b ≤ a` and `gcd a b = 1`, then `gcd (a - b) b = 1`. -/
theorem gcd_sub_right_of_gcd_one {a b : Nat} (hle : b ≤ a) (h : Nat.gcd a b = 1) :
    Nat.gcd (a - b) b = 1 := by
  have h2 : Nat.gcd b ((a - b) + b) = Nat.gcd b (a - b) :=
    Nat.gcd_add_self_right b (a - b)
  rw [Nat.sub_add_cancel hle, Nat.gcd_comm b a, h] at h2
  rw [Nat.gcd_comm, ← h2]

/-- If `gcd a c = 1` and `gcd b c = 1`, then `gcd (a * b) c = 1`. -/
theorem gcd_mul_left_of_gcd_one {a b c : Nat} (ha : Nat.gcd a c = 1) (hb : Nat.gcd b c = 1) :
    Nat.gcd (a * b) c = 1 := by
  have h1 : Nat.gcd (a * b) c ∣ Nat.gcd a c * Nat.gcd b c := by
    -- Standard divisibility: if d | a*b and d | c, and gcd(a,c)=1, then d | b, so d | gcd(b,c)
    have hd1 : Nat.gcd (a * b) c ∣ a * b := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (a * b) c ∣ c := Nat.gcd_dvd_right _ _
    have hcop : Nat.gcd (Nat.gcd (a * b) c) a = 1 := by
      apply Nat.eq_one_of_dvd_one
      rw [← ha]
      exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hd2)
    have hdb : Nat.gcd (a * b) c ∣ b := by
      have hmul : Nat.gcd (a * b) c ∣ Nat.gcd (Nat.gcd (a * b) c * b) (a * b) :=
        Nat.dvd_gcd (Nat.dvd_mul_right _ _) hd1
      rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at hmul
      exact hmul
    have hdbc : Nat.gcd (a * b) c ∣ Nat.gcd b c := Nat.dvd_gcd hdb hd2
    rw [hb] at hdbc
    rw [ha, hb, Nat.mul_one]
    exact hdbc
  rw [ha, hb, Nat.mul_one] at h1
  exact Nat.eq_one_of_dvd_one h1

/-- If `gcd c a = 1` and `gcd c b = 1`, then `gcd c (a * b) = 1`. -/
theorem gcd_mul_right_of_gcd_one {a b c : Nat} (ha : Nat.gcd c a = 1) (hb : Nat.gcd c b = 1) :
    Nat.gcd c (a * b) = 1 := by
  rw [Nat.gcd_comm]
  exact gcd_mul_left_of_gcd_one (by rwa [Nat.gcd_comm]) (by rwa [Nat.gcd_comm])

/-- Exact lowest-terms coprimality of the shear strength `c(p/q) = (p + q)^3 * (p - q) / (p^2 * q^2)`. -/
theorem shear_strength_coprime {p q : Nat} (hle : q ≤ p) (hcop : Nat.gcd p q = 1) :
    Nat.gcd ((p + q) ^ 3 * (p - q)) (p ^ 2 * q ^ 2) = 1 := by
  have h1 : Nat.gcd (p + q) p = 1 := gcd_add_left_of_gcd_one hcop
  have h2 : Nat.gcd (p + q) q = 1 := gcd_add_right_of_gcd_one hcop
  have h3 : Nat.gcd (p - q) p = 1 := gcd_sub_left_of_gcd_one hle hcop
  have h4 : Nat.gcd (p - q) q = 1 := gcd_sub_right_of_gcd_one hle hcop
  have h_sum_pq : Nat.gcd (p + q) (p * q) = 1 := gcd_mul_right_of_gcd_one h1 h2
  have h_sub_pq : Nat.gcd (p - q) (p * q) = 1 := gcd_mul_right_of_gcd_one h3 h4
  have h_sum_pq2 : Nat.gcd (p + q) (p ^ 2 * q ^ 2) = 1 := by
    have : p ^ 2 * q ^ 2 = (p * q) * (p * q) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
    rw [this]
    exact gcd_mul_right_of_gcd_one h_sum_pq h_sum_pq
  have h_sub_pq2 : Nat.gcd (p - q) (p ^ 2 * q ^ 2) = 1 := by
    have : p ^ 2 * q ^ 2 = (p * q) * (p * q) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
    rw [this]
    exact gcd_mul_right_of_gcd_one h_sub_pq h_sub_pq
  have h_cube : Nat.gcd ((p + q) ^ 3) (p ^ 2 * q ^ 2) = 1 := by
    have : (p + q) ^ 3 = (p + q) * ((p + q) * (p + q)) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
    rw [this]
    exact gcd_mul_left_of_gcd_one h_sum_pq2 (gcd_mul_left_of_gcd_one h_sum_pq2 h_sum_pq2)
  exact gcd_mul_left_of_gcd_one h_cube h_sub_pq2

/-- Lower bound on the reduced numerator of `c(p/q)` for `0 < q < p`: `(p + q)^3 * (p - q) ≥ 27`. -/
theorem shear_strength_num_ge_27 {p q : Nat} (hq : 0 < q) (hlt : q < p) :
    27 ≤ (p + q) ^ 3 * (p - q) := by
  have hsum : 3 ≤ p + q := by omega
  have hsub : 1 ≤ p - q := by omega
  have hcube : 27 ≤ (p + q) ^ 3 := by
    calc 27 = 3 * (3 * 3) := rfl
      _ ≤ (p + q) * ((p + q) * (p + q)) :=
          Nat.mul_le_mul hsum (Nat.mul_le_mul hsum hsum)
      _ = (p + q) ^ 3 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  calc 27 = 27 * 1 := by omega
    _ ≤ (p + q) ^ 3 * (p - q) := Nat.mul_le_mul hcube hsub

/-- **Theorem 3(a) (Rationality Obstruction for Unit-Reciprocal Shears):**
    For NO rational `y = p/q > 1` (`0 < q < p`, `gcd(p, q) = 1`) and NO positive integer `k`
    can the parabolic shear strength `c(y) = (y + 1)^3 (y - 1) / y^2` equal `1 / k`.
    In particular, an irrational parameter (such as Doron-Arad & Mossel's quartic `θ` for `k = 6`)
    is strictly unavoidable to reach the unit-reciprocal `SL₂(ℤ)` torsion family `c = 1/k`. -/
theorem no_rational_unit_reciprocal_shear {p q k : Nat}
    (hq : 0 < q) (hlt : q < p) (hcop : Nat.gcd p q = 1) :
    k * ((p + q) ^ 3 * (p - q)) ≠ p ^ 2 * q ^ 2 := by
  intro heq
  have hdiv : (p + q) ^ 3 * (p - q) ∣ p ^ 2 * q ^ 2 := ⟨k, by rw [Nat.mul_comm _ k]; exact heq.symm⟩
  have hgcd : Nat.gcd ((p + q) ^ 3 * (p - q)) (p ^ 2 * q ^ 2) = 1 :=
    shear_strength_coprime (Nat.le_of_lt hlt) hcop
  have hd1 : (p + q) ^ 3 * (p - q) ∣ 1 := by
    rw [← hgcd]
    exact Nat.dvd_gcd (Nat.dvd_refl _) hdiv
  have hle1 : (p + q) ^ 3 * (p - q) ≤ 1 := Nat.le_of_dvd (by omega) hd1
  have hge27 : 27 ≤ (p + q) ^ 3 * (p - q) := shear_strength_num_ge_27 hq hlt
  omega

/-- Non-vacuity witness for Theorem 3(a): the Pythagorean rational `y = 16/9` (`p = 16, q = 9`)
    satisfies all hypotheses, so `c(16/9) ≠ 1/k` for every `k : Nat`. -/
example (k : Nat) : k * ((16 + 9) ^ 3 * (16 - 9)) ≠ 16 ^ 2 * 9 ^ 2 :=
  no_rational_unit_reciprocal_shear (p := 16) (q := 9) (by omega) (by omega) (by decide)

end NBody
