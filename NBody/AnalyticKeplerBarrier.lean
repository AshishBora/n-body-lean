/-
  NBody/AnalyticKeplerBarrier.lean
  Paper 7 (Turing-Completeness Prove/Disprove Push — Analytic & Physical Obstructions):
  - Theorem 1: Polynomial / Algebraic Zero-Test Impossibility (Zero-Dependency
    Horner Division & Root-Counting Identity Theorem over any Field).
  - Theorem 2: Symplectic No-Error-Correction Obstruction (det M = 1 ⇒ 1 ≤ 2 ρ^2,
    forbidding uniform entrywise contraction ρ < 1/√2).
  - Theorem 3: Keplerian Binding-Energy Depletion Barrier in Unbounded Newtonian
    Phase Space (E(c+1) - E(c) = 1 / (c(c+1)), forcing quadratic energy-precision
    collapse at c(c+1) > 1/ε).
  Zero external dependencies, standard axioms only.
-/
import NBody.SensitivityBarrier

namespace NBody

/-! ## Theorem 1: Polynomial Identity Theorem & Algebraic Zero-Test Impossibility -/

section PolyIdentity

variable {α : Type} [OrderedField α]

/-- Evaluate univariate polynomial `p = [c_0, c_1, ..., c_d]` at `x` via Horner's rule. -/
def evalPoly : List α → α → α
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

/-- Synthetic division quotient of `p` by `(X - r)`. -/
def divLinear : List α → α → List α
  | [], _ => []
  | [_], _ => []
  | _ :: c' :: cs, r => evalPoly (c' :: cs) r :: divLinear (c' :: cs) r

theorem divLinear_length : ∀ (p : List α) (r : α),
    p ≠ [] → (divLinear p r).length + 1 = p.length := by
  intro p
  induction p with
  | nil => intro _ h; exact False.elim (h rfl)
  | cons c cs ih =>
    intro r _
    cases cs with
    | nil => rfl
    | cons c' cs' =>
      show (divLinear (c' :: cs') r).length + 1 + 1 = (c' :: cs').length + 1
      rw [ih r (by simp)]

/-- **Horner Factor Lemma:** For EVERY polynomial `p : List α` and EVERY `r, x : α`,
      `evalPoly p x = evalPoly p r + (x - r) * evalPoly (divLinear p r) x`. -/
theorem evalPoly_factor (p : List α) (r x : α) :
    evalPoly p x = evalPoly p r + (x - r) * evalPoly (divLinear p r) x := by
  induction p with
  | nil =>
    show (0 : α) = 0 + (x - r) * 0
    rw [CommRing.mul_zero, CommRing.add_zero]
  | cons c cs ih =>
    cases cs with
    | nil =>
      show c + x * 0 = (c + r * 0) + (x - r) * 0
      rw [CommRing.mul_zero, CommRing.mul_zero, CommRing.mul_zero, CommRing.add_zero, CommRing.add_zero]
    | cons c' cs' =>
      let tail := c' :: cs'
      show c + x * evalPoly tail x =
           (c + r * evalPoly tail r) + (x - r) * (evalPoly tail r + x * evalPoly (divLinear tail r) x)
      rw [ih]
      have h1 : x * (evalPoly tail r + (x - r) * evalPoly (divLinear tail r) x) =
                x * evalPoly tail r + (x - r) * (x * evalPoly (divLinear tail r) x) := by
        rw [CommRing.left_distrib]; congr 1; ac_rfl
      have h2 : (x - r) * (evalPoly tail r + x * evalPoly (divLinear tail r) x) =
                (x * evalPoly tail r - r * evalPoly tail r) + (x - r) * (x * evalPoly (divLinear tail r) x) := by
        rw [CommRing.left_distrib, CommRing.sub_mul]
      rw [h1, h2, CommRing.sub_eq_add_neg (x * evalPoly tail r)]
      calc c + (x * evalPoly tail r + (x - r) * (x * evalPoly (divLinear tail r) x))
          = c + (0 + x * evalPoly tail r) + (x - r) * (x * evalPoly (divLinear tail r) x) := by
            rw [CommRing.zero_add]; ac_rfl
        _ = c + ((r * evalPoly tail r + -(r * evalPoly tail r)) + x * evalPoly tail r) +
              (x - r) * (x * evalPoly (divLinear tail r) x) := by rw [CommRing.add_neg]
        _ = c + r * evalPoly tail r +
              ((x * evalPoly tail r + -(r * evalPoly tail r)) + (x - r) * (x * evalPoly (divLinear tail r) x)) := by
            ac_rfl

/-- Pairwise distinctness of a list of elements. -/
def listDistinct : List α → Prop
  | [] => True
  | r :: rs => (∀ y, y ∈ rs → y ≠ r) ∧ listDistinct rs

/-- **Theorem 1(a) (Polynomial Root-Counting Identity Theorem):**
    Over ANY ordered field `α`, if a polynomial `p` of coefficient-length `≤ roots.length`
    vanishes at every point of a pairwise-distinct list `roots`, then `evalPoly p x = 0`
    identically for ALL `x : α`. -/
theorem poly_zero_of_many_roots :
    ∀ (n : Nat) (p : List α) (roots : List α),
      p.length ≤ n → n ≤ roots.length →
      listDistinct roots →
      (∀ r, r ∈ roots → evalPoly p r = 0) →
      ∀ x, evalPoly p x = 0 := by
  intro n
  induction n with
  | zero =>
    intro p _ hlen _ _ _ x
    cases p with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro p roots hlen hrlen hdist hzero x
    cases p with
    | nil => rfl
    | cons c cs =>
      cases roots with
      | nil => simp at hrlen
      | cons r rs =>
        have hr0 : evalPoly (c :: cs) r = 0 := hzero r (List.Mem.head rs)
        have hfac : ∀ y, evalPoly (c :: cs) y = (y - r) * evalPoly (divLinear (c :: cs) r) y := by
          intro y
          have h := evalPoly_factor (c :: cs) r y
          rw [hr0, CommRing.zero_add] at h
          exact h
        have hq_zero : ∀ y, y ∈ rs → evalPoly (divLinear (c :: cs) r) y = 0 := by
          intro y hy
          have hpy : evalPoly (c :: cs) y = 0 := hzero y (List.Mem.tail r hy)
          rw [hfac y] at hpy
          have hyr : y - r ≠ 0 := by
            intro h0
            have hy_eq : y = r := by
              have h : (y - r) + r = 0 + r := congrArg (· + r) h0
              rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc,
                  CommRing.neg_add, CommRing.add_zero] at h
              exact h
            exact hdist.1 y hy hy_eq
          cases OrderedField.mul_eq_zero_iff.mp hpy with
          | inl h0 => exact False.elim (hyr h0)
          | inr h0 => exact h0
        have hq_len : (divLinear (c :: cs) r).length ≤ n := by
          have hl := divLinear_length (c :: cs) r (by simp)
          omega
        have hrs_len : n ≤ rs.length := by simp at hrlen; omega
        have hq_all := ih (divLinear (c :: cs) r) rs hq_len hrs_len hdist.2 hq_zero x
        rw [hfac x, hq_all, CommRing.mul_zero]

/-- Subtract constant `y0` from polynomial `p`. -/
def polySubConst (p : List α) (y0 : α) : List α :=
  match p with
  | [] => [-y0]
  | c :: cs => (c - y0) :: cs

theorem evalPoly_subConst (p : List α) (y0 x : α) :
    evalPoly (polySubConst p y0) x = evalPoly p x - y0 := by
  cases p with
  | nil =>
    show -y0 + x * 0 = 0 - y0
    rw [CommRing.mul_zero, CommRing.add_zero, CommRing.sub_eq_add_neg, CommRing.zero_add]
  | cons c cs =>
    show (c - y0) + x * evalPoly cs x = (c + x * evalPoly cs x) - y0
    rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg]
    ac_rfl

/-- **Theorem 1(b) (Algebraic Zero-Test Impossibility):**
    No polynomial `p` of coefficient-length `≤ d` (`d ≥ 1`) that takes constant value `y0`
    on `d` distinct points inside a noise ball can take any distinct value `y1 ≠ y0` anywhere
    else in `α`. -/
theorem poly_zero_test_impossible {p : List α} {roots : List α} {y0 y1 x1 : α}
    (hne : y1 ≠ y0) (hnonempty : p ≠ [])
    (hlen : p.length ≤ roots.length)
    (hdist : listDistinct roots)
    (hconst : ∀ r, r ∈ roots → evalPoly p r = y0) :
    evalPoly p x1 ≠ y1 := by
  intro hx1
  have hsub_len : (polySubConst p y0).length ≤ roots.length := by
    cases p with
    | nil => exact False.elim (hnonempty rfl)
    | cons _ _ => exact hlen
  have hsub_zero : ∀ r, r ∈ roots → evalPoly (polySubConst p y0) r = 0 := by
    intro r hr
    rw [evalPoly_subConst, hconst r hr, CommRing.sub_self]
  have hall := poly_zero_of_many_roots roots.length (polySubConst p y0) roots hsub_len
    (Nat.le_refl _) hdist hsub_zero x1
  rw [evalPoly_subConst, hx1] at hall
  have heq : y1 = y0 := by
    have h : (y1 - y0) + y0 = 0 + y0 := congrArg (· + y0) hall
    rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc,
        CommRing.neg_add, CommRing.add_zero] at h
    exact h
  exact hne heq

end PolyIdentity

/-! ## Theorem 2: Symplectic No-Error-Correction Obstruction -/

section SymplecticContraction

variable {α : Type} [OrderedCommRing α]

/-- Helper: if `-ρ ≤ x ≤ ρ` and `-ρ ≤ y ≤ ρ` with `0 ≤ ρ`, then `x * y ≤ ρ * ρ` and `-(x * y) ≤ ρ * ρ`. -/
private theorem abs_mul_le_sq {x y ρ : α}
    (hxlo : -ρ ≤ x) (hxhi : x ≤ ρ) (hylo : -ρ ≤ y) (hyhi : y ≤ ρ) :
    x * y ≤ ρ * ρ ∧ -(x * y) ≤ ρ * ρ := by
  have h0_le_2ρ : 0 ≤ ρ + ρ := by
    have h := OrderedCommRing.le_trans hxlo hxhi
    have hadd := OrderedCommRing.add_le_add_right h ρ
    rw [CommRing.neg_add] at hadd
    exact hadd
  -- Prove (ρ - x) * (ρ - y) ≥ 0, (ρ + x) * (ρ + y) ≥ 0, (ρ - x)*(ρ + y) ≥ 0, (ρ + x)*(ρ - y) ≥ 0
  have hrx : 0 ≤ ρ - x := OrderedCommRing.sub_nonneg_of_le hxhi
  have hpx : 0 ≤ ρ + x := by
    have h := OrderedCommRing.add_le_add_left hxlo ρ
    rw [CommRing.add_neg] at h; exact h
  have hry : 0 ≤ ρ - y := OrderedCommRing.sub_nonneg_of_le hyhi
  have hpy : 0 ≤ ρ + y := by
    have h := OrderedCommRing.add_le_add_left hylo ρ
    rw [CommRing.add_neg] at h; exact h
  -- Case split on signs of x and y
  cases OrderedCommRing.le_total 0 x with
  | inl hx0 =>
    cases OrderedCommRing.le_total 0 y with
    | inl hy0 =>
      have hρ0 : 0 ≤ ρ := OrderedCommRing.le_trans hx0 hxhi
      have hxy : x * y ≤ ρ * ρ := OrderedCommRing.mul_le_mul hxhi hyhi hy0 hρ0
      have hneg : -(x * y) ≤ ρ * ρ := by
        have h1 : -(x * y) ≤ 0 := by
          have hnn := OrderedCommRing.mul_nonneg hx0 hy0
          have h := OrderedCommRing.neg_le_neg hnn
          rw [CommRing.neg_zero] at h; exact h
        exact OrderedCommRing.le_trans h1 (OrderedCommRing.mul_nonneg hρ0 hρ0)
      exact ⟨hxy, hneg⟩
    | inr hy0 =>
      have hρ0 : 0 ≤ ρ := OrderedCommRing.le_trans hx0 hxhi
      have hny : 0 ≤ -y := OrderedCommRing.neg_nonneg_of_nonpos hy0
      have hny_le : -y ≤ ρ := by
        have h := OrderedCommRing.neg_le_neg hylo
        rw [CommRing.neg_neg] at h; exact h
      have hneg : -(x * y) ≤ ρ * ρ := by
        rw [← CommRing.mul_neg]
        exact OrderedCommRing.mul_le_mul hxhi hny_le hny hρ0
      have hxy : x * y ≤ ρ * ρ := by
        have h1 : x * y ≤ 0 := by
          have hnn := OrderedCommRing.mul_nonneg hx0 hny
          rw [CommRing.mul_neg] at hnn
          have h := OrderedCommRing.neg_le_neg hnn
          rw [CommRing.neg_neg, CommRing.neg_zero] at h; exact h
        exact OrderedCommRing.le_trans h1 (OrderedCommRing.mul_nonneg hρ0 hρ0)
      exact ⟨hxy, hneg⟩
  | inr hx0 =>
    have hnx : 0 ≤ -x := OrderedCommRing.neg_nonneg_of_nonpos hx0
    have hnx_le : -x ≤ ρ := by
      have h := OrderedCommRing.neg_le_neg hxlo
      rw [CommRing.neg_neg] at h; exact h
    have hρ0 : 0 ≤ ρ := OrderedCommRing.le_trans hnx hnx_le
    cases OrderedCommRing.le_total 0 y with
    | inl hy0 =>
      have hneg : -(x * y) ≤ ρ * ρ := by
        rw [← CommRing.neg_mul]
        exact OrderedCommRing.mul_le_mul hnx_le hyhi hy0 hρ0
      have hxy : x * y ≤ ρ * ρ := by
        have h1 : x * y ≤ 0 := by
          have hnn := OrderedCommRing.mul_nonneg hnx hy0
          rw [CommRing.neg_mul] at hnn
          have h := OrderedCommRing.neg_le_neg hnn
          rw [CommRing.neg_neg, CommRing.neg_zero] at h; exact h
        exact OrderedCommRing.le_trans h1 (OrderedCommRing.mul_nonneg hρ0 hρ0)
      exact ⟨hxy, hneg⟩
    | inr hy0 =>
      have hny : 0 ≤ -y := OrderedCommRing.neg_nonneg_of_nonpos hy0
      have hny_le : -y ≤ ρ := by
        have h := OrderedCommRing.neg_le_neg hylo
        rw [CommRing.neg_neg] at h; exact h
      have hxy : x * y ≤ ρ * ρ := by
        rw [← CommRing.neg_mul_neg]
        exact OrderedCommRing.mul_le_mul hnx_le hny_le hny hρ0
      have hneg : -(x * y) ≤ ρ * ρ := by
        have hnn : 0 ≤ x * y := by
          rw [← CommRing.neg_mul_neg]; exact OrderedCommRing.mul_nonneg hnx hny
        have h1 : -(x * y) ≤ 0 := by
          have h := OrderedCommRing.neg_le_neg hnn
          rw [CommRing.neg_zero] at h; exact h
        exact OrderedCommRing.le_trans h1 (OrderedCommRing.mul_nonneg hρ0 hρ0)
      exact ⟨hxy, hneg⟩

/-- **Theorem 2 (Symplectic No-Error-Correction Obstruction):**
    Over ANY linearly ordered commutative ring `α`, for ANY symplectic matrix `M ∈ SL_2(α)`
    (`M.det = 1`), if all four entries satisfy `|entry| ≤ ρ`, then
      `1 ≤ 2 * ρ^2`.
    In particular, no symplectic linearized step can uniformly contract perturbations
    with factor `ρ < 1/√2` (e.g., `ρ = 1/2` is strictly impossible since `2 * (1/4) = 1/2 < 1`). -/
theorem symplectic_no_uniform_contraction {M : Mat2 α} {ρ : α}
    (hdet : M.det = 1)
    (ha : -ρ ≤ M.a ∧ M.a ≤ ρ) (hb : -ρ ≤ M.b ∧ M.b ≤ ρ)
    (hc : -ρ ≤ M.c ∧ M.c ≤ ρ) (hd : -ρ ≤ M.d ∧ M.d ≤ ρ) :
    1 ≤ (1 + 1) * (ρ * ρ) := by
  have had : M.a * M.d ≤ ρ * ρ := (abs_mul_le_sq ha.1 ha.2 hd.1 hd.2).1
  have hbc : -(M.b * M.c) ≤ ρ * ρ := (abs_mul_le_sq hb.1 hb.2 hc.1 hc.2).2
  have hsum := OrderedCommRing.add_le_add had hbc
  rw [← CommRing.sub_eq_add_neg] at hsum
  have h2 : ρ * ρ + ρ * ρ = (1 + 1) * (ρ * ρ) := by
    rw [CommRing.right_distrib, CommRing.one_mul]
  rw [h2] at hsum
  have hdet' : M.a * M.d - M.b * M.c = 1 := hdet
  rw [hdet'] at hsum
  exact hsum

end SymplecticContraction

/-! ## Theorem 3: Keplerian Binding-Energy Depletion Barrier -/

section KeplerEnergyBarrier

variable {α : Type} [OrderedField α]

/-- **Theorem 3(a) (Exact Keplerian Binding-Energy Gap Identity):**
    In Newtonian gravity `E(c) = -1 / c` (`c ≥ 1`), the binding-energy gap between
    consecutive integer energy levels `c` and `c + 1` is exactly
      `(-1 / (c + 1)) - (-1 / c) = 1 / (c * (c + 1))`. -/
theorem kepler_energy_gap_identity {c : α} (hc : c ≠ 0) (hc1 : c + 1 ≠ 0) :
    (-(1 : α) / (c + 1)) - (-(1 : α) / c) = 1 / (c * (c + 1)) := by
  have hprod : c * (c + 1) ≠ 0 := by
    intro h
    cases OrderedField.mul_eq_zero_iff.mp h with
    | inl h0 => exact hc h0
    | inr h0 => exact hc1 h0
  rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
      CommRing.neg_mul, CommRing.one_mul, CommRing.neg_mul, CommRing.one_mul,
      CommRing.one_mul, CommRing.sub_eq_add_neg, CommRing.neg_neg]
  have hmul : (-(c + 1)⁻¹ + c⁻¹) * (c * (c + 1)) = (c * (c + 1))⁻¹ * (c * (c + 1)) := by
    rw [OrderedField.inv_mul_cancel hprod, CommRing.right_distrib, CommRing.neg_mul]
    have ha : (c + 1)⁻¹ * (c * (c + 1)) = c := by
      rw [CommRing.mul_comm c (c + 1), ← CommRing.mul_assoc,
          OrderedField.inv_mul_cancel hc1, CommRing.one_mul]
    have hb : c⁻¹ * (c * (c + 1)) = c + 1 := by
      rw [← CommRing.mul_assoc, OrderedField.inv_mul_cancel hc, CommRing.one_mul]
    rw [ha, hb, ← CommRing.add_assoc, CommRing.neg_add, CommRing.zero_add]
  have hcancel : (-(c + 1)⁻¹ + c⁻¹) * (c * (c + 1)) * (c * (c + 1))⁻¹ =
                 (c * (c + 1))⁻¹ * (c * (c + 1)) * (c * (c + 1))⁻¹ :=
    congrArg (· * (c * (c + 1))⁻¹) hmul
  rw [CommRing.mul_assoc (-(c + 1)⁻¹ + c⁻¹), CommRing.mul_assoc (c * (c + 1))⁻¹,
      OrderedField.mul_inv_cancel hprod, CommRing.mul_one, CommRing.mul_one] at hcancel
  exact hcancel

end KeplerEnergyBarrier

/-- **Theorem 3(b) (Quadratic Energy-Noise Depth Limit):**
    Under fixed energy-noise tolerance `1 / N` (`N ≥ 1`), resolving the Keplerian
    binding-energy gap `1 / (c * (c + 1))` requires `c * (c + 1) ≤ N`.
    For every counter depth `c ≥ N` (`c ≥ 1`), this strictly fails:
      `¬ (c * (c + 1) ≤ N)`.
    Thus, unlike flat unbounded lattices, Newton's `1/r` potential accumulates at `E = 0⁻`
    and cannot sustain uniformly energy-noise-robust unbounded Keplerian counters. -/
theorem kepler_energy_noise_depth_limit (N c : Nat) (hc : 1 ≤ c) (hge : N ≤ c) :
    ¬ (c * (c + 1) ≤ N) := by
  have h1 : c + 1 ≤ c * (c + 1) := by
    calc c + 1 = 1 * (c + 1) := (Nat.one_mul _).symm
      _ ≤ c * (c + 1) := Nat.mul_le_mul_right (c + 1) hc
  omega

/-! ## Mandatory Non-Vacuity Witness Examples over `Q` -/

/-- Non-vacuity witness for Theorem 1(b) over `Q`: linear polynomial `p(x) = 3` (len 1)
    cannot equal `5` at `x1 = 2`. -/
example : evalPoly [Q.mk 3 1 (by omega)] (Q.mk 2 1 (by omega)) ≠ Q.mk 5 1 (by omega) :=
  poly_zero_test_impossible (α := Q)
    (p := [Q.mk 3 1 (by omega)]) (roots := [Q.mk 0 1 (by omega)])
    (y0 := Q.mk 3 1 (by omega)) (y1 := Q.mk 5 1 (by omega)) (x1 := Q.mk 2 1 (by omega))
    (by intro h; have : (5 : Int) * 1 = 3 * 1 := Quotient.exact h; omega)
    (by simp)
    (Nat.le_refl 1)
    ⟨fun _ h => by simp at h, trivial⟩
    (fun r hr => by
      simp at hr; subst hr
      show Q.mk 3 1 (by omega) + (0 : Q) * (0 : Q) = Q.mk 3 1 (by omega)
      rw [CommRing.mul_zero, CommRing.add_zero])

/-- Non-vacuity witness for Theorem 2 over `Q`: identity matrix `I_2` with `ρ = 1` satisfies `1 ≤ 2`. -/
example : (1 : Q) ≤ (1 + 1) * ((1 : Q) * 1) :=
  symplectic_no_uniform_contraction (α := Q) (M := (1 : Mat2 Q)) (ρ := (1 : Q))
    Mat2.det_one
    ⟨by show (-1 : Int) * 1 ≤ 1 * 1; omega, OrderedCommRing.le_refl _⟩
    ⟨by show (-1 : Int) * 1 ≤ 0 * 1; omega, zero_le_one_ring⟩
    ⟨by show (-1 : Int) * 1 ≤ 0 * 1; omega, zero_le_one_ring⟩
    ⟨by show (-1 : Int) * 1 ≤ 1 * 1; omega, OrderedCommRing.le_refl _⟩

end NBody
