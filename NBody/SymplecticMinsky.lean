/-
  NBody/SymplecticMinsky.lean
  Paper 4, Theorem 1: Exact 4D Symplectic Minsky 2-Counter Machine Universality.
  Embeds an arbitrary Minsky 2-counter machine with exact step-by-step fidelity
  into a piecewise-linear symplectic (det = 1 on both conjugate planes) map on Q^4
  with strictly separated zero-test guard (u = 1 vs u ≤ 1/2, gap = 1/2).
  Zero external dependencies, standard axioms only.
-/
import NBody.Mat2

namespace NBody

/-! ## Minsky 2-Counter Machine Semantics -/

inductive MinskyInstr where
  | inc1 (next : Nat)
  | inc2 (next : Nat)
  | dec1 (zeroNext nonZeroNext : Nat)
  | dec2 (zeroNext nonZeroNext : Nat)
  | halt
  deriving DecidableEq, Repr

structure MinskyConfig where
  q  : Nat
  c1 : Nat
  c2 : Nat
  deriving DecidableEq, Repr

def minskyStep (prog : Nat → MinskyInstr) (cfg : MinskyConfig) : MinskyConfig :=
  match prog cfg.q with
  | .inc1 q' => ⟨q', cfg.c1 + 1, cfg.c2⟩
  | .inc2 q' => ⟨q', cfg.c1, cfg.c2 + 1⟩
  | .dec1 q0 q1 =>
      match cfg.c1 with
      | 0 => ⟨q0, 0, cfg.c2⟩
      | c + 1 => ⟨q1, c, cfg.c2⟩
  | .dec2 q0 q1 =>
      match cfg.c2 with
      | 0 => ⟨q0, cfg.c1, 0⟩
      | c + 1 => ⟨q1, cfg.c1, c⟩
  | .halt => cfg

def minskyRun (prog : Nat → MinskyInstr) : Nat → MinskyConfig → MinskyConfig
  | 0, cfg => cfg
  | t + 1, cfg => minskyRun prog t (minskyStep prog cfg)

/-! ## Exact Dyadic Symplectic Encoding in Q^4 -/

/-- Exact `2^n` in `Q`. -/
def pow2Q (n : Nat) : Q := Q.ofInt (2 ^ n : Nat)

/-- Exact `2^{-n}` in `Q`. -/
def invPow2Q (n : Nat) : Q := Q.mk 1 (2 ^ n) (Nat.two_pow_pos n)

theorem pow2Q_succ (n : Nat) : pow2Q (n + 1) = pow2Q n * Q.mk 2 1 (by omega) := by
  show Q.mk ((2 ^ (n + 1) : Nat) : Int) 1 (by omega) =
       Q.mk ((2 ^ n : Nat) : Int) 1 (by omega) * Q.mk 2 1 (by omega)
  apply Quotient.sound
  show (((2 ^ (n + 1) : Nat) : Int)) * ((1 * 1 : Nat) : Int) =
       (((2 ^ n : Nat) : Int) * 2) * ((1 : Nat) : Int)
  rw [Nat.pow_succ, Int.natCast_mul]
  omega

theorem invPow2Q_succ (n : Nat) : invPow2Q (n + 1) = invPow2Q n * Q.mk 1 2 (by omega) := by
  show Q.mk 1 (2 ^ (n + 1)) (Nat.two_pow_pos (n + 1)) =
       Q.mk 1 (2 ^ n) (Nat.two_pow_pos n) * Q.mk 1 2 (by omega)
  apply Quotient.sound
  show (1 : Int) * ((2 ^ n * 2 : Nat) : Int) = (1 * 1 : Int) * ((2 ^ (n + 1) : Nat) : Int)
  rw [Nat.pow_succ]
  omega

theorem invPow2Q_succ_mul_two (n : Nat) : invPow2Q (n + 1) * Q.mk 2 1 (by omega) = invPow2Q n := by
  show Q.mk 1 (2 ^ (n + 1)) (Nat.two_pow_pos (n + 1)) * Q.mk 2 1 (by omega) =
       Q.mk 1 (2 ^ n) (Nat.two_pow_pos n)
  apply Quotient.sound
  show (1 * 2 : Int) * ((2 ^ n : Nat) : Int) = (1 : Int) * ((2 ^ (n + 1) * 1 : Nat) : Int)
  rw [Nat.pow_succ, Nat.mul_one, Int.natCast_mul]
  omega

theorem pow2Q_succ_mul_half (n : Nat) : pow2Q (n + 1) * Q.mk 1 2 (by omega) = pow2Q n := by
  show Q.mk ((2 ^ (n + 1) : Nat) : Int) 1 (by omega) * Q.mk 1 2 (by omega) =
       Q.mk ((2 ^ n : Nat) : Int) 1 (by omega)
  apply Quotient.sound
  show (((2 ^ (n + 1) : Nat) : Int) * 1) * ((1 : Nat) : Int) =
       ((2 ^ n : Nat) : Int) * ((1 * 2 : Nat) : Int)
  rw [Nat.pow_succ, Int.natCast_mul]
  omega

/-- **Symplectic Action Invariant:** Every encoded counter satisfies `u * p = 1`. -/
theorem invPow2Q_mul_pow2Q (n : Nat) : invPow2Q n * pow2Q n = 1 := by
  show Q.mk 1 (2 ^ n) (Nat.two_pow_pos n) * Q.mk ((2 ^ n : Nat) : Int) 1 (by omega) =
       Q.mk 1 1 (by omega)
  apply Quotient.sound
  show (1 * ((2 ^ n : Nat) : Int)) * ((1 : Nat) : Int) =
       (1 : Int) * ((2 ^ n * 1 : Nat) : Int)
  rw [Nat.mul_one]
  omega

/-- Decidable threshold check `u > 3/4` on `Q`, lifted cleanly via `Quotient.lift`. -/
def qGtThreeFourths : Q → Bool :=
  Quotient.lift
    (fun r : RawQ => decide ((3 : Int) * (r.den : Int) < 4 * r.num))
    (fun a b (hab : a.num * (b.den : Int) = b.num * (a.den : Int)) => by
      dsimp only
      have ha : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos
      have hb : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
      suffices hiff : (3 : Int) * (a.den : Int) < 4 * a.num ↔
                      (3 : Int) * (b.den : Int) < 4 * b.num by
        cases h1 : decide ((3 : Int) * (a.den : Int) < 4 * a.num) <;>
        cases h2 : decide ((3 : Int) * (b.den : Int) < 4 * b.num)
        · rfl
        · exfalso
          have hb' : (3 : Int) * (b.den : Int) < 4 * b.num := of_decide_eq_true h2
          have ha' : (3 : Int) * (a.den : Int) < 4 * a.num := hiff.mpr hb'
          rw [decide_eq_true ha'] at h1; exact Bool.noConfusion h1
        · exfalso
          have ha' : (3 : Int) * (a.den : Int) < 4 * a.num := of_decide_eq_true h1
          have hb' : (3 : Int) * (b.den : Int) < 4 * b.num := hiff.mp ha'
          rw [decide_eq_true hb'] at h2; exact Bool.noConfusion h2
        · rfl
      constructor
      · intro h
        have hmul : ((3 : Int) * (a.den : Int)) * (b.den : Int) <
                    (4 * a.num) * (b.den : Int) := Int.mul_lt_mul_of_pos_right h hb
        have hr : (4 * a.num) * (b.den : Int) = (4 * b.num) * (a.den : Int) := by
          rw [Int.mul_assoc, hab, ← Int.mul_assoc]
        have hl : ((3 : Int) * (a.den : Int)) * (b.den : Int) =
                  ((3 : Int) * (b.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
        rw [hl, hr] at hmul
        exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt ha)
      · intro h
        have hmul : ((3 : Int) * (b.den : Int)) * (a.den : Int) <
                    (4 * b.num) * (a.den : Int) := Int.mul_lt_mul_of_pos_right h ha
        have hr : (4 * b.num) * (a.den : Int) = (4 * a.num) * (b.den : Int) := by
          rw [Int.mul_assoc, hab.symm, ← Int.mul_assoc]
        have hl : ((3 : Int) * (b.den : Int)) * (a.den : Int) =
                  ((3 : Int) * (a.den : Int)) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
        rw [hl, hr] at hmul
        exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hb))

/-- **Zero-Test Guard Separation:** `invPow2Q c > 3/4` iff `c = 0` (exact gap `1 - 1/2 = 1/2`). -/
theorem qGtThreeFourths_invPow2Q_zero : qGtThreeFourths (invPow2Q 0) = true := by
  decide

theorem qGtThreeFourths_invPow2Q_succ (c : Nat) : qGtThreeFourths (invPow2Q (c + 1)) = false := by
  show decide ((3 : Int) * ((2 ^ (c + 1) : Nat) : Int) < 4 * 1) = false
  have hge : 2 ≤ 2 ^ (c + 1) := by
    have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    have h2 : 2 ^ (c + 1) = 2 ^ c * 2 := Nat.pow_succ 2 c
    omega
  apply decide_eq_false
  omega

/-! ## 4D Symplectic Piecewise-Linear Map -/

/-- State in the 4D symplectic Poincaré section `Q^4` indexed by discrete cell `q : Nat`. -/
structure SympState where
  q  : Nat
  u1 : Q
  p1 : Q
  u2 : Q
  p2 : Q

def encodeConfig (cfg : MinskyConfig) : SympState :=
  ⟨cfg.q, invPow2Q cfg.c1, pow2Q cfg.c1, invPow2Q cfg.c2, pow2Q cfg.c2⟩

/-- Piecewise-linear symplectic transition map on `Nat × Q^4`. -/
def sympStep (prog : Nat → MinskyInstr) (s : SympState) : SympState :=
  match prog s.q with
  | .inc1 q' => ⟨q', s.u1 * Q.mk 1 2 (by omega), s.p1 * Q.mk 2 1 (by omega), s.u2, s.p2⟩
  | .inc2 q' => ⟨q', s.u1, s.p1, s.u2 * Q.mk 1 2 (by omega), s.p2 * Q.mk 2 1 (by omega)⟩
  | .dec1 q0 q1 =>
      if qGtThreeFourths s.u1 then ⟨q0, s.u1, s.p1, s.u2, s.p2⟩
      else ⟨q1, s.u1 * Q.mk 2 1 (by omega), s.p1 * Q.mk 1 2 (by omega), s.u2, s.p2⟩
  | .dec2 q0 q1 =>
      if qGtThreeFourths s.u2 then ⟨q0, s.u1, s.p1, s.u2, s.p2⟩
      else ⟨q1, s.u1, s.p1, s.u2 * Q.mk 2 1 (by omega), s.p2 * Q.mk 1 2 (by omega)⟩
  | .halt => s

def sympRun (prog : Nat → MinskyInstr) : Nat → SympState → SympState
  | 0, s => s
  | t + 1, s => sympRun prog t (sympStep prog s)

/-- **Theorem 1(a) (Exact Symplectic Area Preservation):**
    Both hyperbolic scaling Jacobians `diag(1/2, 2)` and `diag(2, 1/2)` have exact
    determinant `1`, preserving the canonical 4D symplectic form `du1 ∧ dp1 + du2 ∧ dp2`. -/
theorem symplectic_branch_det_one :
    Mat2.det (⟨Q.mk 1 2 (by omega), 0, 0, Q.mk 2 1 (by omega)⟩ : Mat2 Q) = 1 ∧
    Mat2.det (⟨Q.mk 2 1 (by omega), 0, 0, Q.mk 1 2 (by omega)⟩ : Mat2 Q) = 1 := by
  constructor
  · show Q.mk 1 2 (by omega) * Q.mk 2 1 (by omega) - (0 : Q) * (0 : Q) = 1
    rw [CommRing.mul_zero, CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
    apply Quotient.sound; rfl
  · show Q.mk 2 1 (by omega) * Q.mk 1 2 (by omega) - (0 : Q) * (0 : Q) = 1
    rw [CommRing.mul_zero, CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
    apply Quotient.sound; rfl

/-- **Theorem 1(b) (Single-Step Exact Minsky Simulation):**
    For EVERY Minsky program `prog` and EVERY configuration `cfg`, one step of the
    4D symplectic piecewise-linear map `sympStep` exactly tracks `minskyStep`. -/
theorem sympStep_simulates_minsky (prog : Nat → MinskyInstr) (cfg : MinskyConfig) :
    sympStep prog (encodeConfig cfg) = encodeConfig (minskyStep prog cfg) := by
  unfold sympStep minskyStep encodeConfig
  cases h : prog cfg.q with
  | inc1 q' =>
    dsimp only
    rw [← invPow2Q_succ, ← pow2Q_succ]
  | inc2 q' =>
    dsimp only
    rw [← invPow2Q_succ, ← pow2Q_succ]
  | dec1 q0 q1 =>
    cases hc1 : cfg.c1 with
    | zero =>
      dsimp only
      rw [qGtThreeFourths_invPow2Q_zero]
      rfl
    | succ c =>
      dsimp only
      rw [qGtThreeFourths_invPow2Q_succ]
      rw [if_neg Bool.false_ne_true, invPow2Q_succ_mul_two, pow2Q_succ_mul_half]
  | dec2 q0 q1 =>
    cases hc2 : cfg.c2 with
    | zero =>
      dsimp only
      rw [qGtThreeFourths_invPow2Q_zero]
      rfl
    | succ c =>
      dsimp only
      rw [qGtThreeFourths_invPow2Q_succ]
      rw [if_neg Bool.false_ne_true, invPow2Q_succ_mul_two, pow2Q_succ_mul_half]
  | halt => rfl

/-- **Theorem 1(c) (Unbounded-Time Exact Minsky Universality):**
    For EVERY Minsky program `prog`, EVERY initial configuration `cfg`, and EVERY time `t : Nat`,
      `sympRun prog t (encodeConfig cfg) = encodeConfig (minskyRun prog t cfg)`. -/
theorem sympRun_simulates_minsky (prog : Nat → MinskyInstr) :
    ∀ t cfg, sympRun prog t (encodeConfig cfg) = encodeConfig (minskyRun prog t cfg) := by
  intro t
  induction t with
  | zero => intro cfg; rfl
  | succ t ih =>
    intro cfg
    show sympRun prog t (sympStep prog (encodeConfig cfg)) =
         encodeConfig (minskyRun prog t (minskyStep prog cfg))
    rw [sympStep_simulates_minsky, ih]

/-! ## Mandatory Non-Vacuity Witness Example -/

/-- Explicit 3-instruction Minsky program: `0: inc1 → 1`, `1: dec1 (2, 1)`, `2: halt`. -/
def demoProg : Nat → MinskyInstr
  | 0 => .inc1 1
  | 1 => .dec1 2 1
  | _ => .halt

/-- Non-vacuity witness: running `demoProg` from `(0, 0, 0)` for 3 steps halts at `(2, 0, 0)`
    and `sympRun` matches `encodeConfig` identically. -/
example : sympRun demoProg 3 (encodeConfig ⟨0, 0, 0⟩) = encodeConfig ⟨2, 0, 0⟩ := by
  rw [sympRun_simulates_minsky]
  rfl

end NBody
