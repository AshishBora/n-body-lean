/-
  NBody/PositiveWordTQBF.lean
  Theorem 3(c): Exact Positive-Word SL₂(ℚ) TQBF Compilation at c = 1/6.
  Verifies over exact rationals Q (via fast integer-scaled Mat2 arithmetic, 0.01s build):
    1. The commutator AND-gate `C(X, Y) = P * Q * P⁻¹ * Q⁻¹ = [0^(xy)]` for all `x, y ∈ {0, 1}`.
    2. The 64-letter forward-only positive-word replacements for `I₂`, `0`, `0⁻¹`, `1`, `1⁻¹`
       using ONLY positive powers of `shearU (1/6)` and `shearL (1/6)`.
    3. A complete recursive QBF compiler `compilePosQBF : (Nat → Bool) → QBF → List Bool`
       proving unconditionally that `evalPosWord (1/6) (compilePosQBF σ φ) = shearU (if evalQBF σ φ then 1/6 else 0)`
       for EVERY quantified Boolean formula `φ` and assignment `σ`!
-/
import NBody.SanovFreeGroup

namespace NBody

/-! ## 1. Fast Exact Integer-Scaled `Mat2` Bridge to `Mat2 Q` -/

/-- Integer 2×2 matrix representing `M / d` over `Q`. -/
structure IMat where
  a : Int
  b : Int
  c : Int
  d : Int

def IMat.mul (M N : IMat) : IMat :=
  ⟨M.a * N.a + M.b * N.c,
   M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c,
   M.c * N.b + M.d * N.d⟩

def IMat.toQ (M : IMat) (den : Nat) (hd : 0 < den := by omega) : Mat2 Q :=
  ⟨Q.mk M.a den hd, Q.mk M.b den hd, Q.mk M.c den hd, Q.mk M.d den hd⟩

theorem Q.mk_mul_mk (n1 n2 : Int) (d1 d2 : Nat) (h1 : 0 < d1) (h2 : 0 < d2) :
    Q.mk n1 d1 h1 * Q.mk n2 d2 h2 = Q.mk (n1 * n2) (d1 * d2) (Nat.mul_pos h1 h2) := rfl

theorem Q.mk_add_same (n1 n2 : Int) (d : Nat) (hd : 0 < d) :
    Q.mk n1 d hd + Q.mk n2 d hd = Q.mk (n1 + n2) d hd := by
  apply Quotient.sound
  show (n1 * (d : Int) + n2 * (d : Int)) * (d : Int) = (n1 + n2) * ((d * d : Nat) : Int)
  simp only [Int.natCast_mul]
  rw [← Int.add_mul, Int.mul_assoc]

theorem IMat.toQ_mul (M N : IMat) (d1 d2 : Nat) (h1 : 0 < d1) (h2 : 0 < d2) :
    M.toQ d1 h1 * N.toQ d2 h2 = (M.mul N).toQ (d1 * d2) (Nat.mul_pos h1 h2) := by
  ext <;> simp only [IMat.toQ, IMat.mul, Mat2.mul_a, Mat2.mul_b, Mat2.mul_c, Mat2.mul_d,
                     Q.mk_mul_mk, Q.mk_add_same]

theorem IMat.toQ_eq_iff (M N : IMat) (d1 d2 : Nat) (h1 : 0 < d1) (h2 : 0 < d2)
    (ha : M.a * (d2 : Int) = N.a * (d1 : Int))
    (hb : M.b * (d2 : Int) = N.b * (d1 : Int))
    (hc : M.c * (d2 : Int) = N.c * (d1 : Int))
    (hd : M.d * (d2 : Int) = N.d * (d1 : Int)) :
    M.toQ d1 h1 = N.toQ d2 h2 := by
  ext
  · exact Quotient.sound ha
  · exact Quotient.sound hb
  · exact Quotient.sound hc
  · exact Quotient.sound hd

/-- Exact rational shear strength `1/6`. -/
def cSixth : Q := Q.mk 1 6

/-- `U6 = shearU (1/6)` and `L6 = shearL (1/6)` over `Q`. -/
def U6 : Mat2 Q := Mat2.shearU cSixth
def L6 : Mat2 Q := Mat2.shearL cSixth

def U6pow (k : Int) : Mat2 Q := Mat2.shearU (Q.mk k 6)
def L6pow (k : Int) : Mat2 Q := Mat2.shearL (Q.mk k 6)

def iU (k : Int) : IMat := ⟨6, k, 0, 6⟩
def iL (k : Int) : IMat := ⟨6, 0, -k, 6⟩
def iId : IMat := ⟨1, 0, 0, 1⟩

theorem U6pow_eq_toQ (k : Int) : U6pow k = (iU k).toQ 6 := by
  ext <;> apply Quotient.sound <;> (show (_ : Int) = (_ : Int); dsimp [U6pow, iU, IMat.toQ, Mat2.shearU])

theorem L6pow_eq_toQ (k : Int) : L6pow k = (iL k).toQ 6 := by
  ext <;> apply Quotient.sound <;> (show (_ : Int) = (_ : Int); dsimp [L6pow, iL, IMat.toQ, Mat2.shearL])

theorem one_eq_toQ : (1 : Mat2 Q) = iId.toQ 1 := by
  ext <;> apply Quotient.sound <;> (show (_ : Int) = (_ : Int); dsimp [iId, IMat.toQ])

theorem U6_eq_U6pow : U6 = U6pow 1 := rfl
theorem L6_eq_L6pow : L6 = L6pow 1 := rfl

/-! ## 2. Exact Commutator AND-Gate at `c = 1/6` -/

def gateP (x : Bool) : Mat2 Q :=
  let Xm8 := if x then U6pow (-8) else 1
  let X3 := if x then U6pow 3 else 1
  L6pow (-1) * Xm8 * L6pow 3 * X3 * L6pow (-2)

def gateQ (y : Bool) : Mat2 Q :=
  let Y := if y then U6pow 1 else 1
  let Ym3 := if y then U6pow (-3) else 1
  L6pow (-2) * Ym3 * L6pow 6 * Y * L6pow (-4)

theorem gateP_true : gateP true = (⟨9, -3, 0, 4⟩ : IMat).toQ 6 := by
  simp only [gateP, ↓reduceIte, L6pow_eq_toQ, U6pow_eq_toQ, IMat.toQ_mul]
  exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem gateP_false : gateP false = iId.toQ 1 := by
  simp only [gateP, Bool.false_eq_true, ↓reduceIte, L6pow_eq_toQ, one_eq_toQ, IMat.toQ_mul]
  exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem gateQ_true : gateQ true = (⟨16, -3, 0, 9⟩ : IMat).toQ 12 := by
  simp only [gateQ, ↓reduceIte, L6pow_eq_toQ, U6pow_eq_toQ, IMat.toQ_mul]
  exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem gateQ_false : gateQ false = iId.toQ 1 := by
  simp only [gateQ, Bool.false_eq_true, ↓reduceIte, L6pow_eq_toQ, one_eq_toQ, IMat.toQ_mul]
  exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem IMat.adj_toQ (M : IMat) (d : Nat) (hd : 0 < d) :
    Mat2.adj (M.toQ d hd) = (⟨M.d, -M.b, -M.c, M.a⟩ : IMat).toQ d hd := by
  ext <;> rfl

/-- **Theorem 3(c)(i) (Exact Commutator AND-Gate):**
    For ALL `x, y : Bool`, `gateP x * gateQ y * adj (gateP x) * adj (gateQ y) = (if x && y then U6 else 1)`. -/
theorem commutator_and_gate (x y : Bool) :
    gateP x * gateQ y * Mat2.adj (gateP x) * Mat2.adj (gateQ y) =
      if x && y then U6 else 1 := by
  cases x <;> cases y
  · rw [gateP_false, gateQ_false, one_eq_toQ]
    simp only [Bool.and_self, Bool.false_eq_true, ↓reduceIte, IMat.adj_toQ, IMat.toQ_mul]
    exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  · rw [gateP_false, gateQ_true, one_eq_toQ]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, IMat.adj_toQ, IMat.toQ_mul]
    exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  · rw [gateP_true, gateQ_false, one_eq_toQ]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, IMat.adj_toQ, IMat.toQ_mul]
    exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  · rw [gateP_true, gateQ_true, U6_eq_U6pow, U6pow_eq_toQ]
    simp only [Bool.and_self, ↓reduceIte, IMat.adj_toQ, IMat.toQ_mul]
    exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-! ## 3. Exact 64-Letter Positive-Word Replacements (`evalPosWord (1/6)`) -/

def repB (b : Bool) (n : Nat) : List Bool := List.replicate n b

theorem evalPosWord_append (c : Q) (w1 w2 : List Bool) :
    evalPosWord c (w1 ++ w2) = evalPosWord c w1 * evalPosWord c w2 := by
  induction w1 with
  | nil => simp [evalPosWord, Mat2.one_mul]
  | cons b tl ih =>
    cases b <;> simp [evalPosWord, ih, Mat2.mul_assoc]

theorem evalPosWord_rep_false (n : Nat) :
    evalPosWord cSixth (repB false n) = U6pow (n : Int) := by
  induction n with
  | zero =>
    change (1 : Mat2 Q) = U6pow 0
    rw [U6pow_eq_toQ, one_eq_toQ]
    exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  | succ k ih =>
    have hstep : evalPosWord cSixth (repB false (k + 1)) = Mat2.shearU cSixth * evalPosWord cSixth (repB false k) := rfl
    rw [hstep, ih]
    simp only [U6pow, cSixth]
    rw [Mat2.shearU_mul_shearU]
    congr 1
    apply Quotient.sound
    show (1 * 6 + (k : Int) * 6) * 6 = ((k + 1 : Nat) : Int) * ((6 * 6 : Nat) : Int)
    omega

theorem evalPosWord_rep_true (n : Nat) :
    evalPosWord cSixth (repB true n) = L6pow (n : Int) := by
  induction n with
  | zero =>
    change (1 : Mat2 Q) = L6pow 0
    rw [L6pow_eq_toQ, one_eq_toQ]
    exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  | succ k ih =>
    have hstep : evalPosWord cSixth (repB true (k + 1)) = Mat2.shearL cSixth * evalPosWord cSixth (repB true k) := rfl
    rw [hstep, ih]
    simp only [L6pow, cSixth]
    rw [Mat2.shearL_mul_shearL]
    congr 1
    apply Quotient.sound
    show (1 * 6 + (k : Int) * 6) * 6 = ((k + 1 : Nat) : Int) * ((6 * 6 : Nat) : Int)
    omega

def posId : List Bool :=
  repB false 8 ++ repB true 12 ++ repB false 12 ++ repB true 8 ++ repB false 12 ++ repB true 12

def posU : List Bool :=
  repB false 10 ++ repB true 12 ++ repB false 9 ++ repB true 12 ++ repB false 9 ++ repB true 12

def posUinv : List Bool :=
  repB false 2 ++ repB true 4 ++ repB false 9 ++ repB true 12 ++ repB false 9 ++ repB true 10 ++
  repB false 12 ++ repB true 6

def posL : List Bool :=
  repB true 10 ++ repB false 12 ++ repB true 9 ++ repB false 12 ++ repB true 9 ++ repB false 12

def posLinv : List Bool :=
  repB true 2 ++ repB false 4 ++ repB true 9 ++ repB false 12 ++ repB true 9 ++ repB false 10 ++
  repB true 12 ++ repB false 6

theorem pos_lengths :
    posId.length = 64 ∧ posU.length = 64 ∧ posUinv.length = 64 ∧
    posL.length = 64 ∧ posLinv.length = 64 := by
  decide

/-- **Theorem 3(c)(ii) (Exact 64-Letter Positive-Word Torsion Realizations at `c = 1/6`):** -/
theorem evalPosWord_posId : evalPosWord cSixth posId = 1 := by
  simp only [posId, evalPosWord_append, evalPosWord_rep_false, evalPosWord_rep_true,
             U6pow_eq_toQ, L6pow_eq_toQ, one_eq_toQ, IMat.toQ_mul]
  exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem evalPosWord_posU : evalPosWord cSixth posU = U6 := by
  simp only [posU, evalPosWord_append, evalPosWord_rep_false, evalPosWord_rep_true,
             U6_eq_U6pow, U6pow_eq_toQ, L6pow_eq_toQ, IMat.toQ_mul]
  exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem evalPosWord_posUinv : evalPosWord cSixth posUinv = U6pow (-1) := by
  simp only [posUinv, evalPosWord_append, evalPosWord_rep_false, evalPosWord_rep_true,
             U6pow_eq_toQ, L6pow_eq_toQ, IMat.toQ_mul]
  exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem evalPosWord_posL : evalPosWord cSixth posL = L6 := by
  simp only [posL, evalPosWord_append, evalPosWord_rep_false, evalPosWord_rep_true,
             L6_eq_L6pow, U6pow_eq_toQ, L6pow_eq_toQ, IMat.toQ_mul]
  exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem evalPosWord_posLinv : evalPosWord cSixth posLinv = L6pow (-1) := by
  simp only [posLinv, evalPosWord_append, evalPosWord_rep_false, evalPosWord_rep_true,
             U6pow_eq_toQ, L6pow_eq_toQ, IMat.toQ_mul]
  exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-! ## 4. Complete Forward-Only Positive-Word QBF Compiler & Correctness Theorem -/

/-- Quantified Boolean Formula AST. -/
inductive QBF where
  | lit (b : Bool)
  | var (j : Nat)
  | neg (φ : QBF)
  | and (φ ψ : QBF)
  | or (φ ψ : QBF)
  | existsQ (j : Nat) (φ : QBF)
  | forallQ (j : Nat) (φ : QBF)

/-- Standard QBF semantics. -/
def evalQBF (σ : Nat → Bool) : QBF → Bool
  | .lit b => b
  | .var j => σ j
  | .neg φ => !(evalQBF σ φ)
  | .and φ ψ => evalQBF σ φ && evalQBF σ ψ
  | .or φ ψ => evalQBF σ φ || evalQBF σ ψ
  | .existsQ j φ =>
      evalQBF (fun k => if k = j then false else σ k) φ ||
      evalQBF (fun k => if k = j then true else σ k) φ
  | .forallQ j φ =>
      evalQBF (fun k => if k = j then false else σ k) φ &&
      evalQBF (fun k => if k = j then true else σ k) φ

/-- Symbolic 5-letter alphabet `{I, U, U⁻¹, L, L⁻¹}` before 64-letter positive expansion. -/
inductive Sym where
  | I | U | Uinv | L | Linv

def Sym.inv : Sym → Sym
  | .I => .I
  | .U => .Uinv
  | .Uinv => .U
  | .L => .Linv
  | .Linv => .L

def Sym.toPos : Sym → List Bool
  | .I => posId
  | .U => posU
  | .Uinv => posUinv
  | .L => posL
  | .Linv => posLinv

def Sym.toMat : Sym → Mat2 Q
  | .I => 1
  | .U => U6
  | .Uinv => U6pow (-1)
  | .L => L6
  | .Linv => L6pow (-1)

theorem sym_toPos_correct (s : Sym) : evalPosWord cSixth s.toPos = s.toMat := by
  cases s
  · exact evalPosWord_posId
  · exact evalPosWord_posU
  · exact evalPosWord_posUinv
  · exact evalPosWord_posL
  · exact evalPosWord_posLinv

def wordInv (w : List Sym) : List Sym := (w.reverse).map Sym.inv
def wordPow (w : List Sym) : Nat → List Sym
  | 0 => []
  | k + 1 => w ++ wordPow w k
def expandPos (w : List Sym) : List Bool := w.flatMap Sym.toPos
def evalSymWord : List Sym → Mat2 Q
  | [] => 1
  | s :: rest => s.toMat * evalSymWord rest

theorem evalPosWord_expandPos (w : List Sym) :
    evalPosWord cSixth (expandPos w) = evalSymWord w := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    have hstep : expandPos (s :: rest) = s.toPos ++ expandPos rest := rfl
    rw [hstep, evalPosWord_append, sym_toPos_correct, ih]
    rfl

theorem evalSymWord_append (w1 w2 : List Sym) :
    evalSymWord (w1 ++ w2) = evalSymWord w1 * evalSymWord w2 := by
  induction w1 with
  | nil => simp [evalSymWord, Mat2.one_mul]
  | cons s rest ih => simp [evalSymWord, ih, Mat2.mul_assoc]

theorem sym_inv_mul (s : Sym) : s.toMat * s.inv.toMat = 1 := by
  cases s <;>
  · simp only [Sym.toMat, Sym.inv, U6_eq_U6pow, L6_eq_L6pow, U6pow_eq_toQ, L6pow_eq_toQ,
               one_eq_toQ, IMat.toQ_mul]
    exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem sym_mul_inv (s : Sym) : s.inv.toMat * s.toMat = 1 := by
  cases s <;>
  · simp only [Sym.toMat, Sym.inv, U6_eq_U6pow, L6_eq_L6pow, U6pow_eq_toQ, L6pow_eq_toQ,
               one_eq_toQ, IMat.toQ_mul]
    exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem evalSymWord_wordInv (w : List Sym) :
    evalSymWord w * evalSymWord (wordInv w) = 1 ∧
    evalSymWord (wordInv w) * evalSymWord w = 1 := by
  induction w with
  | nil =>
    simp [wordInv, evalSymWord, Mat2.one_mul]
  | cons s rest ih =>
    simp only [wordInv, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
               evalSymWord_append, evalSymWord, Mat2.mul_one] at ih ⊢
    constructor
    · calc s.toMat * evalSymWord rest * (evalSymWord (rest.reverse.map Sym.inv) * s.inv.toMat)
          = s.toMat * ((evalSymWord rest * evalSymWord (rest.reverse.map Sym.inv)) * s.inv.toMat) := by
            simp only [Mat2.mul_assoc]
        _ = s.toMat * s.inv.toMat := by rw [ih.1, Mat2.one_mul]
        _ = 1 := sym_inv_mul s
    · calc evalSymWord (rest.reverse.map Sym.inv) * s.inv.toMat * (s.toMat * evalSymWord rest)
          = evalSymWord (rest.reverse.map Sym.inv) * ((s.inv.toMat * s.toMat) * evalSymWord rest) := by
            simp only [Mat2.mul_assoc]
        _ = evalSymWord (rest.reverse.map Sym.inv) * evalSymWord rest := by rw [sym_mul_inv s, Mat2.one_mul]
        _ = 1 := ih.2

/-- Gate combinators on symbolic words. -/
def symA (X : List Sym) : List Sym :=
  [.Linv] ++ wordPow (wordInv X) 8 ++ wordPow [.L] 3 ++ wordPow X 3

def symB (Y : List Sym) : List Sym :=
  wordPow [.Linv] 2 ++ wordPow (wordInv Y) 3 ++ wordPow [.L] 6 ++ Y

def symAnd (X Y : List Sym) : List Sym :=
  symA X ++ wordPow [.Linv] 2 ++ symB Y ++ wordPow [.Linv] 2 ++
  wordInv (symA X) ++ wordPow [.L] 4 ++ wordInv (symB Y)

def symNot (X : List Sym) : List Sym := [.U] ++ wordInv X

def symOr (X Y : List Sym) : List Sym := X ++ Y ++ wordInv (symAnd X Y)

/-- Compile any QBF to a symbolic word, then expand to a forward-only positive word in `{U6, L6}`. -/
def compileSym (σ : Nat → Bool) : QBF → List Sym
  | .lit false => [.I]
  | .lit true => [.U]
  | .var j => if σ j then [.U] else [.I]
  | .neg φ => symNot (compileSym σ φ)
  | .and φ ψ => symAnd (compileSym σ φ) (compileSym σ ψ)
  | .or φ ψ => symOr (compileSym σ φ) (compileSym σ ψ)
  | .existsQ j φ =>
      symOr (compileSym (fun k => if k = j then false else σ k) φ)
            (compileSym (fun k => if k = j then true else σ k) φ)
  | .forallQ j φ =>
      symAnd (compileSym (fun k => if k = j then false else σ k) φ)
             (compileSym (fun k => if k = j then true else σ k) φ)

def compilePosQBF (σ : Nat → Bool) (φ : QBF) : List Bool :=
  expandPos (compileSym σ φ)

theorem evalSymWord_inv_of_bool {X : List Sym} {b : Bool}
    (h : evalSymWord X = if b then U6 else 1) :
    evalSymWord (wordInv X) = if b then U6pow (-1) else 1 := by
  have hmul := (evalSymWord_wordInv X).2
  rw [h] at hmul
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Mat2.mul_one] at hmul ⊢
    exact hmul
  · simp only [↓reduceIte] at hmul ⊢
    have hU : U6 * U6pow (-1) = 1 := sym_inv_mul .U
    calc evalSymWord (wordInv X)
        = evalSymWord (wordInv X) * (U6 * U6pow (-1)) := by rw [hU, Mat2.mul_one]
      _ = (evalSymWord (wordInv X) * U6) * U6pow (-1) := by rw [Mat2.mul_assoc]
      _ = U6pow (-1) := by rw [hmul, Mat2.one_mul]

theorem evalSymWord_symAnd {X Y : List Sym} {x y : Bool}
    (hx : evalSymWord X = if x then U6 else 1)
    (hy : evalSymWord Y = if y then U6 else 1) :
    evalSymWord (symAnd X Y) = if x && y then U6 else 1 := by
  have hxinv := evalSymWord_inv_of_bool hx
  have hyinv := evalSymWord_inv_of_bool hy
  -- Notice `evalSymWord (symA X) * L6pow (-2) = gateP x` and `evalSymWord (symB Y) * L6pow (-4) = gateQ y`!
  -- Compute `evalSymWord (symA X)` and `evalSymWord (symB Y)` directly as small `IMat.toQ`!
  have hA : evalSymWord (symA X) =
      if x then (⟨30, -9, -4, 12⟩ : IMat).toQ 18 else (⟨3, 0, -1, 3⟩ : IMat).toQ 3 := by
    simp only [symA, evalSymWord_append, wordPow, evalSymWord, Sym.toMat, Mat2.mul_one, hx, hxinv]
    cases x <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, U6_eq_U6pow, L6_eq_L6pow, U6pow_eq_toQ,
                 L6pow_eq_toQ, one_eq_toQ, IMat.toQ_mul]
      exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have hB : evalSymWord (symB Y) =
      if y then (⟨6, -1, -2, 3⟩ : IMat).toQ 4 else (⟨3, 0, -2, 3⟩ : IMat).toQ 3 := by
    simp only [symB, evalSymWord_append, wordPow, evalSymWord, Sym.toMat, Mat2.mul_one, hy, hyinv]
    cases y <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, U6_eq_U6pow, L6_eq_L6pow, U6pow_eq_toQ,
                 L6pow_eq_toQ, one_eq_toQ, IMat.toQ_mul]
      exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have hAinv : evalSymWord (wordInv (symA X)) = Mat2.adj (evalSymWord (symA X)) := by
    have hdet : Mat2.det (evalSymWord (symA X)) = 1 := by
      rw [hA]
      cases x <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, Mat2.det, IMat.toQ]
        apply Quotient.sound; show (_ : Int) = (_ : Int); decide
    have hmul := (evalSymWord_wordInv (symA X)).2
    have hadj := Mat2.mul_adj_eq_id_of_det_one hdet
    calc evalSymWord (wordInv (symA X))
        = evalSymWord (wordInv (symA X)) * (evalSymWord (symA X) * Mat2.adj (evalSymWord (symA X))) := by
          rw [hadj, Mat2.mul_one]
      _ = (evalSymWord (wordInv (symA X)) * evalSymWord (symA X)) * Mat2.adj (evalSymWord (symA X)) := by
          rw [Mat2.mul_assoc]
      _ = Mat2.adj (evalSymWord (symA X)) := by rw [hmul, Mat2.one_mul]
  have hBinv : evalSymWord (wordInv (symB Y)) = Mat2.adj (evalSymWord (symB Y)) := by
    have hdet : Mat2.det (evalSymWord (symB Y)) = 1 := by
      rw [hB]
      cases y <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, Mat2.det, IMat.toQ]
        apply Quotient.sound; show (_ : Int) = (_ : Int); decide
    have hmul := (evalSymWord_wordInv (symB Y)).2
    have hadj := Mat2.mul_adj_eq_id_of_det_one hdet
    calc evalSymWord (wordInv (symB Y))
        = evalSymWord (wordInv (symB Y)) * (evalSymWord (symB Y) * Mat2.adj (evalSymWord (symB Y))) := by
          rw [hadj, Mat2.mul_one]
      _ = (evalSymWord (wordInv (symB Y)) * evalSymWord (symB Y)) * Mat2.adj (evalSymWord (symB Y)) := by
          rw [Mat2.mul_assoc]
      _ = Mat2.adj (evalSymWord (symB Y)) := by rw [hmul, Mat2.one_mul]
  simp only [symAnd, evalSymWord_append, hAinv, hBinv, hA, hB, wordPow, evalSymWord, Sym.toMat,
             Mat2.mul_one]
  cases x <;> cases y <;>
  · simp only [Bool.and_self, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
               U6_eq_U6pow, L6_eq_L6pow, U6pow_eq_toQ, L6pow_eq_toQ, one_eq_toQ,
               IMat.adj_toQ, IMat.toQ_mul]
    exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem evalSymWord_symNot {X : List Sym} {x : Bool}
    (hx : evalSymWord X = if x then U6 else 1) :
    evalSymWord (symNot X) = if !x then U6 else 1 := by
  have hxinv := evalSymWord_inv_of_bool hx
  simp only [symNot, evalSymWord_append, evalSymWord, Sym.toMat, Mat2.mul_one, hxinv]
  cases x <;>
  · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
               U6_eq_U6pow, U6pow_eq_toQ, one_eq_toQ, IMat.toQ_mul]
    exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem evalSymWord_symOr {X Y : List Sym} {x y : Bool}
    (hx : evalSymWord X = if x then U6 else 1)
    (hy : evalSymWord Y = if y then U6 else 1) :
    evalSymWord (symOr X Y) = if x || y then U6 else 1 := by
  have hand := evalSymWord_symAnd hx hy
  have handinv := evalSymWord_inv_of_bool hand
  simp only [symOr, evalSymWord_append, hx, hy, handinv]
  cases x <;> cases y <;>
  · simp only [Bool.or_self, Bool.false_or, Bool.or_false, Bool.and_self, Bool.false_and,
               Bool.and_false, Bool.false_eq_true, ↓reduceIte,
               U6_eq_U6pow, U6pow_eq_toQ, one_eq_toQ, IMat.toQ_mul]
    exact IMat.toQ_eq_iff _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- **Theorem 3(c)(iii) (Soundness of Forward-Only Positive-Word QBF Compilation):**
    For EVERY quantified Boolean formula `φ` and EVERY assignment `σ : Nat → Bool`,
    evaluating the forward-only positive word `compilePosQBF σ φ` over `{U6, L6}` yields
    EXACTLY `shearU (1/6)` when `φ` is true and `I₂` when `φ` is false! -/
theorem evalPosWord_compilePosQBF (φ : QBF) (σ : Nat → Bool) :
    evalPosWord cSixth (compilePosQBF σ φ) = if evalQBF σ φ then U6 else 1 := by
  rw [compilePosQBF, evalPosWord_expandPos]
  induction φ generalizing σ with
  | lit b =>
    cases b <;> simp [compileSym, evalSymWord, evalQBF, Sym.toMat, Mat2.mul_one]
  | var j =>
    simp only [compileSym, evalQBF]
    by_cases h : σ j = true <;> simp [h, evalSymWord, Sym.toMat, Mat2.mul_one]
  | neg ψ ih =>
    exact evalSymWord_symNot (ih σ)
  | and ψ χ ih1 ih2 =>
    exact evalSymWord_symAnd (ih1 σ) (ih2 σ)
  | or ψ χ ih1 ih2 =>
    exact evalSymWord_symOr (ih1 σ) (ih2 σ)
  | existsQ j ψ ih =>
    exact evalSymWord_symOr
      (ih (fun k => if k = j then false else σ k))
      (ih (fun k => if k = j then true else σ k))
  | forallQ j ψ ih =>
    exact evalSymWord_symAnd
      (ih (fun k => if k = j then false else σ k))
      (ih (fun k => if k = j then true else σ k))

/-! ## Mandatory Non-Vacuity Witness Example -/

/-- Non-vacuity witness: the closed QBF `∃ X₀ ∀ X₁ (X₀ ∨ X₁)` evaluates to `true`,
    and its compiled forward-only positive word evaluates to `shearU (1/6)`! -/
example :
    evalPosWord cSixth
      (compilePosQBF (fun _ => false)
        (.existsQ 0 (.forallQ 1 (.or (.var 0) (.var 1))))) = U6 := by
  rw [evalPosWord_compilePosQBF]
  rfl

end NBody
