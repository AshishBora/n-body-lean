/-
  NBody/Algebra.lean
  Zero-dependency algebraic structures (CommRing, Field, LinearOrderedField)
  and an exact rational field `Q` built via Quotient over `Int × {d : Nat // 0 < d}`.
  Standard axioms only (`propext`, `Quot.sound`); zero `native_decide` / `ofReduceBool`.
-/

namespace NBody

/-- Minimal commutative ring class over an arbitrary carrier type. -/
class CommRing (α : Type) extends Add α, Sub α, Neg α, Mul α, Zero α, One α where
  add_assoc : ∀ a b c : α, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : α, a + b = b + a
  zero_add : ∀ a : α, 0 + a = a
  add_neg : ∀ a : α, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : α, a - b = a + (-b)
  mul_assoc : ∀ a b c : α, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : α, a * b = b * a
  one_mul : ∀ a : α, 1 * a = a
  left_distrib : ∀ a b c : α, a * (b + c) = a * b + a * c

namespace CommRing

variable {α : Type} [CommRing α]

theorem add_zero (a : α) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem neg_add (a : α) : (-a) + a = 0 := by
  rw [add_comm, add_neg]

theorem mul_one (a : α) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : α) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : α} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : α) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : α) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : α} (h : a + b = 0) : b = -a := by
  apply add_left_cancel (a := a)
  rw [h, add_neg]

theorem neg_neg (a : α) : -(-a) = a := by
  symm
  exact neg_eq_of_add_eq_zero (neg_add a)

theorem neg_zero : -(0 : α) = 0 := by
  symm
  exact neg_eq_of_add_eq_zero (add_zero 0)

theorem mul_neg (a b : α) : a * (-b) = -(a * b) := by
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : α) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : α) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem neg_add_rev (a b : α) : -(a + b) = (-a) + (-b) := by
  symm
  apply neg_eq_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
      = a + (b + ((-a) + (-b))) := add_assoc _ _ _
    _ = a + (((-a) + (-b)) + b) := by rw [add_comm b]
    _ = a + ((-a) + ((-b) + b)) := by rw [add_assoc]
    _ = a + ((-a) + 0) := by rw [neg_add]
    _ = a + (-a) := by rw [add_zero]
    _ = 0 := add_neg a

theorem sub_self (a : α) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg]

theorem mul_sub (a b c : α) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : α) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

instance : Std.Associative (α := α) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := α) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := α) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := α) (· * ·) := ⟨mul_comm⟩

end CommRing

/-- Minimal field class extending CommRing. -/
class Field (α : Type) extends CommRing α, Inv α, Div α where
  zero_ne_one : (0 : α) ≠ 1
  mul_inv_cancel : ∀ {a : α}, a ≠ 0 → a * a⁻¹ = 1
  div_eq_mul_inv : ∀ a b : α, a / b = a * b⁻¹

namespace Field

variable {α : Type} [Field α]

theorem inv_mul_cancel {a : α} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [CommRing.mul_comm, mul_inv_cancel ha]

theorem mul_eq_zero_iff {a b : α} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (a⁻¹ * ·) h
      rw [← CommRing.mul_assoc, inv_mul_cancel ha, CommRing.one_mul, CommRing.mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact CommRing.zero_mul b
    · exact CommRing.mul_zero a

theorem div_self {a : α} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

theorem mul_div_cancel {a b : α} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [div_eq_mul_inv, CommRing.mul_assoc, mul_inv_cancel hb, CommRing.mul_one]

theorem div_mul_cancel {a b : α} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, CommRing.mul_assoc, inv_mul_cancel hb, CommRing.mul_one]

end Field

/-- Linearly ordered commutative ring (sufficient for Quadratic Bootstrap and Sanov Ping-Pong). -/
class OrderedCommRing (α : Type) extends CommRing α, LE α, LT α where
  le_refl : ∀ a : α, a ≤ a
  le_trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : α}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : α, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : α, a < b ↔ a ≤ b ∧ ¬(b ≤ a)
  add_le_add_left : ∀ {a b : α}, a ≤ b → ∀ c : α, c + a ≤ c + b
  mul_nonneg : ∀ {a b : α}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b

namespace OrderedCommRing

variable {α : Type} [OrderedCommRing α]

theorem lt_of_le_of_lt {a b c : α} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [lt_iff_le_not_le] at hbc ⊢
  refine ⟨le_trans hab hbc.1, fun hca => hbc.2 (le_trans hca hab)⟩

theorem lt_of_lt_of_le {a b c : α} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at hab ⊢
  refine ⟨le_trans hab.1 hbc, fun hca => hab.2 (le_trans hbc hca)⟩

theorem le_of_lt {a b : α} (h : a < b) : a ≤ b :=
  (lt_iff_le_not_le a b).mp h |>.1

theorem ne_of_lt {a b : α} (h : a < b) : a ≠ b := by
  intro heq
  subst heq
  exact ((lt_iff_le_not_le a a).mp h).2 (le_refl a)

theorem add_le_add_right {a b : α} (h : a ≤ b) (c : α) : a + c ≤ b + c := by
  rw [CommRing.add_comm a c, CommRing.add_comm b c]
  exact add_le_add_left h c

theorem add_le_add {a b c d : α} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right hab c) (add_le_add_left hcd b)

theorem sub_nonneg_of_le {a b : α} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := add_le_add_right h (-a)
  rw [CommRing.add_neg, ← CommRing.sub_eq_add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : α} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_right h a
  rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc,
      CommRing.neg_add, CommRing.add_zero] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply le_of_sub_nonneg
  rw [← CommRing.mul_sub]
  exact mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [CommRing.mul_comm a c, CommRing.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul {a b c d : α} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd hb)

theorem neg_nonneg_of_nonpos {a : α} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := sub_nonneg_of_le h
  rw [CommRing.sub_eq_add_neg, CommRing.zero_add] at h1
  exact h1

theorem neg_le_neg {a b : α} (h : a ≤ b) : -b ≤ -a := by
  apply le_of_sub_nonneg
  rw [CommRing.sub_eq_add_neg, CommRing.neg_neg, CommRing.add_comm]
  rw [← CommRing.sub_eq_add_neg]
  exact sub_nonneg_of_le h

theorem add_lt_add_left {a b : α} (h : a < b) (c : α) : c + a < c + b := by
  rw [lt_iff_le_not_le] at h ⊢
  refine ⟨add_le_add_left h.1 c, fun hle => h.2 ?_⟩
  have h1 := add_le_add_left hle (-c)
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.neg_add,
      CommRing.zero_add, CommRing.zero_add] at h1
  exact h1

theorem add_lt_add_right {a b : α} (h : a < b) (c : α) : a + c < b + c := by
  rw [CommRing.add_comm a c, CommRing.add_comm b c]
  exact add_lt_add_left h c

end OrderedCommRing

/-! ## Exact Rational Field `Q` -/

/-- Raw rational representation: numerator `num : Int`, positive denominator `den : Nat`. -/
structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Cross-multiplication equivalence on `RawQ`. -/
def RawQ.equiv (x y : RawQ) : Prop :=
  x.num * (y.den : Int) = y.num * (x.den : Int)

theorem RawQ.equiv_refl (x : RawQ) : RawQ.equiv x x := rfl

theorem RawQ.equiv_symm {x y : RawQ} (h : RawQ.equiv x y) : RawQ.equiv y x := h.symm

theorem RawQ.equiv_trans {x y z : RawQ} (hxy : RawQ.equiv x y) (hyz : RawQ.equiv y z) :
    RawQ.equiv x z := by
  have hy : (y.den : Int) ≠ 0 := by
    have := y.den_pos
    omega
  have h1 : x.num * (z.den : Int) * (y.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
    calc x.num * (z.den : Int) * (y.den : Int)
        = (x.num * (y.den : Int)) * (z.den : Int) := by rw [Int.mul_right_comm]
      _ = (y.num * (x.den : Int)) * (z.den : Int) := by rw [hxy]
      _ = (y.num * (z.den : Int)) * (x.den : Int) := by rw [Int.mul_right_comm]
      _ = (z.num * (y.den : Int)) * (x.den : Int) := by rw [hyz]
      _ = z.num * (x.den : Int) * (y.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hy h1

instance RawQ.setoid : Setoid RawQ where
  r := RawQ.equiv
  iseqv := ⟨RawQ.equiv_refl, RawQ.equiv_symm, RawQ.equiv_trans⟩

/-- The exact rational field `Q`. -/
def Q : Type := Quotient RawQ.setoid

namespace Q

/-- Constructor for `Q` from numerator and positive denominator. -/
def mk (n : Int) (d : Nat) (hd : 0 < d := by omega) : Q :=
  Quotient.mk RawQ.setoid ⟨n, d, hd⟩

/-- Coercion of an integer to `Q`. -/
def ofInt (n : Int) : Q := mk n 1 (by omega)

/-- Coercion of a natural number to `Q`. -/
def ofNat (n : Nat) : Q := ofInt (n : Int)

instance : Zero Q := ⟨ofInt 0⟩
instance : One Q := ⟨ofInt 1⟩
instance (n : Nat) : OfNat Q n := ⟨ofNat n⟩

theorem mk_eq_iff (n1 n2 : Int) (d1 d2 : Nat) (h1 : 0 < d1) (h2 : 0 < d2) :
    mk n1 d1 h1 = mk n2 d2 h2 ↔ n1 * (d2 : Int) = n2 * (d1 : Int) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

def add : Q → Q → Q :=
  Quotient.lift₂
    (fun x y => mk (x.num * (y.den : Int) + y.num * (x.den : Int)) (x.den * y.den)
      (Nat.mul_pos x.den_pos y.den_pos))
    (by
      intro x1 y1 x2 y2 hx hy
      apply Quotient.sound
      show (x1.num * y1.den + y1.num * x1.den) * ((x2.den * y2.den : Nat) : Int) =
           (x2.num * y2.den + y2.num * x2.den) * ((x1.den * y1.den : Nat) : Int)
      simp only [Int.natCast_mul]
      have hx' : x1.num * x2.den = x2.num * x1.den := hx
      have hy' : y1.num * y2.den = y2.num * y1.den := hy
      calc (x1.num * y1.den + y1.num * x1.den) * (x2.den * y2.den)
          = (x1.num * x2.den) * (y1.den * y2.den) + (y1.num * y2.den) * (x1.den * x2.den) := by
            rw [Int.add_mul]; congr 1 <;> ac_rfl
        _ = (x2.num * x1.den) * (y1.den * y2.den) + (y2.num * y1.den) * (x1.den * x2.den) := by
            rw [hx', hy']
        _ = (x2.num * y2.den + y2.num * x2.den) * (x1.den * y1.den) := by
            rw [Int.add_mul]; congr 1 <;> ac_rfl)

def neg : Q → Q :=
  Quotient.lift (fun x => mk (-x.num) x.den x.den_pos)
    (by
      intro x1 x2 hx
      apply Quotient.sound
      show (-x1.num) * x2.den = (-x2.num) * x1.den
      rw [Int.neg_mul, Int.neg_mul, hx])

def sub (a b : Q) : Q := add a (neg b)

def mul : Q → Q → Q :=
  Quotient.lift₂
    (fun x y => mk (x.num * y.num) (x.den * y.den) (Nat.mul_pos x.den_pos y.den_pos))
    (by
      intro x1 y1 x2 y2 hx hy
      apply Quotient.sound
      show (x1.num * y1.num) * ((x2.den * y2.den : Nat) : Int) =
           (x2.num * y2.num) * ((x1.den * y1.den : Nat) : Int)
      simp only [Int.natCast_mul]
      have hx' : x1.num * x2.den = x2.num * x1.den := hx
      have hy' : y1.num * y2.den = y2.num * y1.den := hy
      calc (x1.num * y1.num) * (x2.den * y2.den)
          = (x1.num * x2.den) * (y1.num * y2.den) := by
            rw [Int.mul_assoc, Int.mul_left_comm y1.num, ← Int.mul_assoc]
        _ = (x2.num * x1.den) * (y2.num * y1.den) := by rw [hx', hy']
        _ = (x2.num * y2.num) * (x1.den * y1.den) := by
            rw [Int.mul_assoc, Int.mul_left_comm (x1.den : Int), ← Int.mul_assoc])

def inv : Q → Q :=
  Quotient.lift
    (fun x =>
      if h : x.num = 0 then 0
      else if hp : 0 < x.num then mk (x.den : Int) x.num.toNat (by omega)
      else mk (-(x.den : Int)) (-x.num).toNat (by omega))
    (by
      intro x1 x2 hx
      have hx' : x1.num * x2.den = x2.num * x1.den := hx
      have hd1 : (0 : Int) < x1.den := Int.natCast_pos.mpr x1.den_pos
      have hd2 : (0 : Int) < x2.den := Int.natCast_pos.mpr x2.den_pos
      by_cases h1 : x1.num = 0
      · have h2 : x2.num = 0 := by
          rw [h1, Int.zero_mul] at hx'
          exact (Int.mul_eq_zero.mp hx'.symm).resolve_right (by omega)
        simp [h1, h2]
      · have h2 : x2.num ≠ 0 := by
          intro h2
          rw [h2, Int.zero_mul] at hx'
          exact h1 ((Int.mul_eq_zero.mp hx').resolve_right (by omega))
        by_cases hp1 : 0 < x1.num
        · have hp2 : 0 < x2.num := by
            have hmul : 0 < x1.num * x2.den := Int.mul_pos hp1 hd2
            rw [hx'] at hmul
            by_cases hpos : 0 < x2.num
            · exact hpos
            · have : x2.num * x1.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
              omega
          dsimp only
          rw [dif_neg h1, dif_neg h2, dif_pos hp1, dif_pos hp2]
          apply Quotient.sound
          show (x1.den : Int) * (x2.num.toNat : Int) = (x2.den : Int) * (x1.num.toNat : Int)
          have e1 : (x1.num.toNat : Int) = x1.num := by omega
          have e2 : (x2.num.toNat : Int) = x2.num := by omega
          rw [e1, e2, Int.mul_comm (x1.den : Int), Int.mul_comm (x2.den : Int), hx']
        · have hp2 : ¬(0 < x2.num) := by
            intro hp2
            have hmul : 0 < x2.num * x1.den := Int.mul_pos hp2 hd1
            rw [← hx'] at hmul
            have : x1.num * x2.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
            omega
          dsimp only
          rw [dif_neg h1, dif_neg h2, dif_neg hp1, dif_neg hp2]
          apply Quotient.sound
          show (-(x1.den : Int)) * ((-x2.num).toNat : Int) = (-(x2.den : Int)) * ((-x1.num).toNat : Int)
          have e1 : ((-x1.num).toNat : Int) = -x1.num := by omega
          have e2 : ((-x2.num).toNat : Int) = -x2.num := by omega
          rw [e1, e2, Int.neg_mul_neg, Int.neg_mul_neg,
              Int.mul_comm (x1.den : Int), Int.mul_comm (x2.den : Int), hx'])

def div (a b : Q) : Q := mul a (inv b)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Inv Q := ⟨inv⟩
instance : Div Q := ⟨div⟩

def le : Q → Q → Prop :=
  Quotient.lift₂
    (fun x y => x.num * (y.den : Int) ≤ y.num * (x.den : Int))
    (by
      intro x1 y1 x2 y2 hx hy
      apply propext
      have hx' : x1.num * x2.den = x2.num * x1.den := hx
      have hy' : y1.num * y2.den = y2.num * y1.den := hy
      have hd1 : (0 : Int) < x1.den := Int.natCast_pos.mpr x1.den_pos
      have hd2 : (0 : Int) < y1.den := Int.natCast_pos.mpr y1.den_pos
      have hd3 : (0 : Int) < x2.den := Int.natCast_pos.mpr x2.den_pos
      have hd4 : (0 : Int) < y2.den := Int.natCast_pos.mpr y2.den_pos
      have hpos1 : (0 : Int) < x2.den * y2.den := Int.mul_pos hd3 hd4
      have hpos2 : (0 : Int) < x1.den * y1.den := Int.mul_pos hd1 hd2
      constructor
      · intro h
        have h1 : (x1.num * y1.den) * (x2.den * y2.den) ≤ (y1.num * x1.den) * (x2.den * y2.den) :=
          Int.mul_le_mul_of_nonneg_right h (by omega)
        have lhs : (x1.num * y1.den) * (x2.den * y2.den) = (x2.num * y2.den) * (x1.den * y1.den) := by
          calc (x1.num * y1.den) * (x2.den * y2.den)
              = (x1.num * x2.den) * (y1.den * y2.den) := by ac_rfl
            _ = (x2.num * x1.den) * (y1.den * y2.den) := by rw [hx']
            _ = (x2.num * y2.den) * (x1.den * y1.den) := by ac_rfl
        have rhs : (y1.num * x1.den) * (x2.den * y2.den) = (y2.num * x2.den) * (x1.den * y1.den) := by
          calc (y1.num * x1.den) * (x2.den * y2.den)
              = (y1.num * y2.den) * (x1.den * x2.den) := by ac_rfl
            _ = (y2.num * y1.den) * (x1.den * x2.den) := by rw [hy']
            _ = (y2.num * x2.den) * (x1.den * y1.den) := by ac_rfl
        rw [lhs, rhs] at h1
        exact Int.le_of_mul_le_mul_right h1 hpos2
      · intro h
        have h1 : (x2.num * y2.den) * (x1.den * y1.den) ≤ (y2.num * x2.den) * (x1.den * y1.den) :=
          Int.mul_le_mul_of_nonneg_right h (by omega)
        have lhs : (x2.num * y2.den) * (x1.den * y1.den) = (x1.num * y1.den) * (x2.den * y2.den) := by
          calc (x2.num * y2.den) * (x1.den * y1.den)
              = (x2.num * x1.den) * (y2.den * y1.den) := by ac_rfl
            _ = (x1.num * x2.den) * (y2.den * y1.den) := by rw [← hx']
            _ = (x1.num * y1.den) * (x2.den * y2.den) := by ac_rfl
        have rhs : (y2.num * x2.den) * (x1.den * y1.den) = (y1.num * x1.den) * (x2.den * y2.den) := by
          calc (y2.num * x2.den) * (x1.den * y1.den)
              = (y2.num * y1.den) * (x2.den * x1.den) := by ac_rfl
            _ = (y1.num * y2.den) * (x2.den * x1.den) := by rw [← hy']
            _ = (y1.num * x1.den) * (x2.den * y2.den) := by ac_rfl
        rw [lhs, rhs] at h1
        exact Int.le_of_mul_le_mul_right h1 hpos1)

def lt (a b : Q) : Prop := le a b ∧ ¬ le b a

instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

instance : CommRing Q where
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    show ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den : Nat)) *
         ((x.den * (y.den * z.den) : Nat) : Int) =
         (x.num * (y.den * z.den : Nat) + (y.num * z.den + z.num * y.den) * x.den) *
         (((x.den * y.den) * z.den : Nat) : Int)
    simp only [Int.natCast_mul]
    rw [Int.mul_assoc (x.den : Int) (y.den : Int) (z.den : Int)]
    congr 1
    rw [Int.add_mul, Int.add_mul, Int.add_assoc]
    congr 1
    · ac_rfl
    · congr 1 <;> ac_rfl
  add_comm a b := by
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    apply Quotient.sound
    show (x.num * y.den + y.num * x.den) * ((y.den * x.den : Nat) : Int) =
         (y.num * x.den + x.num * y.den) * ((x.den * y.den : Nat) : Int)
    simp only [Int.natCast_mul]
    rw [Int.add_comm (x.num * y.den), Int.mul_comm (y.den : Int) (x.den : Int)]
  zero_add a := by
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    show (0 * x.den + x.num * 1) * x.den = x.num * ((1 * x.den : Nat) : Int)
    simp [Int.zero_mul, Int.zero_add, Int.mul_one]
  add_neg a := by
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    show (x.num * x.den + (-x.num) * x.den) * 1 = 0 * ((x.den * x.den : Nat) : Int)
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  sub_eq_add_neg _ _ := rfl
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    show ((x.num * y.num) * z.num) * ((x.den * (y.den * z.den) : Nat) : Int) =
         (x.num * (y.num * z.num)) * (((x.den * y.den) * z.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.mul_assoc]
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    apply Quotient.sound
    show (x.num * y.num) * ((y.den * x.den : Nat) : Int) =
         (y.num * x.num) * ((x.den * y.den : Nat) : Int)
    simp only [Int.natCast_mul]
    rw [Int.mul_comm x.num y.num, Int.mul_comm (y.den : Int) (x.den : Int)]
  one_mul a := by
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    show (1 * x.num) * x.den = x.num * ((1 * x.den : Nat) : Int)
    simp [Int.one_mul]
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    show (x.num * (y.num * z.den + z.num * y.den)) * (((x.den * y.den) * (x.den * z.den) : Nat) : Int) =
         ((x.num * y.num) * (x.den * z.den : Nat) + (x.num * z.num) * (x.den * y.den : Nat)) *
         ((x.den * (y.den * z.den) : Nat) : Int)
    simp only [Int.natCast_mul]
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1 <;> ac_rfl

instance : Field Q where
  zero_ne_one := by
    intro h
    have h1 : (0 : Int) * (1 : Nat) = (1 : Int) * (1 : Nat) := Quotient.exact h
    omega
  mul_inv_cancel {a} ha := by
    refine Quotient.inductionOn a (fun x hx => ?_) ha
    have hnz : x.num ≠ 0 := by
      intro h0
      apply hx
      apply Quotient.sound
      show x.num * 1 = 0 * x.den
      omega
    show mul (Quotient.mk RawQ.setoid x) (inv (Quotient.mk RawQ.setoid x)) = 1
    by_cases hp : 0 < x.num
    · have hinv : inv (Quotient.mk RawQ.setoid x) = mk (x.den : Int) x.num.toNat (by omega) := by
        show (if h : x.num = 0 then 0 else if hp : 0 < x.num then mk (x.den : Int) x.num.toNat (by omega) else mk (-(x.den : Int)) (-x.num).toNat (by omega)) = _
        rw [dif_neg hnz, dif_pos hp]
      rw [hinv]
      apply Quotient.sound
      show (x.num * x.den) * 1 = 1 * ((x.den * x.num.toNat : Nat) : Int)
      simp only [Int.natCast_mul, Int.mul_one, Int.one_mul]
      have e : (x.num.toNat : Int) = x.num := by omega
      rw [e, Int.mul_comm]
    · have hinv : inv (Quotient.mk RawQ.setoid x) = mk (-(x.den : Int)) (-x.num).toNat (by omega) := by
        show (if h : x.num = 0 then 0 else if hp : 0 < x.num then mk (x.den : Int) x.num.toNat (by omega) else mk (-(x.den : Int)) (-x.num).toNat (by omega)) = _
        rw [dif_neg hnz, dif_neg hp]
      rw [hinv]
      apply Quotient.sound
      show (x.num * (-(x.den : Int))) * 1 = 1 * ((x.den * (-x.num).toNat : Nat) : Int)
      simp only [Int.natCast_mul, Int.mul_one, Int.one_mul]
      have e : ((-x.num).toNat : Int) = -x.num := by omega
      rw [e, Int.mul_neg, Int.mul_neg, Int.mul_comm]
  div_eq_mul_inv _ _ := rfl

instance : OrderedCommRing Q where
  le_refl a := Quotient.inductionOn a (fun x => Int.le_refl _)
  le_trans {a b c} hab hbc := by
    refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 => ?_) hab hbc
    show x.num * z.den ≤ z.num * x.den
    have hd : (0 : Int) < y.den := Int.natCast_pos.mpr y.den_pos
    have h1' : (x.num * y.den) * z.den ≤ (y.num * x.den) * z.den :=
      Int.mul_le_mul_of_nonneg_right h1 (by omega)
    have h2' : (y.num * z.den) * x.den ≤ (z.num * y.den) * x.den :=
      Int.mul_le_mul_of_nonneg_right h2 (by omega)
    have eq1 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by ac_rfl
    have h3 : (x.num * z.den) * y.den ≤ (z.num * x.den) * y.den := by
      calc (x.num * z.den) * y.den
          = (x.num * y.den) * z.den := by ac_rfl
        _ ≤ (y.num * x.den) * z.den := h1'
        _ = (y.num * z.den) * x.den := eq1
        _ ≤ (z.num * y.den) * x.den := h2'
        _ = (z.num * x.den) * y.den := by ac_rfl
    exact Int.le_of_mul_le_mul_right h3 hd
  le_antisymm {a b} hab hba := by
    refine Quotient.inductionOn₂ a b (fun x y h1 h2 => ?_) hab hba
    apply Quotient.sound
    show x.num * y.den = y.num * x.den
    exact Int.le_antisymm h1 h2
  le_total a b := by
    refine Quotient.inductionOn₂ a b (fun x y => Int.le_total _ _)
  lt_iff_le_not_le _ _ := Iff.rfl
  add_le_add_left {a b} hab c := by
    refine Quotient.inductionOn₃ a b c (fun x y z h => ?_) hab
    show (z.num * x.den + x.num * z.den) * ((z.den * y.den : Nat) : Int) ≤
         (z.num * y.den + y.num * z.den) * ((z.den * x.den : Nat) : Int)
    simp only [Int.natCast_mul]
    rw [Int.add_mul, Int.add_mul]
    have eq1 : z.num * x.den * (z.den * y.den) = z.num * y.den * (z.den * x.den) := by ac_rfl
    rw [eq1]
    apply Int.add_le_add_left
    have hmul : (x.num * y.den) * (z.den * z.den) ≤ (y.num * x.den) * (z.den * z.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg (by omega) (by omega))
    have eL : x.num * z.den * (z.den * y.den) = (x.num * y.den) * (z.den * z.den) := by ac_rfl
    have eR : y.num * z.den * (z.den * x.den) = (y.num * x.den) * (z.den * z.den) := by ac_rfl
    rw [eL, eR]
    exact hmul
  mul_nonneg {a b} ha hb := by
    refine Quotient.inductionOn₂ a b (fun x y h1 h2 => ?_) ha hb
    show 0 * ((x.den * y.den : Nat) : Int) ≤ (x.num * y.num) * 1
    simp only [Int.zero_mul, Int.mul_one]
    have h1' : 0 ≤ x.num := by
      have : (0 : Int) * x.den ≤ x.num * 1 := h1
      omega
    have h2' : 0 ≤ y.num := by
      have : (0 : Int) * y.den ≤ y.num * 1 := h2
      omega
    exact Int.mul_nonneg h1' h2'

end Q
end NBody
