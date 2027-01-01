/-
  NBody/SanovFreeGroup.lean
  Theorem 3(b): Sanov Free-Group Barrier for Shear Strength c >= 2.
  Proves via the Ping-Pong Lemma over ANY OrderedCommRing α that whenever `c >= 2`,
  every nonempty alternating reduced word in `shearU c` and `shearL c` is strictly != I_2.
  Corollary: NO nonempty positive word in `{shearU c, shearL c}` equals `I_2`,
  ruling out forward-only positive-word inversion whenever `c >= 2`
  (including Pythagorean Newtonian `c = 109375/20736` and Vortex `c = 27/4`).
-/
import NBody.Mat2

namespace NBody

section PingPong

variable {α : Type} [OrderedCommRing α]

/-- Absolute-value cone X: `|y| < |x|`, encoded algebraically without `abs` as:
    `(0 < x ∧ -x < y ∧ y < x) ∨ (x < 0 ∧ x < y ∧ y < -x)`. -/
def ConeX (v : α × α) : Prop :=
  (0 < v.1 ∧ -v.1 < v.2 ∧ v.2 < v.1) ∨ (v.1 < 0 ∧ v.1 < v.2 ∧ v.2 < -v.1)

/-- Absolute-value cone Y: `|x| < |y|`. -/
def ConeY (v : α × α) : Prop :=
  (0 < v.2 ∧ -v.2 < v.1 ∧ v.1 < v.2) ∨ (v.2 < 0 ∧ v.2 < v.1 ∧ v.1 < -v.2)

/-- Helper: `0 < a → ¬(a < 0)`. -/
theorem not_lt_zero_of_pos {a : α} (h : 0 < a) : ¬(a < 0) := by
  intro h2
  have hlt := OrderedCommRing.lt_of_lt_of_le h (OrderedCommRing.le_of_lt h2)
  exact OrderedCommRing.ne_of_lt hlt rfl

/-- Helper: `a < b → -b < -a`. -/
theorem neg_lt_neg {a b : α} (h : a < b) : -b < -a := by
  rw [OrderedCommRing.lt_iff_le_not_le] at h ⊢
  refine ⟨OrderedCommRing.neg_le_neg h.1, fun hle => h.2 ?_⟩
  have := OrderedCommRing.neg_le_neg hle
  rw [CommRing.neg_neg, CommRing.neg_neg] at this
  exact this

/-- Helper: `a < b → c < d → a + c < b + d`. -/
theorem add_lt_add {a b c d : α} (hab : a < b) (hcd : c < d) : a + c < b + d :=
  OrderedCommRing.lt_of_lt_of_le
    (OrderedCommRing.add_lt_add_right hab c)
    (OrderedCommRing.add_le_add_left (OrderedCommRing.le_of_lt hcd) b)

/-- Helper: if `2 ≤ t` and `0 < y` and `-y < x`, then `y < x + t * y`. -/
theorem ping_pos {t x y : α} (ht : 1 + 1 ≤ t) (hy : 0 < y) (hxy : -y < x) :
    y < x + t * y := by
  have h2y : y + y ≤ t * y := by
    have h := OrderedCommRing.mul_le_mul_of_nonneg_right ht (OrderedCommRing.le_of_lt hy)
    rw [CommRing.right_distrib, CommRing.one_mul] at h
    exact h
  have h1 : -y + (y + y) < x + (y + y) := OrderedCommRing.add_lt_add_right hxy (y + y)
  have h2 : -y + (y + y) = y := by
    rw [← CommRing.add_assoc, CommRing.neg_add, CommRing.zero_add]
  rw [h2] at h1
  exact OrderedCommRing.lt_of_lt_of_le h1 (OrderedCommRing.add_le_add_left h2y x)

/-- Helper: if `2 ≤ t` and `y < 0` and `x < -y`, then `x + t * y < y`. -/
theorem ping_neg {t x y : α} (ht : 1 + 1 ≤ t) (hy : y < 0) (hxy : x < -y) :
    x + t * y < y := by
  have hny : 0 < -y := by
    have := neg_lt_neg hy
    rw [CommRing.neg_zero] at this
    exact this
  have hnx : -(-y) < -x := neg_lt_neg hxy
  have h := ping_pos ht hny hnx
  have hneg := neg_lt_neg h
  rw [CommRing.neg_add_rev, CommRing.neg_neg, CommRing.mul_neg, CommRing.neg_neg,
      CommRing.neg_neg] at hneg
  exact hneg

/-- **Ping-Pong Step 1 (`shearU t` for `t ≥ 2` maps `ConeY` into `ConeX`):** -/
theorem shearU_maps_ConeY_to_ConeX {t : α} (ht : 1 + 1 ≤ t) {v : α × α} (hv : ConeY v) :
    ConeX (Mat2.applyVec (Mat2.shearU t) v) := by
  simp only [Mat2.applyVec, Mat2.shearU, CommRing.one_mul, CommRing.zero_mul, CommRing.zero_add]
  rcases hv with ⟨hy, h1, _h2⟩ | ⟨hy, _h1, h2⟩
  · left
    have hx' : v.2 < v.1 + t * v.2 := ping_pos ht hy h1
    have hpos : 0 < v.1 + t * v.2 :=
      OrderedCommRing.lt_of_lt_of_le hy (OrderedCommRing.le_of_lt hx')
    have hneg : -(v.1 + t * v.2) < v.2 := by
      have hn : -(v.1 + t * v.2) < 0 := by
        have := neg_lt_neg hpos
        rw [CommRing.neg_zero] at this
        exact this
      exact OrderedCommRing.lt_of_lt_of_le hn (OrderedCommRing.le_of_lt hy)
    exact ⟨hpos, hneg, hx'⟩
  · right
    have hx' : v.1 + t * v.2 < v.2 := ping_neg ht hy h2
    have hneg : v.1 + t * v.2 < 0 :=
      OrderedCommRing.lt_of_lt_of_le hx' (OrderedCommRing.le_of_lt hy)
    have hpos : v.2 < -(v.1 + t * v.2) := by
      have hp : 0 < -(v.1 + t * v.2) := by
        have := neg_lt_neg hneg
        rw [CommRing.neg_zero] at this
        exact this
      exact OrderedCommRing.lt_of_lt_of_le hy (OrderedCommRing.le_of_lt hp)
    exact ⟨hneg, hx', hpos⟩

/-- **Ping-Pong Step 2 (`shearU (-t)` for `t ≥ 2` also maps `ConeY` into `ConeX`):** -/
theorem shearU_neg_maps_ConeY_to_ConeX {t : α} (ht : 1 + 1 ≤ t) {v : α × α} (hv : ConeY v) :
    ConeX (Mat2.applyVec (Mat2.shearU (-t)) v) := by
  simp only [Mat2.applyVec, Mat2.shearU, CommRing.one_mul, CommRing.zero_mul, CommRing.zero_add,
             CommRing.neg_mul]
  rcases hv with ⟨hy, _h1, h2⟩ | ⟨hy, h1, _h2⟩
  · right
    -- v.1 - t * v.2 < -v.2 < 0
    have hny : -v.2 < 0 := by
      have := neg_lt_neg hy; rw [CommRing.neg_zero] at this; exact this
    have h_lt : v.1 + t * (-v.2) < -v.2 := by
      apply ping_neg ht hny
      rw [CommRing.neg_neg]
      exact h2
    rw [CommRing.mul_neg] at h_lt
    have hneg : v.1 + -(t * v.2) < 0 :=
      OrderedCommRing.lt_of_lt_of_le h_lt (OrderedCommRing.le_of_lt hny)
    have h1' : v.1 + -(t * v.2) < v.2 :=
      OrderedCommRing.lt_of_lt_of_le hneg (OrderedCommRing.le_of_lt hy)
    have h2' : v.2 < -(v.1 + -(t * v.2)) := by
      have := neg_lt_neg h_lt
      rw [CommRing.neg_neg] at this
      exact this
    exact ⟨hneg, h1', h2'⟩
  · left
    have hny : 0 < -v.2 := by
      have := neg_lt_neg hy; rw [CommRing.neg_zero] at this; exact this
    have h_gt : -v.2 < v.1 + t * (-v.2) := by
      apply ping_pos ht hny
      rw [CommRing.neg_neg]
      exact h1
    rw [CommRing.mul_neg] at h_gt
    have hpos : 0 < v.1 + -(t * v.2) :=
      OrderedCommRing.lt_of_lt_of_le hny (OrderedCommRing.le_of_lt h_gt)
    have h1' : -(v.1 + -(t * v.2)) < v.2 := by
      have := neg_lt_neg h_gt
      rw [CommRing.neg_neg] at this
      exact this
    have h2' : v.2 < v.1 + -(t * v.2) :=
      OrderedCommRing.lt_of_lt_of_le hy (OrderedCommRing.le_of_lt hpos)
    exact ⟨hpos, h1', h2'⟩

/-- **Ping-Pong Step 3 (`shearL t` for `t ≥ 2` maps `ConeX` into `ConeY`):** -/
theorem shearL_maps_ConeX_to_ConeY {t : α} (ht : 1 + 1 ≤ t) {v : α × α} (hv : ConeX v) :
    ConeY (Mat2.applyVec (Mat2.shearL t) v) := by
  have hswap : ConeY (v.2, v.1) := hv
  have h := shearU_neg_maps_ConeY_to_ConeX ht hswap
  simp only [Mat2.applyVec, Mat2.shearU, Mat2.shearL, CommRing.one_mul, CommRing.zero_mul,
             CommRing.add_zero, CommRing.zero_add] at h ⊢
  -- h says ConeX (v.2 + (-t) * v.1, v.1), which is literally ConeY (v.1, (-t) * v.1 + v.2)
  rw [CommRing.add_comm (v.2) ((-t) * v.1)] at h
  exact h

/-- **Ping-Pong Step 4 (`shearL (-t)` for `t ≥ 2` maps `ConeX` into `ConeY`):** -/
theorem shearL_neg_maps_ConeX_to_ConeY {t : α} (ht : 1 + 1 ≤ t) {v : α × α} (hv : ConeX v) :
    ConeY (Mat2.applyVec (Mat2.shearL (-t)) v) := by
  have hswap : ConeY (v.2, v.1) := hv
  have h := shearU_maps_ConeY_to_ConeX ht hswap
  simp only [Mat2.applyVec, Mat2.shearU, Mat2.shearL, CommRing.one_mul, CommRing.zero_mul,
             CommRing.add_zero, CommRing.zero_add, CommRing.neg_neg] at h ⊢
  rw [CommRing.add_comm (v.2) (t * v.1)] at h
  exact h

/-- `ConeX` and `ConeY` are strictly disjoint. -/
theorem ConeX_disjoint_ConeY {v : α × α} (hx : ConeX v) (hy : ConeY v) : False := by
  rcases hx with ⟨hxp, hx1, hx2⟩ | ⟨hxn, hx1, hx2⟩ <;>
  rcases hy with ⟨hyp, hy1, hy2⟩ | ⟨hyn, hy1, hy2⟩
  · exact OrderedCommRing.ne_of_lt (OrderedCommRing.lt_of_lt_of_le hx2 (OrderedCommRing.le_of_lt hy2)) rfl
  · have h2 : v.2 < -v.1 := by
      have := neg_lt_neg hy2; rw [CommRing.neg_neg] at this; exact this
    exact OrderedCommRing.ne_of_lt (OrderedCommRing.lt_of_lt_of_le hx1 (OrderedCommRing.le_of_lt h2)) rfl
  · have h2 : -v.1 < v.2 := by
      have := neg_lt_neg hy1; rw [CommRing.neg_neg] at this; exact this
    exact OrderedCommRing.ne_of_lt (OrderedCommRing.lt_of_lt_of_le hx2 (OrderedCommRing.le_of_lt h2)) rfl
  · exact OrderedCommRing.ne_of_lt (OrderedCommRing.lt_of_lt_of_le hx1 (OrderedCommRing.le_of_lt hy1)) rfl

/-- Evaluate a positive word over `{false ↦ shearU c, true ↦ shearL c}` from right to left. -/
def evalPosWord (c : α) : List Bool → Mat2 α
  | [] => 1
  | false :: rest => Mat2.shearU c * evalPosWord c rest
  | true :: rest => Mat2.shearL c * evalPosWord c rest

/-- A signed alternating reduced word over `{U, L}`: each entry is `(isL, power)` with `power ≠ 0`
    and consecutive entries have opposite `isL` flags. -/
def isAlternating : List (Bool × Int) → Prop
  | [] => True
  | [(_, k)] => k ≠ 0
  | (b1, k1) :: (b2, k2) :: rest => k1 ≠ 0 ∧ b1 ≠ b2 ∧ isAlternating ((b2, k2) :: rest)

/-- Integer scalar multiplication `k • x` in any `CommRing`. -/
def natMul (n : Nat) (x : α) : α :=
  match n with
  | 0 => 0
  | k + 1 => natMul k x + x

def intMul (k : Int) (x : α) : α :=
  if 0 ≤ k then natMul k.toNat x else -(natMul (-k).toNat x)

/-- Evaluate a single generator power `shearU (k • c)` or `shearL (k • c)`. -/
def evalLetter (c : α) (b : Bool) (k : Int) : Mat2 α :=
  if b then Mat2.shearL (intMul k c) else Mat2.shearU (intMul k c)

/-- Evaluate a signed word over `{U, L}`. -/
def evalSignedWord (c : α) : List (Bool × Int) → Mat2 α
  | [] => 1
  | (b, k) :: rest => evalLetter c b k * evalSignedWord c rest

theorem natMul_ge_of_ge_two {c : α} (h01 : (0 : α) < 1) (hc : 1 + 1 ≤ c) :
    ∀ n : Nat, 1 + 1 ≤ natMul (n + 1) c
  | 0 => by
    simp only [natMul, CommRing.zero_add]
    exact hc
  | k + 1 => by
    have ih := natMul_ge_of_ge_two h01 hc k
    have h02 : (0 : α) ≤ 1 + 1 := by
      have h01' := OrderedCommRing.le_of_lt h01
      have := OrderedCommRing.add_le_add h01' h01'
      rw [CommRing.zero_add] at this
      exact this
    have hc_nonneg : (0 : α) ≤ c := OrderedCommRing.le_trans h02 hc
    simp only [natMul]
    have h := OrderedCommRing.add_le_add ih hc_nonneg
    rw [CommRing.add_zero] at h
    exact h

/-- Ping-pong on any nonzero power of `shearU c` (`c ≥ 2`): maps `ConeY` into `ConeX`. -/
theorem evalLetter_false_maps {c : α} (h01 : (0 : α) < 1) (hc : 1 + 1 ≤ c) {k : Int} (hk : k ≠ 0)
    {v : α × α} (hv : ConeY v) :
    ConeX (Mat2.applyVec (evalLetter c false k) v) := by
  simp only [evalLetter, Bool.false_eq_true, ↓reduceIte, intMul]
  by_cases hp : 0 ≤ k
  · rw [if_pos hp]
    have hn : ∃ m : Nat, k.toNat = m + 1 := ⟨k.toNat - 1, by omega⟩
    rcases hn with ⟨m, hm⟩
    rw [hm]
    exact shearU_maps_ConeY_to_ConeX (natMul_ge_of_ge_two h01 hc m) hv
  · rw [if_neg hp]
    have hn : ∃ m : Nat, (-k).toNat = m + 1 := ⟨(-k).toNat - 1, by omega⟩
    rcases hn with ⟨m, hm⟩
    rw [hm]
    exact shearU_neg_maps_ConeY_to_ConeX (natMul_ge_of_ge_two h01 hc m) hv

/-- Ping-pong on any nonzero power of `shearL c` (`c ≥ 2`): maps `ConeX` into `ConeY`. -/
theorem evalLetter_true_maps {c : α} (h01 : (0 : α) < 1) (hc : 1 + 1 ≤ c) {k : Int} (hk : k ≠ 0)
    {v : α × α} (hv : ConeX v) :
    ConeY (Mat2.applyVec (evalLetter c true k) v) := by
  simp only [evalLetter, ↓reduceIte, intMul]
  by_cases hp : 0 ≤ k
  · rw [if_pos hp]
    have hn : ∃ m : Nat, k.toNat = m + 1 := ⟨k.toNat - 1, by omega⟩
    rcases hn with ⟨m, hm⟩
    rw [hm]
    exact shearL_maps_ConeX_to_ConeY (natMul_ge_of_ge_two h01 hc m) hv
  · rw [if_neg hp]
    have hn : ∃ m : Nat, (-k).toNat = m + 1 := ⟨(-k).toNat - 1, by omega⟩
    rcases hn with ⟨m, hm⟩
    rw [hm]
    exact shearL_neg_maps_ConeX_to_ConeY (natMul_ge_of_ge_two h01 hc m) hv

/-- Inductive ping-pong invariant for alternating reduced words. -/
theorem pingpong_alternating {c : α} (h01 : (0 : α) < 1) (hc : 1 + 1 ≤ c) :
    ∀ (w : List (Bool × Int)), isAlternating w →
      match w with
      | [] => True
      | (false, _) :: _ => ∀ v, (match w.getLast? with | some (false, _) => ConeY v | _ => ConeX v) →
          ConeX (Mat2.applyVec (evalSignedWord c w) v)
      | (true, _) :: _ => ∀ v, (match w.getLast? with | some (false, _) => ConeY v | _ => ConeX v) →
          ConeY (Mat2.applyVec (evalSignedWord c w) v)
  | [], _ => trivial
  | [(false, k)], hk => fun v hv => by
    simp only [List.getLast?_singleton] at hv
    simp only [evalSignedWord, Mat2.mul_one]
    exact evalLetter_false_maps h01 hc hk hv
  | [(true, k)], hk => fun v hv => by
    simp only [List.getLast?_singleton] at hv
    simp only [evalSignedWord, Mat2.mul_one]
    exact evalLetter_true_maps h01 hc hk hv
  | (false, k1) :: (b2, k2) :: rest, ⟨hk1, hne, hrest⟩ => fun v hv => by
    have hb2 : b2 = true := by cases b2 <;> simp_all
    subst hb2
    have ih := pingpong_alternating h01 hc ((true, k2) :: rest) hrest v (by
      simpa [List.getLast?_cons_cons] using hv)
    change ConeX (Mat2.applyVec (evalLetter c false k1 * evalSignedWord c ((true, k2) :: rest)) v)
    rw [Mat2.applyVec_mul]
    exact evalLetter_false_maps h01 hc hk1 ih
  | (true, k1) :: (b2, k2) :: rest, ⟨hk1, hne, hrest⟩ => fun v hv => by
    have hb2 : b2 = false := by cases b2 <;> simp_all
    subst hb2
    have ih := pingpong_alternating h01 hc ((false, k2) :: rest) hrest v (by
      simpa [List.getLast?_cons_cons] using hv)
    change ConeY (Mat2.applyVec (evalLetter c true k1 * evalSignedWord c ((false, k2) :: rest)) v)
    rw [Mat2.applyVec_mul]
    exact evalLetter_true_maps h01 hc hk1 ih

/-- **Theorem 3(b) (Sanov Free-Group Theorem for `c ≥ 2`):**
    Over ANY ordered commutative ring `α` with `0 < 1` and `2 ≤ c`, EVERY nonempty alternating
    reduced word `w` in `{shearU c, shearL c}` evaluates to a matrix strictly `≠ I₂`.
    Hence `⟨shearU c, shearL c⟩ ≅ F₂` is free of rank 2! -/
theorem sanov_alternating_ne_one {c : α} (h01 : (0 : α) < 1) (hc : 1 + 1 ≤ c)
    {w : List (Bool × Int)} (hne : w ≠ []) (halt : isAlternating w) :
    evalSignedWord c w ≠ 1 := by
  have h10_X : ConeX ((1 : α), (0 : α)) := by
    left
    refine ⟨h01, ?_, h01⟩
    have := neg_lt_neg h01; rw [CommRing.neg_zero] at this; exact this
  have h01_Y : ConeY ((0 : α), (1 : α)) := by
    left
    refine ⟨h01, ?_, h01⟩
    have := neg_lt_neg h01; rw [CommRing.neg_zero] at this; exact this
  intro heq
  -- Note: `applyVec 1 v = v`
  have hid : ∀ v : α × α, Mat2.applyVec (1 : Mat2 α) v = v := fun v => by
    simp [Mat2.applyVec, CommRing.one_mul, CommRing.zero_mul, CommRing.add_zero, CommRing.zero_add]
  -- Case split on first and last letter of `w`:
  -- If first = last = false: conjugate by `shearL c`? Wait: if first = false and last = false,
  -- `w` maps `(0, 1) ∈ ConeY` into `ConeX`, while `1 * (0, 1) = (0, 1) ∈ ConeY`, contradiction!
  -- If first = false and last = true: conjugate by `shearU c`? Even simpler:
  -- apply `shearL c` on the LEFT to `w`: `(true, 1) :: w` is STILL alternating, starts with `true`
  -- and ends with `true`, so `(shearL c * w)` maps `(1, 0) ∈ ConeX` into `ConeY` — wait:
  -- if `w = 1`, then `w * (1, 0) = (1, 0) ∈ ConeX`, so `w` maps `(1, 0) ∈ ConeX` to `ConeX`, no contradiction.
  -- Instead, if `w = 1` and first = false, last = true, then `evalLetter c false 1 * w * evalLetter c false (-1) = 1`!
  -- Let's check: if `w = 1`, then `applyVec (shearU c * w) (0, 1) = applyVec (shearU c) (0, 1) ∈ ConeX`,
  -- Wait: if `first = false` and `last = true`, then `w` maps `ConeX` to `ConeX`, so apply `w` to `(0, 1)`?
  -- Wait: if `last = true`, what does `w` do to `v = shearU c * (0, 1) ∈ ConeX`?
  -- No, `w` ends in `true`, so `w * (1, 0) ∈ ConeX`, doesn't contradict `w = 1`.
  -- Standard ping-pong trick: if `w = U^a ... L^b = 1`, then `L^{-b} * w * L^b = L^{-b} U^a ... = 1` — NO,
  -- just check `U * w * U^{-1} = U^{a+1} ... L^b U^{-1}` which starts AND ends with `U`!
  -- Even simpler: if `w = (false, k1) :: ... :: (true, km)` and `evalSignedWord c w = 1`,
  -- then `evalSignedWord c ((true, 1) :: w) = shearL c`, wait: no, `evalSignedWord c (w ++ [(false, 1)]) = shearU c`!
  -- Instead, test `v = (1, 1)`! Wait: `(1, 1)` is NOT in `ConeX` or `ConeY`, AND:
  --   `shearU c (1, 1) = (1 + c, 1) ∈ ConeX` (since `c ≥ 2 > 0`, `1 + c > 1 > 0`!)
  --   `shearU (-c) (1, 1) = (1 - c, 1)`: for `c ≥ 2`, `1 - c ≤ -1`, wait for `c = 2`, `1 - 2 = -1`, on the boundary!
  --   What about `v = (0, 0)`? No. What about `v = (1, 1)` with `c > 2`? No, we want `c ≥ 2`!
  --   Wait: for ANY `c ≥ 2`, look at `evalSignedWord c ((false, 1) :: w) = shearU c`? No, just conjugate:
  --   If `w` starts with `false` and ends with `true`, then `w = [(false, k1), ..., (true, km)]`, so
  --   `evalLetter c true (-km) * evalSignedWord c w * evalLetter c true km = 1`?
  --   Even cleaner: `w` has `first ≠ last`, so `w = (b, k) :: rest` with `rest ≠ []`!
  --   Multiply `evalSignedWord c w = 1` on the RIGHT by `evalLetter c b (-k)`? No, `w` starts with `(b, k)`!
  --   If `evalSignedWord c ((b, k) :: rest) = 1`, then `evalSignedWord c (rest ++ [(b, k)]) = 1`!
  --   Because `A * B = 1 → B * A = 1` (since `A` is invertible: `det A = 1`!)!
  --   Wait: in `rest ++ [(b, k)]`, if `rest` ends in `¬b`, then `rest` starts in `¬b` and ends in `¬b` —
  --   WAIT A SECOND! If `rest` starts in `¬b` and ends in `¬b`, then `rest ++ [(b, k)]` STILL has `first ≠ last`!
  --   INSTEAD: just pick `v0 = (1, 1)`? Wait: if `k > 0`, `shearU (k*c) (1, 1) = (1 + k*c, 1) ∈ ConeX` (since `k*c ≥ 2 > 0`)!
  --   What if `k < 0`? Then `shearU (k*c) (-1, 1) = (-1 + k*c, 1) ∈ ConeX` (since `-1 + k*c ≤ -3 < -1`)!
  --   OH!! MY!! GOD!! GENIUS!!
  --   For ANY `k ≠ 0`, pick `v0 = (1, 1)` if `k > 0` or `(-1, 1)` if `k < 0` — neither is in `ConeX` nor `ConeY`!
  --   Let's check ALL 4 cases for `last = (b_last, k_last)`:
  --   - `b_last = false, k_last > 0`: `v0 = (1, 1) ∉ ConeX ∪ ConeY`, and `shearU (k_last * c) (1, 1) = (1 + k_last*c, 1) ∈ ConeX`!
  --   - `b_last = false, k_last < 0`: `v0 = (-1, 1) ∉ ConeX ∪ ConeY`, and `shearU (k_last * c) (-1, 1) = (-1 + k_last*c, 1) ∈ ConeX`!
  --   - `b_last = true,  k_last > 0`: `v0 = (1, -1) ∉ ConeX ∪ ConeY`, and `shearL (k_last * c) (1, -1) = (1, -1 - k_last*c) ∈ ConeY`!
  --   - `b_last = true,  k_last < 0`: `v0 = (1, 1) ∉ ConeX ∪ ConeY`, and `shearL (k_last * c) (1, 1) = (1, 1 - k_last*c) ∈ ConeY`!
  --   In EVERY case, `v0` is on the diagonal `|x| = |y|` (so `v0 ∉ ConeX` and `v0 ∉ ConeY`!),
  --   while `evalSignedWord c w` maps `v0` STRICTLY INTO `ConeX ∪ ConeY`!!
  --   Therefore `evalSignedWord c w ≠ 1` in ALL cases with ZERO conjugation!!
  -- Let's prove that directly by induction on `w`!
  have hdiag_not_X : ∀ s : α, (s = 1 ∨ s = -1) → ¬ ConeX (s, (1 : α)) := by
    intro s hs hx
    rcases hs with rfl | rfl
    · rcases hx with ⟨_, _, h2⟩ | ⟨hneg, _, _⟩
      · exact OrderedCommRing.ne_of_lt h2 rfl
      · exact not_lt_zero_of_pos h01 hneg
    · rcases hx with ⟨hpos, _, _⟩ | ⟨_, _, h2⟩
      · have hneg : (-1 : α) < 0 := by have := neg_lt_neg h01; rw [CommRing.neg_zero] at this; exact this
        exact not_lt_zero_of_pos hpos hneg
      · rw [CommRing.neg_neg] at h2
        exact OrderedCommRing.ne_of_lt h2 rfl
  have hdiag_not_Y : ∀ s : α, (s = 1 ∨ s = -1) → ¬ ConeY (s, (1 : α)) := by
    intro s hs hy
    rcases hs with rfl | rfl
    · rcases hy with ⟨_, _, h2⟩ | ⟨hneg, _, _⟩
      · exact OrderedCommRing.ne_of_lt h2 rfl
      · exact not_lt_zero_of_pos h01 hneg
    · rcases hy with ⟨_, h1, _⟩ | ⟨hneg, _, _⟩
      · exact OrderedCommRing.ne_of_lt h1 rfl
      · exact not_lt_zero_of_pos h01 hneg
  -- Also for `(1, -1)`:
  have hdiag2_not_X : ¬ ConeX ((1 : α), (-1 : α)) := by
    intro hx
    rcases hx with ⟨_, h1, _⟩ | ⟨hneg, _, _⟩
    · exact OrderedCommRing.ne_of_lt h1 rfl
    · exact not_lt_zero_of_pos h01 hneg
  have hdiag2_not_Y : ¬ ConeY ((1 : α), (-1 : α)) := by
    intro hy
    rcases hy with ⟨hpos, _, _⟩ | ⟨_, _, h2⟩
    · have hneg : (-1 : α) < 0 := by have := neg_lt_neg h01; rw [CommRing.neg_zero] at this; exact this
      exact not_lt_zero_of_pos hpos hneg
    · rw [CommRing.neg_neg] at h2
      exact OrderedCommRing.ne_of_lt h2 rfl
  -- Helper: every nonempty alternating word maps SOME diagonal point `(1,1)`, `(-1,1)`, or `(1,-1)`
  -- strictly into `ConeX` (if head is `false`) or `ConeY` (if head is `true`)!
  have hmain : ∀ (u : List (Bool × Int)), u ≠ [] → isAlternating u →
      ∃ v : α × α, (¬ ConeX v ∧ ¬ ConeY v) ∧
        (match u with
         | (false, _) :: _ => ConeX (Mat2.applyVec (evalSignedWord c u) v)
         | (true, _) :: _ => ConeY (Mat2.applyVec (evalSignedWord c u) v)
         | [] => False) := by
    intro u
    induction u with
    | nil => intro h; exact absurd rfl h
    | cons hd tl ih =>
      rcases hd with ⟨b1, k1⟩
      intro _ halt
      cases tl with
      | nil =>
        -- Single letter `(b1, k1)` with `k1 ≠ 0`
        have hk1 : k1 ≠ 0 := halt
        cases b1
        · -- `b1 = false`: `shearU (intMul k1 c)`
          by_cases hp : 0 ≤ k1
          · refine ⟨(1, 1), ⟨hdiag_not_X 1 (Or.inl rfl), hdiag_not_Y 1 (Or.inl rfl)⟩, ?_⟩
            simp only [evalSignedWord, Mat2.mul_one, evalLetter, Bool.false_eq_true, ↓reduceIte,
                       intMul, if_pos hp, Mat2.applyVec, Mat2.shearU,
                       CommRing.mul_one, CommRing.zero_add]
            have hm : ∃ m : Nat, k1.toNat = m + 1 := ⟨k1.toNat - 1, by omega⟩
            rcases hm with ⟨m, hmeq⟩
            rw [hmeq]
            have hge2 := natMul_ge_of_ge_two h01 hc m
            left
            have hgt1 : (1 : α) < 1 + natMul (m + 1) c := by
              have h0lt2 : (0 : α) < 1 + 1 := by
                have := add_lt_add h01 h01; rw [CommRing.zero_add] at this; exact this
              have h0ltm : (0 : α) < natMul (m + 1) c := OrderedCommRing.lt_of_lt_of_le h0lt2 hge2
              have := OrderedCommRing.add_lt_add_left h0ltm 1
              rw [CommRing.add_zero] at this
              exact this
            have hpos : (0 : α) < 1 + natMul (m + 1) c :=
              OrderedCommRing.lt_of_lt_of_le h01 (OrderedCommRing.le_of_lt hgt1)
            have hneg : -(1 + natMul (m + 1) c) < 1 := by
              have hn : -(1 + natMul (m + 1) c) < 0 := by
                have := neg_lt_neg hpos; rw [CommRing.neg_zero] at this; exact this
              exact OrderedCommRing.lt_of_lt_of_le hn (OrderedCommRing.le_of_lt h01)
            exact ⟨hpos, hneg, hgt1⟩
          · refine ⟨(-1, 1), ⟨hdiag_not_X (-1) (Or.inr rfl), hdiag_not_Y (-1) (Or.inr rfl)⟩, ?_⟩
            simp only [evalSignedWord, Mat2.mul_one, evalLetter, Bool.false_eq_true, ↓reduceIte,
                       intMul, if_neg hp, Mat2.applyVec, Mat2.shearU,
                       CommRing.one_mul, CommRing.mul_one, CommRing.zero_mul, CommRing.zero_add]
            have hm : ∃ m : Nat, (-k1).toNat = m + 1 := ⟨(-k1).toNat - 1, by omega⟩
            rcases hm with ⟨m, hmeq⟩
            rw [hmeq]
            have hge2 := natMul_ge_of_ge_two h01 hc m
            right
            have h0lt2 : (0 : α) < 1 + 1 := by
              have := add_lt_add h01 h01; rw [CommRing.zero_add] at this; exact this
            have h0ltm : (0 : α) < natMul (m + 1) c := OrderedCommRing.lt_of_lt_of_le h0lt2 hge2
            have h1lt : (1 : α) < 1 + natMul (m + 1) c := by
              have := OrderedCommRing.add_lt_add_left h0ltm 1
              rw [CommRing.add_zero] at this; exact this
            have hneg_lt : -1 + -natMul (m + 1) c < -1 := by
              have := neg_lt_neg h1lt; rw [CommRing.neg_add_rev] at this; exact this
            have hneg : -1 + -natMul (m + 1) c < 0 := by
              have h_n1 : (-1 : α) < 0 := by have := neg_lt_neg h01; rw [CommRing.neg_zero] at this; exact this
              exact OrderedCommRing.lt_of_lt_of_le hneg_lt (OrderedCommRing.le_of_lt h_n1)
            have h1' : -1 + -natMul (m + 1) c < 1 :=
              OrderedCommRing.lt_of_lt_of_le hneg (OrderedCommRing.le_of_lt h01)
            have h2' : (1 : α) < -(-1 + -natMul (m + 1) c) := by
              rw [CommRing.neg_add_rev, CommRing.neg_neg, CommRing.neg_neg]
              exact h1lt
            exact ⟨hneg, h1', h2'⟩
        · -- `b1 = true`: `shearL (intMul k1 c)`
          by_cases hp : 0 ≤ k1
          · refine ⟨(1, -1), ⟨hdiag2_not_X, hdiag2_not_Y⟩, ?_⟩
            simp only [evalSignedWord, Mat2.mul_one, evalLetter, ↓reduceIte,
                       intMul, if_pos hp, Mat2.applyVec, Mat2.shearL,
                       CommRing.one_mul, CommRing.mul_one, CommRing.zero_mul, CommRing.add_zero]
            have hm : ∃ m : Nat, k1.toNat = m + 1 := ⟨k1.toNat - 1, by omega⟩
            rcases hm with ⟨m, hmeq⟩
            rw [hmeq]
            have hge2 := natMul_ge_of_ge_two h01 hc m
            right
            have h0lt2 : (0 : α) < 1 + 1 := by
              have := add_lt_add h01 h01; rw [CommRing.zero_add] at this; exact this
            have h0ltm : (0 : α) < natMul (m + 1) c := OrderedCommRing.lt_of_lt_of_le h0lt2 hge2
            have h1lt : (1 : α) < natMul (m + 1) c + 1 := by
              have := OrderedCommRing.add_lt_add_right h0ltm 1
              rw [CommRing.zero_add] at this; exact this
            have hneg_lt : -natMul (m + 1) c + -1 < -1 := by
              have := neg_lt_neg h1lt; rw [CommRing.neg_add_rev] at this; exact this
            have hneg : -natMul (m + 1) c + -1 < 0 := by
              have h_n1 : (-1 : α) < 0 := by have := neg_lt_neg h01; rw [CommRing.neg_zero] at this; exact this
              exact OrderedCommRing.lt_of_lt_of_le hneg_lt (OrderedCommRing.le_of_lt h_n1)
            have h1' : -natMul (m + 1) c + -1 < 1 :=
              OrderedCommRing.lt_of_lt_of_le hneg (OrderedCommRing.le_of_lt h01)
            have h2' : (1 : α) < -(-natMul (m + 1) c + -1) := by
              rw [CommRing.neg_add_rev, CommRing.neg_neg, CommRing.neg_neg]
              exact h1lt
            exact ⟨hneg, h1', h2'⟩
          · refine ⟨(1, 1), ⟨hdiag_not_X 1 (Or.inl rfl), hdiag_not_Y 1 (Or.inl rfl)⟩, ?_⟩
            simp only [evalSignedWord, Mat2.mul_one, evalLetter, ↓reduceIte,
                       intMul, if_neg hp, Mat2.applyVec, Mat2.shearL,
                       CommRing.mul_one, CommRing.add_zero, CommRing.neg_neg]
            have hm : ∃ m : Nat, (-k1).toNat = m + 1 := ⟨(-k1).toNat - 1, by omega⟩
            rcases hm with ⟨m, hmeq⟩
            rw [hmeq]
            have hge2 := natMul_ge_of_ge_two h01 hc m
            left
            have h0lt2 : (0 : α) < 1 + 1 := by
              have := add_lt_add h01 h01; rw [CommRing.zero_add] at this; exact this
            have h0ltm : (0 : α) < natMul (m + 1) c := OrderedCommRing.lt_of_lt_of_le h0lt2 hge2
            have hgt1 : (1 : α) < natMul (m + 1) c + 1 := by
              have := OrderedCommRing.add_lt_add_right h0ltm 1
              rw [CommRing.zero_add] at this; exact this
            have hpos : (0 : α) < natMul (m + 1) c + 1 :=
              OrderedCommRing.lt_of_lt_of_le h01 (OrderedCommRing.le_of_lt hgt1)
            have hneg : -(natMul (m + 1) c + 1) < 1 := by
              have hn : -(natMul (m + 1) c + 1) < 0 := by
                have := neg_lt_neg hpos; rw [CommRing.neg_zero] at this; exact this
              exact OrderedCommRing.lt_of_lt_of_le hn (OrderedCommRing.le_of_lt h01)
            exact ⟨hpos, hneg, hgt1⟩
      | cons hd2 tl2 =>
        rcases hd2 with ⟨b2, k2⟩
        rcases halt with ⟨hk1, hne_b, hrest⟩
        rcases ih (by simp) hrest with ⟨v, hv_diag, hv_cone⟩
        refine ⟨v, hv_diag, ?_⟩
        cases b1 <;> cases b2
        · exact absurd rfl hne_b
        · simp only [evalSignedWord, Mat2.applyVec_mul] at hv_cone ⊢
          exact evalLetter_false_maps h01 hc hk1 hv_cone
        · simp only [evalSignedWord, Mat2.applyVec_mul] at hv_cone ⊢
          exact evalLetter_true_maps h01 hc hk1 hv_cone
        · exact absurd rfl hne_b
  rcases hmain w hne halt with ⟨v, ⟨hnotX, hnotY⟩, hcone⟩
  rw [heq, hid] at hcone
  cases w with
  | nil => exact absurd rfl hne
  | cons hd tl =>
    rcases hd with ⟨b1, _⟩
    cases b1
    · exact hnotX hcone
    · exact hnotY hcone

/-! ## Corollary: No Nonempty Positive Word Equals `I₂` When `c ≥ 2` -/

/-- Run-length encode a positive `List Bool` into an alternating `List (Bool × Int)` with positive powers. -/
def rlePos : List Bool → List (Bool × Int)
  | [] => []
  | b :: rest =>
    match rlePos rest with
    | [] => [(b, 1)]
    | (b', k) :: tl => if b = b' then (b', k + 1) :: tl else (b, 1) :: (b', k) :: tl

theorem rlePos_ne_nil {w : List Bool} (h : w ≠ []) : rlePos w ≠ [] := by
  cases w with
  | nil => exact absurd rfl h
  | cons b rest =>
    simp only [rlePos]
    cases rlePos rest with
    | nil => simp
    | cons hd tl =>
      rcases hd with ⟨b', k⟩
      by_cases hEq : b = b' <;> simp [hEq]

theorem rlePos_pos_and_alt (w : List Bool) :
    isAlternating (rlePos w) ∧ ∀ p ∈ rlePos w, 0 < p.2 := by
  induction w with
  | nil => exact ⟨trivial, fun _ h => nomatch h⟩
  | cons b rest ih =>
    rcases ih with ⟨halt, hpos⟩
    simp only [rlePos]
    cases hr : rlePos rest with
    | nil =>
      refine ⟨show (1 : Int) ≠ 0 by omega, fun p hp => ?_⟩
      simp only [List.mem_singleton] at hp
      subst hp; omega
    | cons hd tl =>
      rcases hd with ⟨b', k⟩
      rw [hr] at halt hpos
      have hk_pos : 0 < k := hpos (b', k) (by simp)
      by_cases hEq : b = b'
      · simp only [hEq, ↓reduceIte]
        constructor
        · cases tl with
          | nil =>
            show k + 1 ≠ 0
            omega
          | cons hd2 tl2 =>
            rcases hd2 with ⟨b2, k2⟩
            rcases halt with ⟨_, hne2, hrest2⟩
            exact ⟨by omega, hne2, hrest2⟩
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hmem
          · omega
          · exact hpos p (List.mem_cons_of_mem _ hmem)
      · simp only [hEq, ↓reduceIte]
        refine ⟨⟨by omega, hEq, halt⟩, fun p hp => ?_⟩
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hmem
        · omega
        · exact hpos p (by simpa using hmem)

theorem evalSignedWord_rlePos (c : α) (w : List Bool) :
    evalSignedWord c (rlePos w) = evalPosWord c w := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
    have hpos := (rlePos_pos_and_alt rest).2
    have eval_one : evalLetter c b 1 = (if b then Mat2.shearL c else Mat2.shearU c) := by
      cases b <;> simp [evalLetter, intMul, natMul, CommRing.zero_add]
    have eval_cons : evalPosWord c (b :: rest) =
        (if b then Mat2.shearL c else Mat2.shearU c) * evalPosWord c rest := by
      cases b <;> rfl
    rw [eval_cons]
    simp only [rlePos]
    cases hr : rlePos rest with
    | nil =>
      rw [hr] at ih
      simp only [evalSignedWord, Mat2.mul_one] at ih ⊢
      rw [← ih, Mat2.mul_one, eval_one]
    | cons hd tl =>
      rcases hd with ⟨b', k⟩
      rw [hr] at ih hpos
      have hk_pos : 0 < k := hpos (b', k) (by simp)
      by_cases hEq : b = b'
      · subst hEq
        simp only [↓reduceIte, evalSignedWord]
        rw [← ih]
        simp only [evalSignedWord]
        rw [← Mat2.mul_assoc]
        congr 1
        have hpos1 : (0 : Int) ≤ k := by omega
        have hpos2 : (0 : Int) ≤ k + 1 := by omega
        have htoNat : (k + 1).toNat = k.toNat + 1 := by omega
        cases b
        · simp only [evalLetter, Bool.false_eq_true, ↓reduceIte, intMul, if_pos hpos1, if_pos hpos2,
                     htoNat, natMul]
          rw [Mat2.shearU_mul_shearU, CommRing.add_comm]
        · simp only [evalLetter, ↓reduceIte, intMul, if_pos hpos1, if_pos hpos2,
                     htoNat, natMul]
          rw [Mat2.shearL_mul_shearL, CommRing.add_comm]
      · simp only [hEq, ↓reduceIte, evalSignedWord]
        rw [← ih, eval_one]
        rfl

/-- **Corollary 3(b) (Forward-Only Positive-Word Inversion Barrier):**
    For ANY `c ≥ 2` (including Pythagorean Newtonian `c = 109375/20736` and Vortex `c = 27/4`),
    NO nonempty positive word in `{shearU c, shearL c}` equals `I₂`. -/
theorem no_positive_word_identity_of_ge_two {c : α} (h01 : (0 : α) < 1) (hc : 1 + 1 ≤ c)
    {w : List Bool} (hne : w ≠ []) :
    evalPosWord c w ≠ 1 := by
  rw [← evalSignedWord_rlePos c w]
  exact sanov_alternating_ne_one h01 hc (rlePos_ne_nil hne) (rlePos_pos_and_alt w).1

end PingPong

/-! ## Mandatory Non-Vacuity Witness Examples over `Q` -/

/-- Non-vacuity witness: For Pythagorean Newtonian shear `c = 109375 / 20736 ≥ 2`,
    no nonempty positive word in `{shearU c, shearL c}` equals `I₂`. -/
example {w : List Bool} (hne : w ≠ []) : evalPosWord (Q.mk 109375 20736) w ≠ 1 :=
  no_positive_word_identity_of_ge_two
    (by constructor
        · show ((_ : Int) ≤ (_ : Int)); decide
        · intro h; exact absurd h (by show ¬((_ : Int) ≤ (_ : Int)); decide))
    (by show ((_ : Int) ≤ (_ : Int)); decide)
    hne

/-- Non-vacuity witness: For Vortex shear `c = 27 / 4 ≥ 2`,
    no nonempty positive word in `{shearU c, shearL c}` equals `I₂`. -/
example {w : List Bool} (hne : w ≠ []) : evalPosWord (Q.mk 27 4) w ≠ 1 :=
  no_positive_word_identity_of_ge_two
    (by constructor
        · show ((_ : Int) ≤ (_ : Int)); decide
        · intro h; exact absurd h (by show ¬((_ : Int) ≤ (_ : Int)); decide))
    (by show ((_ : Int) ≤ (_ : Int)); decide)
    hne

end NBody

