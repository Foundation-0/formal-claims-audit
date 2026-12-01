-- SPDX-License-Identifier: MIT
/-
Pure-`Init` exact rational arithmetic (`RatQ.Q`), finite sums over `Fin n`, the
ordered additive embedding `ofInt : Int → Q`, and exact univariate polynomials with the
constructive factor theorem and root-count rigidity theorem.

Axioms: `[propext, Quot.sound]` only (no Mathlib, no `Classical.choice`, no `sorry`,
no `native_decide`).
-/

namespace RatQ

/-- Pre-quotient exact rational fraction with strictly positive natural denominator. -/
structure Frac where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

/-- Exact cross-multiplied rational equivalence. -/
def Frac.equiv (a b : Frac) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

private theorem int_den_pos (a : Frac) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos
  omega

private theorem int_den_ne_zero (a : Frac) : (a.den : Int) ≠ 0 :=
  Int.ne_of_gt (int_den_pos a)

private theorem int_mul_cancel_right {x y z : Int} (hz : z ≠ 0) (h : x * z = y * z) : x = y := by
  have hsub : (x - y) * z = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  cases Int.mul_eq_zero.mp hsub with
  | inl hxy => omega
  | inr hz0 => exact absurd hz0 hz

private theorem int_le_of_mul_le_mul_right {x y z : Int} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · have hgt : 0 < x - y := by omega
    have hpos : 0 < (x - y) * z := Int.mul_pos hgt hz
    rw [Int.sub_mul] at hpos
    omega

private theorem int_lt_of_mul_lt_mul_right {x y z : Int} (hz : 0 < z) (h : x * z < y * z) : x < y := by
  by_cases hlt : x < y
  · exact hlt
  · have hge : 0 ≤ x - y := by omega
    have hnn : 0 ≤ (x - y) * z := Int.mul_nonneg hge (Int.le_of_lt hz)
    rw [Int.sub_mul] at hnn
    omega

private theorem int_mul_le_mul_right {x y z : Int} (hz : 0 ≤ z) (h : x ≤ y) : x * z ≤ y * z := by
  have hnn : 0 ≤ (y - x) * z := Int.mul_nonneg (by omega) hz
  rw [Int.sub_mul] at hnn
  omega

private theorem int_mul_lt_mul_right {x y z : Int} (hz : 0 < z) (h : x < y) : x * z < y * z := by
  have hpos : 0 < (y - x) * z := Int.mul_pos (by omega) hz
  rw [Int.sub_mul] at hpos
  omega

theorem Frac.equiv_refl (a : Frac) : Frac.equiv a a := rfl

theorem Frac.equiv_symm {a b : Frac} (h : Frac.equiv a b) : Frac.equiv b a := h.symm

theorem Frac.equiv_trans {a b c : Frac} (hab : Frac.equiv a b) (hbc : Frac.equiv b c) :
    Frac.equiv a c := by
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
  exact int_mul_cancel_right (int_den_ne_zero b) hmul

instance fracSetoid : Setoid Frac where
  r := Frac.equiv
  iseqv := ⟨Frac.equiv_refl, Frac.equiv_symm, Frac.equiv_trans⟩

/-- Constructive exact rational numbers `ℚ` as a quotient of `Frac`. -/
def Q : Type := Quotient fracSetoid

/-- Constructor from numerator and positive denominator. -/
def mk (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  Quotient.mk fracSetoid ⟨n, d, hd⟩

/-- Embed an integer into `Q`. -/
def ofInt (z : Int) : Q := mk z 1 (Nat.zero_lt_one)

/-- Embed a natural number into `Q`. -/
def ofNat (n : Nat) : Q := ofInt (Int.ofNat n)

instance (n : Nat) : OfNat Q n where
  ofNat := ofNat n

private def Frac.add (a b : Frac) : Frac :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def Frac.neg (a : Frac) : Frac :=
  ⟨-a.num, a.den, a.den_pos⟩

private def Frac.mul (a b : Frac) : Frac :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def Frac.inv (a : Frac) : Frac :=
  if h : a.num = 0 then ⟨0, 1, Nat.zero_lt_one⟩
  else if 0 < a.num then
    ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else
    ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩

private theorem Frac.add_resp {a a' b b' : Frac} (ha : a ≈ a') (hb : b ≈ b') :
    Frac.add a b ≈ Frac.add a' b' := by
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a'.den * b'.den : Nat) : Int) =
         (a'.num * (b'.den : Int) + b'.num * (a'.den : Int)) * ((a.den * b.den : Nat) : Int)
  change a.num * (a'.den : Int) = a'.num * (a.den : Int) at ha
  change b.num * (b'.den : Int) = b'.num * (b.den : Int) at hb
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
            a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int))
        = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by ac_rfl
      _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [ha]
      _ = a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have h2 : b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
            b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int))
        = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by ac_rfl
      _ = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [hb]
      _ = b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  rw [h1, h2]

private theorem Frac.neg_resp {a a' : Frac} (ha : a ≈ a') : Frac.neg a ≈ Frac.neg a' := by
  change (-a.num) * (a'.den : Int) = (-a'.num) * (a.den : Int)
  change a.num * (a'.den : Int) = a'.num * (a.den : Int) at ha
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem Frac.mul_resp {a a' b b' : Frac} (ha : a ≈ a') (hb : b ≈ b') :
    Frac.mul a b ≈ Frac.mul a' b' := by
  change (a.num * b.num) * ((a'.den * b'.den : Nat) : Int) =
         (a'.num * b'.num) * ((a.den * b.den : Nat) : Int)
  change a.num * (a'.den : Int) = a'.num * (a.den : Int) at ha
  change b.num * (b'.den : Int) = b'.num * (b.den : Int) at hb
  simp only [Int.natCast_mul]
  calc (a.num * b.num) * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by ac_rfl
    _ = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [ha, hb]
    _ = (a'.num * b'.num) * ((a.den : Int) * (b.den : Int)) := by ac_rfl

private theorem int_natAbs_of_pos {x : Int} (hx : 0 < x) : (x.natAbs : Int) = x := by omega
private theorem int_natAbs_of_neg {x : Int} (hx : x < 0) : (x.natAbs : Int) = -x := by omega

private theorem Frac.inv_mul_eq_one {a : Frac} (h : a.num ≠ 0) :
    Frac.mul a (Frac.inv a) ≈ ⟨1, 1, Nat.zero_lt_one⟩ := by
  change (a.num * (Frac.inv a).num) * 1 = 1 * ((a.den * (Frac.inv a).den : Nat) : Int)
  unfold Frac.inv
  simp only [h, ↓reduceDIte]
  split
  · rename_i hpos
    simp only [Int.mul_one, Int.natCast_mul, int_natAbs_of_pos hpos, Int.mul_comm]
  · rename_i hnpos
    have hneg : a.num < 0 := by omega
    simp only [Int.mul_one, Int.natCast_mul, int_natAbs_of_neg hneg,
      Int.mul_neg, Int.mul_comm]

private theorem Frac.inv_resp {a b : Frac} (hab : a ≈ b) : Frac.inv a ≈ Frac.inv b := by
  change a.num * (b.den : Int) = b.num * (a.den : Int) at hab
  by_cases ha0 : a.num = 0
  · have hb0 : b.num = 0 := by
      rw [ha0, Int.zero_mul] at hab
      cases Int.mul_eq_zero.mp hab.symm with
      | inl h => exact h
      | inr hd => exact absurd hd (int_den_ne_zero a)
    unfold Frac.inv
    simp only [ha0, hb0, ↓reduceDIte]
    exact Frac.equiv_refl _
  · have hb0 : b.num ≠ 0 := by
      intro hb0
      rw [hb0, Int.zero_mul] at hab
      cases Int.mul_eq_zero.mp hab with
      | inl h => exact ha0 h
      | inr hd => exact absurd hd (int_den_ne_zero b)
    have h1 : Frac.mul (Frac.inv a) (Frac.mul b (Frac.inv b)) ≈ Frac.inv a := by
      have hmul := Frac.mul_resp (Frac.equiv_refl (Frac.inv a)) (Frac.inv_mul_eq_one hb0)
      refine Frac.equiv_trans hmul ?_
      change ((Frac.inv a).num * 1) * ((Frac.inv a).den : Int) =
             (Frac.inv a).num * (((Frac.inv a).den * 1 : Nat) : Int)
      simp only [Nat.mul_one, Int.mul_one]
    have h2 : Frac.mul (Frac.mul (Frac.inv a) a) (Frac.inv b) ≈ Frac.inv b := by
      have ha1 : Frac.mul (Frac.inv a) a ≈ ⟨1, 1, Nat.zero_lt_one⟩ := by
        refine Frac.equiv_trans ?_ (Frac.inv_mul_eq_one ha0)
        change ((Frac.inv a).num * a.num) * ((a.den * (Frac.inv a).den : Nat) : Int) =
               (a.num * (Frac.inv a).num) * (((Frac.inv a).den * a.den : Nat) : Int)
        simp only [Int.natCast_mul, Int.mul_comm, Int.mul_assoc]
      have hmul := Frac.mul_resp ha1 (Frac.equiv_refl (Frac.inv b))
      refine Frac.equiv_trans hmul ?_
      change (1 * (Frac.inv b).num) * ((Frac.inv b).den : Int) =
             (Frac.inv b).num * ((1 * (Frac.inv b).den : Nat) : Int)
      simp only [Nat.one_mul, Int.one_mul]
    have hmid : Frac.mul (Frac.inv a) (Frac.mul b (Frac.inv b)) ≈
                Frac.mul (Frac.mul (Frac.inv a) a) (Frac.inv b) := by
      have hab_inv : Frac.mul (Frac.inv a) (Frac.mul a (Frac.inv b)) ≈
                     Frac.mul (Frac.inv a) (Frac.mul b (Frac.inv b)) :=
        Frac.mul_resp (Frac.equiv_refl _) (Frac.mul_resp hab (Frac.equiv_refl _))
      refine Frac.equiv_trans (Frac.equiv_symm hab_inv) ?_
      change ((Frac.inv a).num * (a.num * (Frac.inv b).num)) * ((((Frac.inv a).den * a.den) * (Frac.inv b).den : Nat) : Int) =
             (((Frac.inv a).num * a.num) * (Frac.inv b).num) * (((Frac.inv a).den * (a.den * (Frac.inv b).den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.mul_assoc]
    exact Frac.equiv_trans (Frac.equiv_symm h1) (Frac.equiv_trans hmid h2)

/-- Exact addition on `Q`. -/
def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk fracSetoid (Frac.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (Frac.add_resp ha hb))

/-- Exact negation on `Q`. -/
def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk fracSetoid (Frac.neg a))
    (fun _ _ ha => Quotient.sound (Frac.neg_resp ha))

/-- Exact subtraction on `Q`. -/
def sub (x y : Q) : Q := add x (neg y)

/-- Exact multiplication on `Q`. -/
def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk fracSetoid (Frac.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (Frac.mul_resp ha hb))

/-- Exact multiplicative inverse on `Q` (with `inv 0 = 0`). -/
def inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk fracSetoid (Frac.inv a))
    (fun _ _ ha => Quotient.sound (Frac.inv_resp ha))

/-- Exact division on `Q`. -/
def div (x y : Q) : Q := mul x (inv y)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩

private def Frac.beq (a b : Frac) : Bool :=
  decide (a.num * (b.den : Int) = b.num * (a.den : Int))

private theorem Frac.beq_resp {a a' b b' : Frac} (ha : a ≈ a') (hb : b ≈ b') :
    Frac.beq a b = Frac.beq a' b' := by
  unfold Frac.beq
  have hiff : a.num * (b.den : Int) = b.num * (a.den : Int) ↔
              a'.num * (b'.den : Int) = b'.num * (a'.den : Int) := by
    constructor
    · intro h; exact Frac.equiv_trans (Frac.equiv_symm ha) (Frac.equiv_trans h hb)
    · intro h; exact Frac.equiv_trans ha (Frac.equiv_trans h (Frac.equiv_symm hb))
  by_cases h : a.num * (b.den : Int) = b.num * (a.den : Int)
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-- Decidable boolean equality on `Q`. -/
def beq : Q → Q → Bool :=
  Quotient.lift₂ Frac.beq (fun _ _ _ _ ha hb => Frac.beq_resp ha hb)

theorem beq_iff_eq (x y : Q) : beq x y = true ↔ x = y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide (a.num * (b.den : Int) = b.num * (a.den : Int)) = true ↔
         Quotient.mk fracSetoid a = Quotient.mk fracSetoid b
  rw [decide_eq_true_eq]
  constructor
  · intro h; exact Quotient.sound h
  · intro h; exact Quotient.exact h

instance : DecidableEq Q := fun x y =>
  if h : beq x y = true then isTrue ((beq_iff_eq x y).mp h)
  else isFalse (fun heq => h ((beq_iff_eq x y).mpr heq))

private def Frac.ble (a b : Frac) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

private theorem Frac.le_iff_of_equiv {a a' b b' : Frac} (ha : a ≈ a') (hb : b ≈ b') :
    a.num * (b.den : Int) ≤ b.num * (a.den : Int) ↔
    a'.num * (b'.den : Int) ≤ b'.num * (a'.den : Int) := by
  change a.num * (a'.den : Int) = a'.num * (a.den : Int) at ha
  change b.num * (b'.den : Int) = b'.num * (b.den : Int) at hb
  have hd_pos : (0 : Int) < (a'.den : Int) * (b'.den : Int) :=
    Int.mul_pos (int_den_pos a') (int_den_pos b')
  have hd_pos2 : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (int_den_pos a) (int_den_pos b)
  have hL : (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
            (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    calc (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int))
        = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by ac_rfl
      _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [ha]
      _ = (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have hR : (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
            (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    calc (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int))
        = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by ac_rfl
      _ = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [hb]
      _ = (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  constructor
  · intro h
    have hmul := int_mul_le_mul_right (Int.le_of_lt hd_pos) h
    rw [hL, hR] at hmul
    exact int_le_of_mul_le_mul_right hd_pos2 hmul
  · intro h
    have hmul := int_mul_le_mul_right (Int.le_of_lt hd_pos2) h
    rw [← hL, ← hR] at hmul
    exact int_le_of_mul_le_mul_right hd_pos hmul

private theorem Frac.ble_resp {a a' b b' : Frac} (ha : a ≈ a') (hb : b ≈ b') :
    Frac.ble a b = Frac.ble a' b' := by
  unfold Frac.ble
  have hiff := Frac.le_iff_of_equiv ha hb
  by_cases h : a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-- Decidable `≤` on `Q`. -/
def ble : Q → Q → Bool :=
  Quotient.lift₂ Frac.ble (fun _ _ _ _ ha hb => Frac.ble_resp ha hb)

def le (x y : Q) : Prop := ble x y = true
def lt (x y : Q) : Prop := le x y ∧ x ≠ y

instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

instance (x y : Q) : Decidable (le x y) := inferInstanceAs (Decidable (ble x y = true))
instance (x y : Q) : Decidable (x ≤ y) := inferInstanceAs (Decidable (ble x y = true))
instance (x y : Q) : Decidable (x < y) := inferInstanceAs (Decidable (le x y ∧ x ≠ y))

def mkFrac (a : Frac) : Q := Quotient.mk fracSetoid a

theorem le_mk_iff (a b : Frac) :
    mkFrac a ≤ mkFrac b ↔
    a.num * (b.den : Int) ≤ b.num * (a.den : Int) := by
  change decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int)) = true ↔ _
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem lt_mk_iff (a b : Frac) :
    mkFrac a < mkFrac b ↔
    a.num * (b.den : Int) < b.num * (a.den : Int) := by
  change (ble (mkFrac a) (mkFrac b) = true ∧ mkFrac a ≠ mkFrac b) ↔ _
  have hle_iff : ble (mkFrac a) (mkFrac b) = true ↔ a.num * (b.den : Int) ≤ b.num * (a.den : Int) :=
    le_mk_iff a b
  rw [hle_iff]
  constructor
  · rintro ⟨hle, hne⟩
    have hneq : a.num * (b.den : Int) ≠ b.num * (a.den : Int) := fun heq => hne (Quotient.sound heq)
    omega
  · intro hlt
    refine ⟨by omega, fun heq => ?_⟩
    have h := Quotient.exact heq
    change a.num * (b.den : Int) = b.num * (a.den : Int) at h
    omega

-- ============================================================
-- Exact Commutative Field & Ordered Ring Laws for `Q`
-- ============================================================

theorem add_comm (x y : Q) : x + y = y + x := by
  refine Quotient.inductionOn₂ x y fun a b => Quotient.sound ?_
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
         (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_comm, Int.mul_comm]

theorem add_assoc (x y z : Q) : x + y + z = x + (y + z) := by
  refine Quotient.inductionOn₃ x y z fun a b c => Quotient.sound ?_
  change ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
          c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * ((b.den * c.den : Nat) : Int) +
          (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) * (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.add_assoc, Int.mul_left_comm]

theorem zero_add (x : Q) : 0 + x = x := by
  refine Quotient.inductionOn x fun a => Quotient.sound ?_
  change ((0 : Int) * (a.den : Int) + a.num * (1 : Int)) * (a.den : Int) =
         a.num * ((1 * a.den : Nat) : Int)
  simp only [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]

theorem add_zero (x : Q) : x + 0 = x := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (x : Q) : x + (-x) = 0 := by
  refine Quotient.inductionOn x fun a => Quotient.sound ?_
  change (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * (1 : Int) =
         (0 : Int) * ((a.den * a.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem neg_add_cancel (x : Q) : (-x) + x = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (x y : Q) : x - y = x + (-y) := rfl

theorem sub_self (x : Q) : x - x = 0 := add_neg_cancel x

theorem sub_zero (x : Q) : x - 0 = x := by
  change x + (-0) = x
  have h : -(0 : Q) = 0 := by
    apply Quotient.sound
    change (-0 : Int) * (1 : Int) = (0 : Int) * (1 : Int)
    rfl
  rw [h, add_zero]

theorem neg_neg (x : Q) : -(-x) = x := by
  refine Quotient.inductionOn x fun a => Quotient.sound ?_
  change (-(-a.num)) * (a.den : Int) = a.num * (a.den : Int)
  rw [Int.neg_neg]

theorem mul_comm (x y : Q) : x * y = y * x := by
  refine Quotient.inductionOn₂ x y fun a b => Quotient.sound ?_
  change (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
         (b.num * a.num) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.mul_comm]

theorem mul_assoc (x y z : Q) : x * y * z = x * (y * z) := by
  refine Quotient.inductionOn₃ x y z fun a b c => Quotient.sound ?_
  change ((a.num * b.num) * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.mul_assoc]

theorem one_mul (x : Q) : 1 * x = x := by
  refine Quotient.inductionOn x fun a => Quotient.sound ?_
  change ((1 : Int) * a.num) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
  simp only [Int.one_mul, Nat.one_mul]

theorem mul_one (x : Q) : x * 1 = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : Q) : 0 * x = 0 := by
  refine Quotient.inductionOn x fun a => Quotient.sound ?_
  change ((0 : Int) * a.num) * (1 : Int) = (0 : Int) * ((1 * a.den : Nat) : Int)
  simp only [Int.zero_mul]

theorem mul_zero (x : Q) : x * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (x y z : Q) : x * (y + z) = x * y + x * z := by
  refine Quotient.inductionOn₃ x y z fun a b c => Quotient.sound ?_
  change (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
           (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
         ((a.num * b.num) * ((a.den * c.den : Nat) : Int) +
          (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
           ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm]

theorem right_distrib (x y z : Q) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : Q) : (-x) * y = -(x * y) := by
  refine Quotient.inductionOn₂ x y fun a b => Quotient.sound ?_
  change ((-a.num) * b.num) * ((a.den * b.den : Nat) : Int) =
         (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_mul]

theorem mul_neg (x y : Q) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem mul_sub (x y z : Q) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (x y z : Q) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem add_left_cancel {x y z : Q} (h : z + x = z + y) : x = y := by
  calc x = 0 + x := (zero_add x).symm
    _ = (-z + z) + x := by rw [neg_add_cancel]
    _ = -z + (z + x) := add_assoc (-z) z x
    _ = -z + (z + y) := by rw [h]
    _ = (-z + z) + y := (add_assoc (-z) z y).symm
    _ = 0 + y := by rw [neg_add_cancel]
    _ = y := zero_add y

theorem sub_eq_zero_iff (x y : Q) : x - y = 0 ↔ x = y := by
  constructor
  · intro h
    have h1 : x + (-y) + y = 0 + y := congrArg (· + y) h
    rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h1
    exact h1
  · intro h; rw [h, sub_self]

theorem mul_eq_zero {x y : Q} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  refine Quotient.inductionOn₂ x y (fun a b h => ?_) h
  have heq : (a.num * b.num) * (1 : Int) = (0 : Int) * ((a.den * b.den : Nat) : Int) :=
    Quotient.exact h
  simp only [Int.mul_one, Int.zero_mul] at heq
  cases Int.mul_eq_zero.mp heq with
  | inl ha =>
    left
    apply Quotient.sound
    change a.num * (1 : Int) = (0 : Int) * (a.den : Int)
    rw [ha, Int.zero_mul, Int.zero_mul]
  | inr hb =>
    right
    apply Quotient.sound
    change b.num * (1 : Int) = (0 : Int) * (b.den : Int)
    rw [hb, Int.zero_mul, Int.zero_mul]

theorem mul_inv_cancel {x : Q} (hx : x ≠ 0) : x * inv x = 1 := by
  refine Quotient.inductionOn x (fun a hx => ?_) hx
  have hnum : a.num ≠ 0 := by
    intro h0
    apply hx
    apply Quotient.sound
    change a.num * (1 : Int) = (0 : Int) * (a.den : Int)
    rw [h0, Int.zero_mul, Int.zero_mul]
  exact Quotient.sound (Frac.inv_mul_eq_one hnum)

theorem inv_mul_cancel {x : Q} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm, mul_inv_cancel hx]

theorem div_mul_cancel {x y : Q} (hy : y ≠ 0) : (x / y) * y = x := by
  change x * inv y * y = x
  rw [mul_assoc, inv_mul_cancel hy, mul_one]

/-- Natural-number power in `Q`. -/
def pow (x : Q) : Nat → Q
  | 0 => 1
  | n + 1 => pow x n * x

theorem pow_zero (x : Q) : pow x 0 = 1 := rfl
theorem pow_succ (x : Q) (n : Nat) : pow x (n + 1) = pow x n * x := rfl

-- ============================================================
-- Order Laws on `Q`
-- ============================================================

theorem le_refl (x : Q) : x ≤ x := by
  refine Quotient.inductionOn x fun a => ?_
  exact (le_mk_iff a a).mpr (Int.le_refl _)

theorem le_trans {x y z : Q} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h1 h2 => ?_) hxy hyz
  have h1' := (le_mk_iff a b).mp h1
  have h2' := (le_mk_iff b c).mp h2
  apply (le_mk_iff a c).mpr
  have hmul1 : (a.num * (b.den : Int)) * (c.den : Int) ≤ (b.num * (a.den : Int)) * (c.den : Int) :=
    int_mul_le_mul_right (Int.le_of_lt (int_den_pos c)) h1'
  have hmul2 : (b.num * (c.den : Int)) * (a.den : Int) ≤ (c.num * (b.den : Int)) * (a.den : Int) :=
    int_mul_le_mul_right (Int.le_of_lt (int_den_pos a)) h2'
  have hcomm1 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
  have htrans := Int.le_trans hmul1 (hcomm1 ▸ hmul2)
  have hL : (a.num * (b.den : Int)) * (c.den : Int) = (a.num * (c.den : Int)) * (b.den : Int) := by ac_rfl
  have hR : (c.num * (b.den : Int)) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  rw [hL, hR] at htrans
  exact int_le_of_mul_le_mul_right (int_den_pos b) htrans

theorem le_antisymm {x y : Q} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  refine Quotient.inductionOn₂ x y (fun a b h1 h2 => ?_) h1 h2
  have h1' := (le_mk_iff a b).mp h1
  have h2' := (le_mk_iff b a).mp h2
  exact Quotient.sound (Int.le_antisymm h1' h2')

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  refine Quotient.inductionOn₂ a b (fun fa fb h1 =>
    Quotient.inductionOn₂ c d (fun fc fd h2 => ?_) h2) h1
  have h1' := (le_mk_iff fa fb).mp h1
  have h2' := (le_mk_iff fc fd).mp h2
  apply (le_mk_iff (Frac.add fa fc) (Frac.add fb fd)).mpr
  change (fa.num * (fc.den : Int) + fc.num * (fa.den : Int)) * ((fb.den * fd.den : Nat) : Int) ≤
         (fb.num * (fd.den : Int) + fd.num * (fb.den : Int)) * ((fa.den * fc.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_mul]
  have h1m : fa.num * (fc.den : Int) * ((fb.den : Int) * (fd.den : Int)) ≤
             fb.num * (fd.den : Int) * ((fa.den : Int) * (fc.den : Int)) := by
    have hmul := int_mul_le_mul_right (Int.le_of_lt (Int.mul_pos (int_den_pos fc) (int_den_pos fd))) h1'
    have hL : (fa.num * (fb.den : Int)) * ((fc.den : Int) * (fd.den : Int)) =
              fa.num * (fc.den : Int) * ((fb.den : Int) * (fd.den : Int)) := by ac_rfl
    have hR : (fb.num * (fa.den : Int)) * ((fc.den : Int) * (fd.den : Int)) =
              fb.num * (fd.den : Int) * ((fa.den : Int) * (fc.den : Int)) := by ac_rfl
    rwa [hL, hR] at hmul
  have h2m : fc.num * (fa.den : Int) * ((fb.den : Int) * (fd.den : Int)) ≤
             fd.num * (fb.den : Int) * ((fa.den : Int) * (fc.den : Int)) := by
    have hmul := int_mul_le_mul_right (Int.le_of_lt (Int.mul_pos (int_den_pos fa) (int_den_pos fb))) h2'
    have hL : (fc.num * (fd.den : Int)) * ((fa.den : Int) * (fb.den : Int)) =
              fc.num * (fa.den : Int) * ((fb.den : Int) * (fd.den : Int)) := by ac_rfl
    have hR : (fd.num * (fc.den : Int)) * ((fa.den : Int) * (fb.den : Int)) =
              fd.num * (fb.den : Int) * ((fa.den : Int) * (fc.den : Int)) := by ac_rfl
    rwa [hL, hR] at hmul
  omega

theorem add_nonneg {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  have h := add_le_add hx hy
  rwa [add_zero] at h

theorem mul_nonneg {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  refine Quotient.inductionOn₂ x y (fun a b hx hy => ?_) hx hy
  have hx' := (le_mk_iff ⟨0, 1, Nat.zero_lt_one⟩ a).mp hx
  have hy' := (le_mk_iff ⟨0, 1, Nat.zero_lt_one⟩ b).mp hy
  apply (le_mk_iff ⟨0, 1, Nat.zero_lt_one⟩ (Frac.mul a b)).mpr
  change (0 : Int) * (a.den : Int) ≤ a.num * (1 : Int) at hx'
  change (0 : Int) * (b.den : Int) ≤ b.num * (1 : Int) at hy'
  change (0 : Int) * ((a.den * b.den : Nat) : Int) ≤ (a.num * b.num) * (1 : Int)
  simp only [Int.zero_mul, Int.mul_one] at hx' hy' ⊢
  exact Int.mul_nonneg hx' hy'

theorem zero_le_one : (0 : Q) ≤ (1 : Q) := by decide

-- ============================================================
-- The Integer Embedding `ofInt` is an Ordered Additive Homomorphism
-- ============================================================

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  apply Quotient.sound
  change (a + b) * ((1 * 1 : Nat) : Int) = (a * ((1 : Nat) : Int) + b * ((1 : Nat) : Int)) * ((1 : Nat) : Int)
  simp only [Nat.mul_one, Int.natCast_one, Int.mul_one]

theorem ofInt_neg (a : Int) : ofInt (-a) = -(ofInt a) := rfl

theorem ofInt_sub (a b : Int) : ofInt (a - b) = ofInt a - ofInt b := by
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg]
  rfl

theorem ofInt_le {a b : Int} (h : a ≤ b) : ofInt a ≤ ofInt b := by
  apply (le_mk_iff ⟨a, 1, Nat.zero_lt_one⟩ ⟨b, 1, Nat.zero_lt_one⟩).mpr
  change a * ((1 : Nat) : Int) ≤ b * ((1 : Nat) : Int)
  simp only [Int.natCast_one, Int.mul_one]
  exact h

theorem inv_nonneg {x : Q} (hx : 0 ≤ x) : 0 ≤ inv x := by
  refine Quotient.inductionOn x (fun a hx => ?_) hx
  have hx' := (le_mk_iff ⟨0, 1, Nat.zero_lt_one⟩ a).mp hx
  change (0 : Int) * (a.den : Int) ≤ a.num * ((1 : Nat) : Int) at hx'
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at hx'
  apply (le_mk_iff ⟨0, 1, Nat.zero_lt_one⟩ (Frac.inv a)).mpr
  change (0 : Int) * ((Frac.inv a).den : Int) ≤ (Frac.inv a).num * ((1 : Nat) : Int)
  unfold Frac.inv
  split
  · exact Int.le_refl 0
  · rename_i h0
    split
    · rw [Int.zero_mul]
      exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    · rename_i hpos
      exact absurd (Int.lt_iff_le_and_ne.mpr ⟨hx', Ne.symm h0⟩) hpos

theorem le_add_of_nonneg_right {a c : Q} (hc : 0 ≤ c) : a ≤ a + c := by
  have h := add_le_add (le_refl a) hc
  rwa [add_zero] at h

-- ============================================================
-- Exact Finite Sums over `Fin n`
-- ============================================================

/-- Finite sum over `Fin n` in `Q`. -/
def finSum : {n : Nat} → (Fin n → Q) → Q
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : Q)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih, add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → Q) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp only [finSum, add_zero]
  | succ k ih =>
    simp only [finSum, ih]
    rw [add_assoc, ← add_assoc (finSum (fun i : Fin k => g i.castSucc)),
        add_comm (finSum (fun i : Fin k => g i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩),
        add_assoc (f ⟨k, Nat.lt_succ_self k⟩), ← add_assoc]

theorem finSum_mul_left {n : Nat} (c : Q) (f : Fin n → Q) :
    c * finSum f = finSum (fun i => c * f i) := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ k ih =>
    simp only [finSum, left_distrib, ih]

theorem finSum_mul_right {n : Nat} (f : Fin n → Q) (c : Q) :
    finSum f * c = finSum (fun i => f i * c) := by
  induction n with
  | zero => simp only [finSum, zero_mul]
  | succ k ih =>
    simp only [finSum, right_distrib, ih]

/-- Exact Fubini theorem for finite double sums over `Q`. -/
theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Q) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem finSum_nonneg {n : Nat} {f : Fin n → Q} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    simp only [finSum]
    exact add_nonneg (ih (fun i => hf i.castSucc)) (hf ⟨k, Nat.lt_succ_self k⟩)

theorem finSum_ite_eq {n : Nat} (a : Fin n) (c : Q) :
    finSum (fun i : Fin n => if a = i then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    simp only [finSum]
    cases hlast : decide (a.val = k) with
    | true =>
      have ha : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (of_decide_eq_true hlast)
      subst ha
      have hzero : finSum (fun i : Fin k => if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = i.castSucc then c else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero k
        · intro i
          have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i.castSucc := by
            intro heq
            have hv := congrArg Fin.val heq
            exact Nat.ne_of_gt i.isLt hv
          simp [hne]
      simp [hzero, zero_add]
    | false =>
      have hne_val : a.val ≠ k := of_decide_eq_false hlast
      have hlt : a.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) hne_val
      let a' : Fin k := ⟨a.val, hlt⟩
      have ha_eq : a = a'.castSucc := Fin.ext rfl
      have hne_last : a ≠ ⟨k, Nat.lt_succ_self k⟩ := fun heq => hne_val (congrArg Fin.val heq)
      have hcongr : finSum (fun i : Fin k => if a = i.castSucc then c else 0) =
                    finSum (fun i : Fin k => if a' = i then c else 0) := by
        apply finSum_congr
        intro i
        rw [ha_eq]
        have hiff : a'.castSucc = i.castSucc ↔ a' = i :=
          ⟨fun h => Fin.ext (congrArg (fun z : Fin (k + 1) => z.val) h), fun h => h ▸ rfl⟩
        by_cases hi : a' = i
        · simp [hi]
        · have hni : a'.castSucc ≠ i.castSucc := mt hiff.mp hi
          simp [hi, hni]
      rw [hcongr, ih a']
      simp [hne_last, add_zero]

theorem finSum_ite_eq' {n : Nat} (a : Fin n) (f : Fin n → Q) :
    finSum (fun i : Fin n => if a = i then f i else 0) = f a := by
  have hcongr : finSum (fun i : Fin n => if a = i then f i else 0) =
                finSum (fun i : Fin n => if a = i then f a else 0) := by
    apply finSum_congr
    intro i
    split
    · rename_i h; rw [h]
    · rfl
  rw [hcongr, finSum_ite_eq]

/-- Exact partition sum splitting over fibers of `φ : Fin n → Fin m`. -/
theorem finSum_fiber {n m : Nat} (φ : Fin n → Fin m) (f : Fin n → Q) :
    finSum (fun a : Fin m => finSum (fun i : Fin n => if φ i = a then f i else 0)) =
    finSum f := by
  rw [finSum_comm]
  apply finSum_congr
  intro i
  exact finSum_ite_eq (φ i) (f i)

-- ============================================================
-- Exact Univariate Polynomials `Q[X]` & Root-Count Rigidity
-- ============================================================

/-- Univariate polynomial in `Q[X]` represented as ascending coefficient list `[a_0, a_1, ...]`. -/
abbrev Poly := List Q

/-- Horner evaluation of a polynomial at `x : Q`. -/
def eval : Poly → Q → Q
  | [], _ => 0
  | a :: rest, x => a + x * eval rest x

/-- Coefficient-wise polynomial addition. -/
def polyAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

/-- Coefficient-wise polynomial scaling. -/
def polyScale (c : Q) : Poly → Poly
  | [] => []
  | a :: ps => (c * a) :: polyScale c ps

/-- Coefficient-wise polynomial negation. -/
def polyNeg : Poly → Poly
  | [] => []
  | a :: ps => (-a) :: polyNeg ps

/-- Coefficient-wise polynomial subtraction. -/
def polySub (p q : Poly) : Poly := polyAdd p (polyNeg q)

/-- Exact polynomial multiplication in `Q[X]`. -/
def polyMul : Poly → Poly → Poly
  | [], _ => []
  | a :: ps, q => polyAdd (polyScale a q) (0 :: polyMul ps q)

theorem eval_add (p q : Poly) (x : Q) : eval (polyAdd p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp only [polyAdd, eval, zero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp only [polyAdd, eval, add_zero]
    | cons b qs =>
      simp only [polyAdd, eval, ih qs, left_distrib]
      rw [add_assoc, ← add_assoc b (x * eval ps x), add_comm b (x * eval ps x),
          add_assoc (x * eval ps x), ← add_assoc]

theorem eval_scale (c : Q) (p : Poly) (x : Q) : eval (polyScale c p) x = c * eval p x := by
  induction p with
  | nil => simp only [polyScale, eval, mul_zero]
  | cons a ps ih =>
    simp only [polyScale, eval, ih, left_distrib]
    rw [← mul_assoc, mul_comm x c, mul_assoc]

theorem polyNeg_eq_scale_neg_one (p : Poly) : polyNeg p = polyScale (-1) p := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    simp only [polyNeg, polyScale, ih]
    congr 1
    rw [neg_mul, one_mul]

theorem eval_neg (p : Poly) (x : Q) : eval (polyNeg p) x = -(eval p x) := by
  rw [polyNeg_eq_scale_neg_one, eval_scale, neg_mul, one_mul]

theorem eval_sub (p q : Poly) (x : Q) : eval (polySub p q) x = eval p x - eval q x := by
  rw [polySub, eval_add, eval_neg, sub_eq_add_neg]

theorem eval_mul (p q : Poly) (x : Q) : eval (polyMul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp only [polyMul, eval, zero_mul]
  | cons a ps ih =>
    simp only [polyMul, eval_add, eval_scale, eval, zero_add, ih, right_distrib, mul_assoc]

theorem polyScale_length (c : Q) (p : Poly) : (polyScale c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [polyScale, ih]

theorem polyAdd_length_le (p q : Poly) : (polyAdd p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b qs =>
      simp only [polyAdd, List.length_cons]
      have h := ih qs
      omega

theorem polyNeg_length (p : Poly) : (polyNeg p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [polyNeg, ih]

theorem polySub_length_le (p q : Poly) : (polySub p q).length ≤ max p.length q.length := by
  rw [polySub]
  have h := polyAdd_length_le p (polyNeg q)
  rwa [polyNeg_length] at h

theorem polyMul_length_le (p q : Poly) : (polyMul p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [polyMul]
  | cons a ps ih =>
    simp only [polyMul, List.length_cons]
    have h1 := polyAdd_length_le (polyScale a q) (0 :: polyMul ps q)
    rw [polyScale_length, List.length_cons] at h1
    omega

/-- Constructive Ruffini quotient of `p(X) - p(r)` divided by `(X - r)`. -/
def quotLinear (r : Q) : Poly → Poly
  | [] => []
  | [_] => []
  | _ :: b :: rest => polyAdd (b :: rest) (polyScale r (quotLinear r (b :: rest)))

theorem quotLinear_length_le (r : Q) (p : Poly) : (quotLinear r p).length ≤ p.length - 1 := by
  match p with
  | [] => simp [quotLinear]
  | [_] => simp [quotLinear]
  | _ :: b :: rest =>
    simp only [quotLinear]
    have ih := quotLinear_length_le r (b :: rest)
    have hadd := polyAdd_length_le (b :: rest) (polyScale r (quotLinear r (b :: rest)))
    rw [polyScale_length] at hadd
    simp only [List.length_cons] at ih hadd ⊢
    omega

/-- Constructive Factor Theorem: `eval p x - eval p r = (x - r) * eval (quotLinear r p) x`. -/
theorem eval_sub_eq_mul_quotLinear (r : Q) (p : Poly) (x : Q) :
    eval p x - eval p r = (x - r) * eval (quotLinear r p) x := by
  match p with
  | [] => simp only [eval, quotLinear, sub_self, mul_zero]
  | [a] =>
    simp only [eval, quotLinear, mul_zero, add_zero, sub_self]
  | a :: b :: rest =>
    have ih := eval_sub_eq_mul_quotLinear r (b :: rest) x
    simp only [quotLinear, eval_add, eval_scale]
    change (a + x * eval (b :: rest) x) - (a + r * eval (b :: rest) r) =
           (x - r) * (eval (b :: rest) x + r * eval (quotLinear r (b :: rest)) x)
    have hstep : (a + x * eval (b :: rest) x) - (a + r * eval (b :: rest) r) =
                 x * eval (b :: rest) x - r * eval (b :: rest) r := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      have hneg_add : -(a + r * eval (b :: rest) r) = -a + -(r * eval (b :: rest) r) := by
        have h : -(1 : Q) * (a + r * eval (b :: rest) r) =
                 -(1 : Q) * a + -(1 : Q) * (r * eval (b :: rest) r) := left_distrib (-1) _ _
        simp only [neg_mul, one_mul] at h
        exact h
      rw [hneg_add, add_assoc, ← add_assoc (x * eval (b :: rest) x),
          add_comm (x * eval (b :: rest) x) (-a), add_assoc (-a),
          ← add_assoc a (-a), add_neg_cancel, zero_add]
    rw [hstep, left_distrib]
    have hr : (x - r) * (r * eval (quotLinear r (b :: rest)) x) =
              r * (eval (b :: rest) x - eval (b :: rest) r) := by
      rw [← mul_assoc, mul_comm (x - r) r, mul_assoc, ← ih]
    rw [hr, sub_mul, mul_sub]
    -- (x * E_x - r * E_x) + (r * E_x - r * E_r) = x * E_x - r * E_r
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        add_assoc, ← add_assoc (-(r * eval (b :: rest) x)),
        neg_add_cancel, zero_add]

/-- Duplicate-free list predicate (pure Init). -/
inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

/--
**Constructive Polynomial Root-Count Rigidity Theorem over `Q`:**
If `p : Q[X]` has `p.length ≤ d` (i.e. degree `< d`) and vanishes on `d`
pairwise distinct rational points `roots`, then `eval p x = 0` for ALL `x : Q`.
-/
theorem poly_eval_zero_of_roots (d : Nat) :
    ∀ (p : Poly) (roots : List Q),
      p.length ≤ d →
      NoDup roots →
      d ≤ roots.length →
      (∀ r ∈ roots, eval p r = 0) →
      ∀ x : Q, eval p x = 0 := by
  induction d with
  | zero =>
    intro p _ hlen _ _ _ x
    cases p with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro p roots hlen hnd hrlen hroots x
    cases roots with
    | nil => simp at hrlen
    | cons r rs =>
      cases hnd with
      | cons hnotmem hnd_rs =>
        have hr0 : eval p r = 0 := hroots r (List.Mem.head rs)
        have hfactor : ∀ y : Q, eval p y = (y - r) * eval (quotLinear r p) y := by
          intro y
          have h := eval_sub_eq_mul_quotLinear r p y
          rw [hr0, sub_zero] at h
          exact h
        have hqlen : (quotLinear r p).length ≤ k := by
          have hql := quotLinear_length_le r p
          omega
        have hrs_len : k ≤ rs.length := by
          simp only [List.length_cons] at hrlen
          omega
        have hqroots : ∀ r' ∈ rs, eval (quotLinear r p) r' = 0 := by
          intro r' hr'
          have hp0 : eval p r' = 0 := hroots r' (List.Mem.tail r hr')
          rw [hfactor r'] at hp0
          cases mul_eq_zero hp0 with
          | inl hsub =>
            have heq : r' = r := (sub_eq_zero_iff r' r).mp hsub
            exact absurd (heq ▸ hr') hnotmem
          | inr hq0 => exact hq0
        have hqzero := ih (quotLinear r p) rs hqlen hnd_rs hrs_len hqroots x
        rw [hfactor x, hqzero, mul_zero]

end RatQ
