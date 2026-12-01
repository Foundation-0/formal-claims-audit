-- SPDX-License-Identifier: MIT
/-
Exact cleared-denominator Harder-Narasimhan concave polygon for a finite
rank/degree profile: global upper-envelope domination, filtration uniqueness,
constructive existence, and sub-chain strict domination. This is the combinatorial
upper-hull (concave polygon) statement for one rank/degree profile; it does not
formalize HN filtrations of vector bundles or lattices.

The final part formalizes integer polymatroids on `Fin m` (normalized, monotone,
`IsSubmodular`), proves nonnegativity of conditional mutual information, the
polymatroid fibring identity and fibring drop, and gives a concrete coverage
polymatroid on `Fin 6` on which the fibring defect equals `1`.

Pure `Init` Lean 4.36.0: axioms `[propext, Quot.sound]` only, no Mathlib, no
`Classical.choice`, no division by zero.
-/
import RatQ

namespace HarderNarasimhanPolygon

-- ============================================================
-- Exact Cleared-Denominator Rank/Degree Profile & Slopes
-- ============================================================

/-- Finite rank-degree profile `(r, d)` on `{0, 1, ..., n}` with strictly increasing ranks. -/
structure RankDegProfile (n : Nat) where
  r : Nat → Int
  d : Nat → Int
  r_strictMono : ∀ a b, a < b → b ≤ n → r a < r b

/-- Rank increment `Δr(a, b) = r(b) - r(a)`. -/
def dr {n : Nat} (P : RankDegProfile n) (a b : Nat) : Int := P.r b - P.r a

/-- Degree increment `Δd(a, b) = d(b) - d(a)`. -/
def dd {n : Nat} (P : RankDegProfile n) (a b : Nat) : Int := P.d b - P.d a

/-- Cleared-denominator slope inequality `μ(a, b) ≤ μ(c, e)` (zero division). -/
def slopeLe {n : Nat} (P : RankDegProfile n) (a b c e : Nat) : Prop :=
  dd P a b * dr P c e ≤ dd P c e * dr P a b

/-- Cleared-denominator strict slope inequality `μ(a, b) < μ(c, e)` (zero division). -/
def slopeLt {n : Nat} (P : RankDegProfile n) (a b c e : Nat) : Prop :=
  dd P a b * dr P c e < dd P c e * dr P a b

/-- Cleared-denominator slope equality `μ(a, b) = μ(c, e)` (zero division). -/
def slopeEq {n : Nat} (P : RankDegProfile n) (a b c e : Nat) : Prop :=
  dd P a b * dr P c e = dd P c e * dr P a b

instance {n : Nat} (P : RankDegProfile n) (a b c e : Nat) : Decidable (slopeLe P a b c e) :=
  inferInstanceAs (Decidable (dd P a b * dr P c e ≤ dd P c e * dr P a b))

instance {n : Nat} (P : RankDegProfile n) (a b c e : Nat) : Decidable (slopeLt P a b c e) :=
  inferInstanceAs (Decidable (dd P a b * dr P c e < dd P c e * dr P a b))

theorem dr_pos {n : Nat} (P : RankDegProfile n) {a b : Nat} (hab : a < b) (hb : b ≤ n) :
    0 < dr P a b := by
  have h := P.r_strictMono a b hab hb
  unfold dr; omega

private theorem int_mul_le_mul_pos {x y z : Int} (hz : 0 < z) (h : x ≤ y) : x * z ≤ y * z := by
  have hnn : 0 ≤ (y - x) * z := Int.mul_nonneg (by omega) (Int.le_of_lt hz)
  rw [Int.sub_mul] at hnn; omega

private theorem int_mul_lt_mul_pos {x y z : Int} (hz : 0 < z) (h : x < y) : x * z < y * z := by
  have hpos : 0 < (y - x) * z := Int.mul_pos (by omega) hz
  rw [Int.sub_mul] at hpos; omega

private theorem int_le_of_mul_le_pos {x y z : Int} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · have hpos : 0 < (x - y) * z := Int.mul_pos (by omega) hz
    rw [Int.sub_mul] at hpos; omega

private theorem int_lt_of_mul_lt_pos {x y z : Int} (hz : 0 < z) (h : x * z < y * z) : x < y := by
  by_cases hlt : x < y
  · exact hlt
  · have hnn : 0 ≤ (x - y) * z := Int.mul_nonneg (by omega) (Int.le_of_lt hz)
    rw [Int.sub_mul] at hnn; omega

theorem slopeLe_refl {n : Nat} (P : RankDegProfile n) (a b : Nat) : slopeLe P a b a b :=
  Int.le_refl _

theorem slopeLe_trans {n : Nat} (P : RankDegProfile n) {a b c e u v : Nat}
    (h1 : slopeLe P a b c e) (h2 : slopeLe P c e u v)
    (hce : 0 < dr P c e) (hab : 0 < dr P a b) (huv : 0 < dr P u v) :
    slopeLe P a b u v := by
  unfold slopeLe at h1 h2 ⊢
  have hm1 : dd P a b * dr P c e * dr P u v ≤ dd P c e * dr P a b * dr P u v :=
    int_mul_le_mul_pos huv h1
  have hm2 : dd P c e * dr P u v * dr P a b ≤ dd P u v * dr P c e * dr P a b :=
    int_mul_le_mul_pos hab h2
  have hmid : dd P c e * dr P a b * dr P u v = dd P c e * dr P u v * dr P a b := by ac_rfl
  have htr : dd P a b * dr P c e * dr P u v ≤ dd P u v * dr P c e * dr P a b :=
    Int.le_trans hm1 (hmid ▸ hm2)
  have hL : dd P a b * dr P c e * dr P u v = (dd P a b * dr P u v) * dr P c e := by ac_rfl
  have hR : dd P u v * dr P c e * dr P a b = (dd P u v * dr P a b) * dr P c e := by ac_rfl
  rw [hL, hR] at htr
  exact int_le_of_mul_le_pos hce htr

theorem slopeLt_of_le_of_lt {n : Nat} (P : RankDegProfile n) {a b c e u v : Nat}
    (h1 : slopeLe P a b c e) (h2 : slopeLt P c e u v)
    (hce : 0 < dr P c e) (hab : 0 < dr P a b) (huv : 0 < dr P u v) :
    slopeLt P a b u v := by
  unfold slopeLe at h1
  unfold slopeLt at h2 ⊢
  have hm1 : dd P a b * dr P c e * dr P u v ≤ dd P c e * dr P a b * dr P u v :=
    int_mul_le_mul_pos huv h1
  have hm2 : dd P c e * dr P u v * dr P a b < dd P u v * dr P c e * dr P a b :=
    int_mul_lt_mul_pos hab h2
  have hmid : dd P c e * dr P a b * dr P u v = dd P c e * dr P u v * dr P a b := by ac_rfl
  have htr : dd P a b * dr P c e * dr P u v < dd P u v * dr P c e * dr P a b :=
    Int.lt_of_le_of_lt hm1 (hmid ▸ hm2)
  have hL : dd P a b * dr P c e * dr P u v = (dd P a b * dr P u v) * dr P c e := by ac_rfl
  have hR : dd P u v * dr P c e * dr P a b = (dd P u v * dr P a b) * dr P c e := by ac_rfl
  rw [hL, hR] at htr
  exact int_lt_of_mul_lt_pos hce htr

theorem slopeLt_of_lt_of_le {n : Nat} (P : RankDegProfile n) {a b c e u v : Nat}
    (h1 : slopeLt P a b c e) (h2 : slopeLe P c e u v)
    (hce : 0 < dr P c e) (hab : 0 < dr P a b) (huv : 0 < dr P u v) :
    slopeLt P a b u v := by
  unfold slopeLt at h1 ⊢
  unfold slopeLe at h2
  have hm1 : dd P a b * dr P c e * dr P u v < dd P c e * dr P a b * dr P u v :=
    int_mul_lt_mul_pos huv h1
  have hm2 : dd P c e * dr P u v * dr P a b ≤ dd P u v * dr P c e * dr P a b :=
    int_mul_le_mul_pos hab h2
  have hmid : dd P c e * dr P a b * dr P u v = dd P c e * dr P u v * dr P a b := by ac_rfl
  have htr : dd P a b * dr P c e * dr P u v < dd P u v * dr P c e * dr P a b :=
    Int.lt_of_lt_of_le hm1 (hmid ▸ hm2)
  have hL : dd P a b * dr P c e * dr P u v = (dd P a b * dr P u v) * dr P c e := by ac_rfl
  have hR : dd P u v * dr P c e * dr P a b = (dd P u v * dr P a b) * dr P c e := by ac_rfl
  rw [hL, hR] at htr
  exact int_lt_of_mul_lt_pos hce htr

theorem slopeLt_trans {n : Nat} (P : RankDegProfile n) {a b c e u v : Nat}
    (h1 : slopeLt P a b c e) (h2 : slopeLt P c e u v)
    (hce : 0 < dr P c e) (hab : 0 < dr P a b) (huv : 0 < dr P u v) :
    slopeLt P a b u v :=
  slopeLt_of_le_of_lt P (Int.le_of_lt h1) h2 hce hab huv

/-- Exact cleared-denominator mediant cross-product identity:
`Δd(a,b) Δr(a,c) - Δd(a,c) Δr(a,b) = Δd(a,b) Δr(b,c) - Δd(b,c) Δr(a,b)`. -/
theorem mediant_cross_identity {n : Nat} (P : RankDegProfile n) (a b c : Nat) :
    dd P a b * dr P a c - dd P a c * dr P a b =
    dd P a b * dr P b c - dd P b c * dr P a b := by
  have hdr : dr P a c = dr P a b + dr P b c := by unfold dr; omega
  have hdd : dd P a c = dd P a b + dd P b c := by unfold dd; omega
  rw [hdr, hdd, Int.mul_add, Int.add_mul]
  omega

/-- Dual cleared-denominator mediant cross-product identity:
`Δd(a,c) Δr(b,c) - Δd(b,c) Δr(a,c) = Δd(a,b) Δr(b,c) - Δd(b,c) Δr(a,b)`. -/
theorem mediant_cross_identity_right {n : Nat} (P : RankDegProfile n) (a b c : Nat) :
    dd P a c * dr P b c - dd P b c * dr P a c =
    dd P a b * dr P b c - dd P b c * dr P a b := by
  have hdr : dr P a c = dr P a b + dr P b c := by unfold dr; omega
  have hdd : dd P a c = dd P a b + dd P b c := by unfold dd; omega
  rw [hdr, hdd, Int.add_mul, Int.mul_add]
  omega

theorem mediant_le_iff_left {n : Nat} (P : RankDegProfile n) (a b c : Nat) :
    slopeLe P a b a c ↔ slopeLe P a b b c := by
  unfold slopeLe
  have h := mediant_cross_identity P a b c
  constructor <;> intro h1 <;> omega

theorem mediant_le_iff_right {n : Nat} (P : RankDegProfile n) (a b c : Nat) :
    slopeLe P a b a c ↔ slopeLe P a c b c := by
  unfold slopeLe
  have h1 := mediant_cross_identity P a b c
  have h2 := mediant_cross_identity_right P a b c
  constructor <;> intro h3 <;> omega

theorem mediant_gt_iff_left {n : Nat} (P : RankDegProfile n) (a b c : Nat) :
    slopeLt P a c a b ↔ slopeLt P b c a b := by
  unfold slopeLt
  have h := mediant_cross_identity P a b c
  constructor <;> intro h1 <;> omega

theorem mediant_gt_iff_right {n : Nat} (P : RankDegProfile n) (a b c : Nat) :
    slopeLt P a c a b ↔ slopeLt P b c a c := by
  unfold slopeLt
  have h1 := mediant_cross_identity P a b c
  have h2 := mediant_cross_identity_right P a b c
  constructor <;> intro h3 <;> omega

/-- Slope lower bound combines across concatenation `[x, y]` and `[y, z]`. -/
theorem slopeLt_concat_right {n : Nat} (P : RankDegProfile n) {a b x y z : Nat}
    (h1 : slopeLt P a b x y) (h2 : slopeLt P a b y z) :
    slopeLt P a b x z := by
  unfold slopeLt at h1 h2 ⊢
  have hdr : dr P x z = dr P x y + dr P y z := by unfold dr; omega
  have hdd : dd P x z = dd P x y + dd P y z := by unfold dd; omega
  rw [hdr, hdd, Int.mul_add, Int.add_mul]
  omega

-- ============================================================
-- Chains & Harder-Narasimhan Filtration Specification
-- ============================================================

/-- Strictly increasing index list `x_0 < x_1 < ... < x_k`. -/
def StrictlyInc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlyInc (b :: rest)

/-- All indices bounded by `n`. -/
def AllLe (n : Nat) : List Nat → Prop
  | [] => True
  | a :: rest => a ≤ n ∧ AllLe n rest

/-- Strictly decreasing consecutive slopes `μ(x_0, x_1) > μ(x_1, x_2) > ... > μ(x_{k-1}, x_k)`. -/
def StrictSlopesDec {n : Nat} (P : RankDegProfile n) : List Nat → Prop
  | a :: b :: c :: rest => slopeLt P b c a b ∧ StrictSlopesDec P (b :: c :: rest)
  | _ => True

theorem strictSlopesDec_tail {n : Nat} {P : RankDegProfile n} {x : Nat} {rest : List Nat}
    (h : StrictSlopesDec P (x :: rest)) : StrictSlopesDec P rest := by
  cases rest with
  | nil => trivial
  | cons y tl =>
    cases tl with
    | nil => trivial
    | cons _ _ => exact h.2

/-- Harder-Narasimhan semistability on every segment:
every intermediate point `y ∈ (a, b)` lies on or below chord `[a, b]`. -/
def SemistableSegs {n : Nat} (P : RankDegProfile n) : List Nat → Prop
  | a :: b :: rest => (∀ y, a < y → y < b → slopeLe P a y a b) ∧ SemistableSegs P (b :: rest)
  | _ => True

/-- Consecutive segment relation `(a, b)` in chain `xs`. -/
def IsAdj (a b : Nat) : List Nat → Prop
  | x :: y :: rest => (a = x ∧ b = y) ∨ IsAdj a b (y :: rest)
  | _ => False

/-- Full Harder-Narasimhan filtration predicate for a finite chain on `{0, ..., n}`. -/
structure IsHNFiltration {n : Nat} (P : RankDegProfile n) (xs : List Nat) : Prop where
  head_zero : xs.head? = some 0
  last_n : xs.getLast? = some n
  strict_inc : StrictlyInc xs
  all_le : AllLe n xs
  slopes_dec : StrictSlopesDec P xs
  semistable : SemistableSegs P xs

-- ============================================================
-- Helper Lemmas on Strictly Increasing Lists
-- ============================================================

theorem allLe_of_mem {n : Nat} {xs : List Nat} (h : AllLe n xs) {x : Nat} (hx : x ∈ xs) : x ≤ n := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    cases hx with
    | head => exact h.1
    | tail _ hmem => exact ih h.2 hmem

theorem strictlyInc_lt_of_mem {a : Nat} {rest : List Nat}
    (hinc : StrictlyInc (a :: rest)) {z : Nat} (hz : z ∈ rest) : a < z := by
  induction rest generalizing a with
  | nil => cases hz
  | cons b tl ih =>
    cases hz with
    | head => exact hinc.1
    | tail _ hmem => exact Nat.lt_trans hinc.1 (ih hinc.2 hmem)

theorem isAdj_lt {a b : Nat} {xs : List Nat} (hinc : StrictlyInc xs) (hadj : IsAdj a b xs) : a < b := by
  induction xs with
  | nil => cases hadj
  | cons x rest ih =>
    cases rest with
    | nil => cases hadj
    | cons y tl =>
      cases hadj with
      | inl h => rw [h.1, h.2]; exact hinc.1
      | inr h => exact ih hinc.2 h

theorem isAdj_mem {a b : Nat} {xs : List Nat} (hadj : IsAdj a b xs) : a ∈ xs ∧ b ∈ xs := by
  induction xs with
  | nil => cases hadj
  | cons x rest ih =>
    cases rest with
    | nil => cases hadj
    | cons y tl =>
      cases hadj with
      | inl h =>
        rw [h.1, h.2]
        exact ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩
      | inr h =>
        obtain ⟨ha, hb⟩ := ih h
        exact ⟨List.Mem.tail _ ha, List.Mem.tail _ hb⟩

theorem strictlyInc_le_of_head_mem {x0 x : Nat} {rest : List Nat}
    (hinc : StrictlyInc (x0 :: rest)) (hx : x ∈ x0 :: rest) : x0 ≤ x := by
  cases hx with
  | head => exact Nat.le_refl _
  | tail _ hmem => exact Nat.le_of_lt (strictlyInc_lt_of_mem hinc hmem)

theorem strictlyInc_eq_of_mem_iff : ∀ {xs ys : List Nat},
    StrictlyInc xs → StrictlyInc ys → (∀ z, z ∈ xs ↔ z ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hiff => absurd ((hiff y).mpr (List.Mem.head _)) (by simp)
  | x :: _, [], _, _, hiff => absurd ((hiff x).mp (List.Mem.head _)) (by simp)
  | x :: xs, y :: ys, hix, hiy, hiff => by
    have hx_le_y : x ≤ y := strictlyInc_le_of_head_mem hix ((hiff y).mpr (List.Mem.head _))
    have hy_le_x : y ≤ x := strictlyInc_le_of_head_mem hiy ((hiff x).mp (List.Mem.head _))
    have hxy : x = y := Nat.le_antisymm hx_le_y hy_le_x
    subst hxy
    congr 1
    apply strictlyInc_eq_of_mem_iff
    · cases xs with | nil => trivial | cons _ _ => exact hix.2
    · cases ys with | nil => trivial | cons _ _ => exact hiy.2
    · intro z
      constructor
      · intro hz
        have hlt : x < z := strictlyInc_lt_of_mem hix hz
        have hz' := (hiff z).mp (List.Mem.tail _ hz)
        cases hz' with
        | head => exfalso; omega
        | tail _ hmem => exact hmem
      · intro hz
        have hlt : x < z := strictlyInc_lt_of_mem hiy hz
        have hz' := (hiff z).mpr (List.Mem.tail _ hz)
        cases hz' with
        | head => exfalso; omega
        | tail _ hmem => exact hmem

theorem bracket_in_chain : ∀ {xs : List Nat} {x0 xn y : Nat},
    xs.head? = some x0 → xs.getLast? = some xn → StrictlyInc xs →
    x0 < y → y < xn → y ∉ xs →
    ∃ a b, IsAdj a b xs ∧ a < y ∧ y < b
  | [], _, _, _, hhead, _, _, _, _, _ => by cases hhead
  | [x], x0, xn, y, hhead, hlast, _, h1, h2, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exfalso; omega
  | x :: z :: rest, x0, xn, y, hhead, hlast, hinc, h1, h2, hnotmem => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    by_cases hyz : y < z
    · exact ⟨x, z, Or.inl ⟨rfl, rfl⟩, h1, hyz⟩
    · have hne : y ≠ z := fun heq => hnotmem (heq ▸ List.Mem.tail _ (List.Mem.head _))
      have hzy : z < y := by omega
      have hlast' : (z :: rest).getLast? = some xn := by
        simpa [List.getLast?_cons_cons] using hlast
      have hnotmem' : y ∉ z :: rest := fun hm => hnotmem (List.Mem.tail _ hm)
      obtain ⟨a, b, hadj, ha, hb⟩ := bracket_in_chain rfl hlast' hinc.2 hzy h2 hnotmem'
      exact ⟨a, b, Or.inr hadj, ha, hb⟩

-- ============================================================
-- Theorem B1: Strict Sub-Chain Domination & Cross-Product Concavity
-- ============================================================

/-- In any strictly decreasing slope chain `a :: b :: rest`, every subsequent segment
`(u, v)` in `b :: rest` has strictly smaller slope than `(a, b)`. -/
theorem strictSlopesDec_adj_lt {n : Nat} (P : RankDegProfile n) :
    ∀ {a b : Nat} {rest : List Nat},
      StrictlyInc (a :: b :: rest) → AllLe n (a :: b :: rest) →
      StrictSlopesDec P (a :: b :: rest) →
      ∀ {u v : Nat}, IsAdj u v (b :: rest) → slopeLt P u v a b
  | _, _, [], _, _, _, _, _, hadj => by cases hadj
  | a, b, c :: tl, hinc, hle, hdec, u, v, hadj => by
    cases hadj with
    | inl h =>
      rw [h.1, h.2]
      exact hdec.1
    | inr h =>
      have hrec : slopeLt P u v b c :=
        strictSlopesDec_adj_lt P hinc.2 hle.2 hdec.2 h
      have huv_lt := isAdj_lt hinc.2.2 h
      have ⟨_, hv_mem⟩ := isAdj_mem h
      have hv_le := allLe_of_mem hle.2.2 hv_mem
      exact slopeLt_trans P hrec hdec.1
        (dr_pos P hinc.2.1 hle.2.2.1)
        (dr_pos P huv_lt hv_le)
        (dr_pos P hinc.1 hle.2.1)

/-- For any strictly decreasing slope chain `a :: b :: rest`, every vertex `z ∈ rest`
satisfies `μ(b, z) < μ(a, b)` and `μ(a, z) < μ(a, b)` (exact cross-product strict concavity!). -/
theorem strictSlopesDec_right_dom {n : Nat} (P : RankDegProfile n) :
    ∀ {a b : Nat} {rest : List Nat},
      StrictlyInc (a :: b :: rest) → AllLe n (a :: b :: rest) →
      StrictSlopesDec P (a :: b :: rest) →
      ∀ {z : Nat}, z ∈ rest → slopeLt P b z a b ∧ slopeLt P a z a b
  | _, _, [], _, _, _, _, hz => by cases hz
  | a, b, c :: tl, hinc, hle, hdec, z, hz => by
    cases hz with
    | head =>
      exact ⟨hdec.1, (mediant_gt_iff_left P a b c).mpr hdec.1⟩
    | tail _ hmem =>
      have ⟨_, hbz_bc⟩ := strictSlopesDec_right_dom P hinc.2 hle.2 hdec.2 hmem
      have hbz_lt : b < z := Nat.lt_trans hinc.2.1 (strictlyInc_lt_of_mem hinc.2.2 hmem)
      have hz_le : z ≤ n := allLe_of_mem hle.2.2.2 hmem
      have hbz_ab : slopeLt P b z a b :=
        slopeLt_trans P hbz_bc hdec.1
          (dr_pos P hinc.2.1 hle.2.2.1)
          (dr_pos P hbz_lt hz_le)
          (dr_pos P hinc.1 hle.2.1)
      exact ⟨hbz_ab, (mediant_gt_iff_left P a b z).mpr hbz_ab⟩

/--
**Exact Cross-Product Strict Concavity / Sub-Chain Domination Theorem:**
Given ANY strictly decreasing slope chain `xs` (`μ_1 > μ_2 > ... > μ_k`) and ANY three
vertices `u < v < w` belonging to `xs`, the vertex `(r(v), d(v))` lies STRICTLY ABOVE
the chord from `(r(u), d(u))` to `(r(w), d(w))`:
`(d(v) - d(u)) * (r(w) - r(u)) > (d(w) - d(u)) * (r(v) - r(u))`.
Hence a strictly decreasing slope filtration strictly dominates every proper sub-chain!
-/
theorem strictSlopesDec_subchain_strict_domination {n : Nat} (P : RankDegProfile n) :
    ∀ {xs : List Nat}, StrictlyInc xs → AllLe n xs → StrictSlopesDec P xs →
      ∀ {u v w : Nat}, u ∈ xs → v ∈ xs → w ∈ xs → u < v → v < w →
      (P.d w - P.d u) * (P.r v - P.r u) < (P.d v - P.d u) * (P.r w - P.r u)
  | [], _, _, _, _, _, _, hu, _, _, _, _ => by cases hu
  | [x], _, _, _, u, v, _, hu, hv, _, huv, _ => by
    cases hu with
    | head =>
      cases hv with
      | head => exfalso; omega
      | tail _ h => cases h
    | tail _ h => cases h
  | x :: y :: rest, hinc, hle, hdec, u, v, w, hu, hv, hw, huv, hvw => by
    cases hu with
    | head =>
      -- `u = x`, so `v ∈ y :: rest` and `w ∈ rest`
      cases hv with
      | head => exfalso; omega
      | tail _ hv_yr =>
        cases hv_yr with
        | head =>
          -- `v = y`, so `w ∈ rest`
          cases hw with
          | head => exfalso; omega
          | tail _ hw_yr =>
            cases hw_yr with
            | head => exfalso; omega
            | tail _ hw_r =>
              exact (strictSlopesDec_right_dom P hinc hle hdec hw_r).2
        | tail _ hv_r =>
          -- `x < y < v < w`, both `v, w ∈ rest`
          have hy_lt_v : y < v := strictlyInc_lt_of_mem hinc.2 hv_r
          have hw_yr : w ∈ y :: rest := by
            cases hw with
            | head => exfalso; omega
            | tail _ hm => exact hm
          have hw_r : w ∈ rest := by
            cases hw_yr with
            | head => exfalso; omega
            | tail _ hm => exact hm
          -- By IH on `y :: rest`: `slopeLt P y w y v`
          have h_yw_yv : slopeLt P y w y v :=
            strictSlopesDec_subchain_strict_domination P hinc.2 hle.2 (strictSlopesDec_tail hdec)
              (List.Mem.head _) (List.Mem.tail _ hv_r) hw_yr hy_lt_v hvw
          -- Equivalently `slopeLt P v w y v`
          have h_vw_yv : slopeLt P v w y v := (mediant_gt_iff_left P y v w).mp h_yw_yv
          -- From `strictSlopesDec_right_dom` on `x :: y :: rest` at `v ∈ rest`: `slopeLt P y v x y`
          have h_yv_xy : slopeLt P y v x y := (strictSlopesDec_right_dom P hinc hle hdec hv_r).1
          -- By mediant: `slopeLt P y v x y ↔ slopeLt P y v x v`
          have h_yv_xv : slopeLt P y v x v :=
            (mediant_gt_iff_right P x y v).mp ((mediant_gt_iff_left P x y v).mpr h_yv_xy)
          have hv_le : v ≤ n := allLe_of_mem hle.2.2 hv_r
          have hw_le : w ≤ n := allLe_of_mem hle.2.2 hw_r
          -- Transitivity: `μ(v, w) < μ(y, v) < μ(x, v)` -> `μ(v, w) < μ(x, v)` -> `μ(x, w) < μ(x, v)`!
          have h_vw_xv : slopeLt P v w x v :=
            slopeLt_trans P h_vw_yv h_yv_xv
              (dr_pos P hy_lt_v hv_le)
              (dr_pos P hvw hw_le)
              (dr_pos P huv hv_le)
          exact (mediant_gt_iff_left P x v w).mpr h_vw_xv
    | tail _ hu_yr =>
      have hv_yr : v ∈ y :: rest := by
        cases hv with
        | head =>
          have hxu : x < u := strictlyInc_lt_of_mem hinc hu_yr
          exfalso; omega
        | tail _ hm => exact hm
      have hw_yr : w ∈ y :: rest := by
        cases hw with
        | head =>
          have hxu : x < u := strictlyInc_lt_of_mem hinc hu_yr
          exfalso; omega
        | tail _ hm => exact hm
      exact strictSlopesDec_subchain_strict_domination P hinc.2 hle.2 (strictSlopesDec_tail hdec)
        hu_yr hv_yr hw_yr huv hvw

-- ============================================================
-- Theorem B2: Global Upper-Concave-Envelope Theorem
-- ============================================================

/-- Upper envelope for points to the right of `a` along segment `(a, b)`. -/
theorem hn_upper_right {n : Nat} (P : RankDegProfile n) :
    ∀ {a b : Nat} {rest : List Nat},
      (a :: b :: rest).getLast? = some n →
      StrictlyInc (a :: b :: rest) → AllLe n (a :: b :: rest) →
      StrictSlopesDec P (a :: b :: rest) → SemistableSegs P (a :: b :: rest) →
      ∀ y, a ≤ y → y ≤ n →
        (P.d y - P.d a) * (P.r b - P.r a) ≤ (P.d b - P.d a) * (P.r y - P.r a) ∧
        (b < y → (P.d y - P.d a) * (P.r b - P.r a) < (P.d b - P.d a) * (P.r y - P.r a))
  | a, b, [], hlast, _, _, _, hss, y, hay, hyn => by
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    constructor
    · by_cases hya : y = a
      · subst hya; rw [Int.sub_self, Int.sub_self, Int.zero_mul, Int.mul_zero]; exact Int.le_refl 0
      · by_cases hyb : y = b
        · subst hyb; exact Int.le_refl _
        · exact hss.1 y (by omega) (by omega)
    · intro hby; exfalso; omega
  | a, b, c :: tl, hlast, hinc, hle, hdec, hss, y, hay, hyn => by
    by_cases hyb : y ≤ b
    · constructor
      · by_cases hya : y = a
        · subst hya; rw [Int.sub_self, Int.sub_self, Int.zero_mul, Int.mul_zero]; exact Int.le_refl 0
        · by_cases hyeqb : y = b
          · subst hyeqb; exact Int.le_refl _
          · exact hss.1 y (by omega) (by omega)
      · intro hby; exfalso; omega
    · have hby : b < y := by omega
      have hlast' : (b :: c :: tl).getLast? = some n := by
        simpa [List.getLast?_cons_cons] using hlast
      have hrec := (hn_upper_right P hlast' hinc.2 hle.2 hdec.2 hss.2 y (Nat.le_of_lt hby) hyn).1
      have hlt_by_ab : slopeLt P b y a b :=
        slopeLt_of_le_of_lt P hrec hdec.1
          (dr_pos P hinc.2.1 hle.2.2.1)
          (dr_pos P hby hyn)
          (dr_pos P hinc.1 hle.2.1)
      have hlt_ay_ab : slopeLt P a y a b := (mediant_gt_iff_left P a b y).mpr hlt_by_ab
      exact ⟨Int.le_of_lt hlt_ay_ab, fun _ => hlt_ay_ab⟩

/-- Strict upper envelope for points strictly to the left of segment `(a, b)`. -/
theorem hn_upper_left {n : Nat} (P : RankDegProfile n) :
    ∀ {xs : List Nat} {x0 a b : Nat},
      xs.head? = some x0 →
      StrictlyInc xs → AllLe n xs → StrictSlopesDec P xs → SemistableSegs P xs →
      IsAdj a b xs →
      ∀ y, x0 ≤ y → y < a → slopeLt P a b y a
  | [], _, _, _, hhead, _, _, _, _, _, _, _, _ => by cases hhead
  | [_], _, _, _, _, _, _, _, _, hadj, _, _, _ => by cases hadj
  | u :: v :: rest, x0, a, b, hhead, hinc, hle, hdec, hss, hadj, y, hx0y, hya => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases hadj with
    | inl h =>
      rw [h.1] at hya
      exfalso; omega
    | inr hadj' =>
      by_cases hvy : v ≤ y
      · exact hn_upper_left P rfl hinc.2 hle.2 (strictSlopesDec_tail hdec) hss.2 hadj' y hvy hya
      · have hyv : y < v := by omega
        have hab_lt_uv : slopeLt P a b u v := strictSlopesDec_adj_lt P hinc hle hdec hadj'
        have huv_le_yv : slopeLe P u v y v := by
          by_cases hyu : y = u
          · subst hyu; exact slopeLe_refl P y v
          · exact (mediant_le_iff_right P u y v).mp (hss.1 y (by omega) hyv)
        have hab_lt := isAdj_lt hinc.2 hadj'
        have ⟨_, hb_mem⟩ := isAdj_mem hadj'
        have hb_le := allLe_of_mem hle.2 hb_mem
        have hab_lt_yv : slopeLt P a b y v :=
          slopeLt_of_lt_of_le P hab_lt_uv huv_le_yv
            (dr_pos P hinc.1 hle.2.1)
            (dr_pos P hab_lt hb_le)
            (dr_pos P hyv hle.2.1)
        by_cases hva : v = a
        · subst hva; exact hab_lt_yv
        · have hv_mem_a : v ≤ a := strictlyInc_le_of_head_mem hinc.2 (isAdj_mem hadj').1
          have hva_lt : v < a := by omega
          have hab_lt_va : slopeLt P a b v a :=
            hn_upper_left P rfl hinc.2 hle.2 (strictSlopesDec_tail hdec) hss.2 hadj' v (Nat.le_refl v) hva_lt
          exact slopeLt_concat_right P hab_lt_yv hab_lt_va

/--
**Global Harder-Narasimhan Upper-Concave-Envelope Theorem:**
For EVERY HN filtration `xs` of `P`, EVERY consecutive segment `(a, b)` of `xs`,
and EVERY point `y ∈ {0, ..., n}`, the supporting line through `(r(a), d(a))` and
`(r(b), d(b))` lies globally on or above `(r(y), d(y))`, and STRICTLY above whenever
`y < a` or `b < y`.
-/
theorem hn_global_upper_envelope {n : Nat} (P : RankDegProfile n) {xs : List Nat}
    (hHN : IsHNFiltration P xs) {a b : Nat} (hadj : IsAdj a b xs)
    (y : Nat) (hy : y ≤ n) :
    (P.d y - P.d a) * (P.r b - P.r a) ≤ (P.d b - P.d a) * (P.r y - P.r a) ∧
    (y < a ∨ b < y → (P.d y - P.d a) * (P.r b - P.r a) < (P.d b - P.d a) * (P.r y - P.r a)) := by
  by_cases hya : y < a
  · have hlt : slopeLt P a b y a :=
      hn_upper_left P hHN.head_zero hHN.strict_inc hHN.all_le hHN.slopes_dec hHN.semistable
        hadj y (Nat.zero_le y) hya
    unfold slopeLt dd dr at hlt
    -- Rewrite `(d(b)-d(a))*(r(a)-r(y)) < (d(a)-d(y))*(r(b)-r(a))`
    have hlt' : (P.d y - P.d a) * (P.r b - P.r a) < (P.d b - P.d a) * (P.r y - P.r a) := by
      have h1 : (P.d y - P.d a) * (P.r b - P.r a) = -((P.d a - P.d y) * (P.r b - P.r a)) := by
        rw [← Int.neg_mul]; congr 1; omega
      have h2 : (P.d b - P.d a) * (P.r y - P.r a) = -((P.d b - P.d a) * (P.r a - P.r y)) := by
        rw [← Int.mul_neg]; congr 1; omega
      omega
    exact ⟨Int.le_of_lt hlt', fun _ => hlt'⟩
  · have hay : a ≤ y := by omega
    -- Extract the suffix starting at `a :: b :: rest`
    have hRec : ∀ {zs : List Nat}, zs.getLast? = some n → StrictlyInc zs → AllLe n zs →
        StrictSlopesDec P zs → SemistableSegs P zs → IsAdj a b zs →
        (P.d y - P.d a) * (P.r b - P.r a) ≤ (P.d b - P.d a) * (P.r y - P.r a) ∧
        (b < y → (P.d y - P.d a) * (P.r b - P.r a) < (P.d b - P.d a) * (P.r y - P.r a)) := by
      intro zs
      induction zs with
      | nil => intro _ _ _ _ _ hadj; cases hadj
      | cons x rest ih =>
        intro hlast hinc hle hdec hss hadj_z
        cases rest with
        | nil => cases hadj_z
        | cons z tl =>
          cases hadj_z with
          | inl h =>
            obtain ⟨rfl, rfl⟩ := h
            exact hn_upper_right P hlast hinc hle hdec hss y hay hy
          | inr h =>
            have hlast' : (z :: tl).getLast? = some n := by
              simpa [List.getLast?_cons_cons] using hlast
            exact ih hlast' hinc.2 hle.2 (strictSlopesDec_tail hdec) hss.2 h
    have ⟨h1, h2⟩ := hRec hHN.last_n hHN.strict_inc hHN.all_le hHN.slopes_dec hHN.semistable hadj
    exact ⟨h1, fun hor => by
      cases hor with
      | inl h => exfalso; omega
      | inr h => exact h2 h⟩

-- ============================================================
-- Theorem B3: Exact Harder-Narasimhan Filtration Uniqueness
-- ============================================================

private def natListMemDec (x : Nat) : (xs : List Nat) → Decidable (x ∈ xs)
  | [] => isFalse (fun h => by cases h)
  | y :: ys =>
    if h : x = y then isTrue (h ▸ List.Mem.head ys)
    else match natListMemDec x ys with
      | isTrue hm => isTrue (List.Mem.tail y hm)
      | isFalse hnm => isFalse (fun hm => by
          cases hm with
          | head => exact h rfl
          | tail _ m => exact hnm m)

private theorem mem_of_hn_sub {n : Nat} (P : RankDegProfile n) {xs ys : List Nat}
    (hX : IsHNFiltration P xs) (hY : IsHNFiltration P ys)
    {v : Nat} (hv : v ∈ ys) : v ∈ xs := by
  -- Endpoints 0 and n are always in `xs`
  have h0_mem : 0 ∈ xs := by
    cases xs with
    | nil => cases hX.head_zero
    | cons a _ =>
      have h := hX.head_zero
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h; exact List.Mem.head _
  have hn_mem : n ∈ xs := by
    exact List.mem_of_getLast? hX.last_n
  have hv_le : v ≤ n := allLe_of_mem hY.all_le hv
  by_cases hv0 : v = 0
  · subst hv0; exact h0_mem
  by_cases hvn : v = n
  · subst hvn; exact hn_mem
  -- Now `0 < v < n`; decide membership constructively via `natListMemDec`
  match natListMemDec v xs with
  | isTrue hvx => exact hvx
  | isFalse hvx =>
    exfalso
    obtain ⟨a, b, hadjX, hav, hvb⟩ :=
      bracket_in_chain hX.head_zero hX.last_n hX.strict_inc (by omega) (by omega) hvx
    have ha_le : a ≤ n := allLe_of_mem hX.all_le (isAdj_mem hadjX).1
    have hb_le : b ≤ n := allLe_of_mem hX.all_le (isAdj_mem hadjX).2
    -- From X semistability on `(a, b)` at `v ∈ (a, b)`: `μ(a, v) ≤ μ(v, b)`
    have hX_av_vb : slopeLe P a v v b := by
      have hX_env := (hn_global_upper_envelope P hX hadjX v hv_le).1
      exact (mediant_le_iff_left P a v b).mp hX_env
    -- Extract the two adjacent segments `(p, v)` and `(v, q)` around interior vertex `v` in `ys`
    have hNeighbors : ∀ {zs : List Nat}, zs.head? = some 0 → zs.getLast? = some n →
        StrictlyInc zs → StrictSlopesDec P zs → v ∈ zs →
        ∃ p q, IsAdj p v zs ∧ IsAdj v q zs ∧ slopeLt P v q p v := by
      intro zs
      induction zs with
      | nil => intro hh _ _ _ _; cases hh
      | cons x rest ih =>
        intro hh hl hinc hdec hmem
        cases rest with
        | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          simp only [List.getLast?_singleton, Option.some.injEq] at hl
          cases hmem with
          | head => exfalso; omega
          | tail _ hm => cases hm
        | cons y tl =>
          cases hmem with
          | head =>
            simp only [List.head?_cons, Option.some.injEq] at hh
            exfalso; omega
          | tail _ hmem' =>
            cases hmem' with
            | head =>
              -- `v = y`, so `tl` must be nonempty because `v < n` and last is `n`
              cases tl with
              | nil =>
                simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
                exfalso; omega
              | cons w tl' =>
                exact ⟨x, w, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), hdec.1⟩
            | tail _ hmem_tl =>
              -- `v ∈ tl`, so recurse on `y :: tl` (with shifted head `y` -> use general helper)
              have hRec : ∀ {us : List Nat}, us.getLast? = some n → StrictlyInc us →
                  StrictSlopesDec P us → ∀ {u0 : Nat}, u0 ∈ us → u0 = v →
                  u0 ≠ us.head! →
                  ∃ p q, IsAdj p v us ∧ IsAdj v q us ∧ slopeLt P v q p v := by
                intro us
                induction us with
                | nil => intro _ _ _ _ hm; cases hm
                | cons a1 r1 ih1 =>
                  intro hl1 hinc1 hdec1 u0 hm1 heq1 hne1
                  subst heq1
                  cases r1 with
                  | nil =>
                    cases hm1 with
                    | head => exact absurd rfl hne1
                    | tail _ hm => cases hm
                  | cons a2 r2 =>
                    cases hm1 with
                    | head => exact absurd rfl hne1
                    | tail _ hm2 =>
                      cases hm2 with
                      | head =>
                        cases r2 with
                        | nil =>
                          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl1
                          exfalso; omega
                        | cons a3 r3 =>
                          exact ⟨a1, a3, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), hdec1.1⟩
                      | tail _ hm3 =>
                        have hl2 : (a2 :: r2).getLast? = some n := by
                          simpa [List.getLast?_cons_cons] using hl1
                        have hne2 : u0 ≠ (a2 :: r2).head! := by
                          have hlt : a2 < u0 := strictlyInc_lt_of_mem hinc1.2 hm3
                          change u0 ≠ a2; omega
                        obtain ⟨p, q, hp, hq, hlt⟩ := ih1 hl2 hinc1.2 (strictSlopesDec_tail hdec1) (List.Mem.tail _ hm3) rfl hne2
                        exact ⟨p, q, Or.inr hp, Or.inr hq, hlt⟩
              have hl' : (y :: tl).getLast? = some n := by
                simpa [List.getLast?_cons_cons] using hl
              have hne_y : v ≠ (y :: tl).head! := by
                have hlt : y < v := strictlyInc_lt_of_mem hinc.2 hmem_tl
                change v ≠ y; omega
              obtain ⟨p, q, hp, hq, hlt⟩ := hRec hl' hinc.2 (strictSlopesDec_tail hdec) (List.Mem.tail _ hmem_tl) rfl hne_y
              exact ⟨p, q, Or.inr hp, Or.inr hq, hlt⟩
    obtain ⟨p, q, hadj_pv, hadj_vq, h_vq_lt_pv⟩ :=
      hNeighbors hY.head_zero hY.last_n hY.strict_inc hY.slopes_dec hv
    -- From Y upper envelope on `(p, v)` at `a < v`: `μ(p, v) ≤ μ(a, v)`
    have hY_pv_av : slopeLe P p v a v := by
      have hEnv := (hn_global_upper_envelope P hY hadj_pv a ha_le).1
      -- `(d(a)-d(p))*(r(v)-r(p)) ≤ (d(v)-d(p))*(r(a)-r(p))`
      -- Subtract `(d(v)-d(p))*(r(v)-r(p))` from both sides and negate:
      unfold slopeLe dd dr
      have hsub1 : (P.d a - P.d p) * (P.r v - P.r p) - (P.d v - P.d p) * (P.r v - P.r p) =
                   -((P.d v - P.d a) * (P.r v - P.r p)) := by
        rw [← Int.sub_mul, ← Int.neg_mul]; congr 1; omega
      have hsub2 : (P.d v - P.d p) * (P.r a - P.r p) - (P.d v - P.d p) * (P.r v - P.r p) =
                   -((P.d v - P.d p) * (P.r v - P.r a)) := by
        rw [← Int.mul_sub, ← Int.mul_neg]; congr 1; omega
      omega
    -- From Y upper envelope on `(v, q)` at `b > v`: `μ(v, b) ≤ μ(v, q)`
    have hY_vb_vq : slopeLe P v b v q :=
      (hn_global_upper_envelope P hY hadj_vq b hb_le).1
    -- Chain: `μ(p, v) ≤ μ(a, v) ≤ μ(v, b) ≤ μ(v, q)`, contradicting `μ(v, q) < μ(p, v)`!
    have hpv_lt := isAdj_lt hY.strict_inc hadj_pv
    have hvq_lt := isAdj_lt hY.strict_inc hadj_vq
    have hq_le := allLe_of_mem hY.all_le (isAdj_mem hadj_vq).2
    have h1 : slopeLe P p v v b :=
      slopeLe_trans P hY_pv_av hX_av_vb
        (dr_pos P hav hv_le) (dr_pos P hpv_lt hv_le) (dr_pos P hvb hb_le)
    have h2 : slopeLe P p v v q :=
      slopeLe_trans P h1 hY_vb_vq
        (dr_pos P hvb hb_le) (dr_pos P hpv_lt hv_le) (dr_pos P hvq_lt hq_le)
    unfold slopeLe at h2
    unfold slopeLt at h_vq_lt_pv
    omega

/--
**Exact Harder-Narasimhan Filtration Uniqueness Theorem:**
Any two Harder-Narasimhan filtrations `xs` and `ys` of a finite rank-degree
profile `P` are identically equal (`xs = ys`).
-/
theorem hn_filtration_unique {n : Nat} (P : RankDegProfile n) {xs ys : List Nat}
    (hX : IsHNFiltration P xs) (hY : IsHNFiltration P ys) : xs = ys :=
  strictlyInc_eq_of_mem_iff hX.strict_inc hY.strict_inc fun _ =>
    ⟨fun hz => mem_of_hn_sub P hY hX hz, fun hz => mem_of_hn_sub P hX hY hz⟩

-- ============================================================
-- Theorem B4: Constructive Existence of the Canonical HN Filtration
-- ============================================================

/-- Scan candidates `c ∈ [a + 1, lim]` selecting the LARGEST `b` maximizing `μ(a, b)`. -/
def bestNextAux {n : Nat} (P : RankDegProfile n) (a : Nat) : Nat → Nat
  | 0 => a + 1
  | k + 1 =>
    if k + 1 ≤ a + 1 then a + 1
    else
      let prev := bestNextAux P a k
      if slopeLe P a prev a (k + 1) then k + 1 else prev

theorem bestNextAux_bounds {n : Nat} (P : RankDegProfile n) (a : Nat) :
    ∀ lim, a + 1 ≤ lim → a < bestNextAux P a lim ∧ bestNextAux P a lim ≤ lim := by
  intro lim
  induction lim with
  | zero => intro h; exact ⟨by omega, by omega⟩
  | succ k ih =>
    intro h
    unfold bestNextAux
    by_cases hle : k + 1 ≤ a + 1
    · simp only [hle, ↓reduceIte]; exact ⟨by omega, by omega⟩
    · simp only [hle, ↓reduceIte]
      have hk : a + 1 ≤ k := by omega
      obtain ⟨h1, h2⟩ := ih hk
      split
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩

theorem bestNextAux_spec {n : Nat} (P : RankDegProfile n) (a : Nat) :
    ∀ lim, a + 1 ≤ lim → lim ≤ n →
      let b := bestNextAux P a lim
      (∀ y, a < y → y ≤ lim → slopeLe P a y a b) ∧
      (∀ c, b < c → c ≤ lim → slopeLt P a c a b) := by
  intro lim
  induction lim with
  | zero => intro h _; exfalso; omega
  | succ k ih =>
    intro h hlim_n
    unfold bestNextAux
    by_cases hle : k + 1 ≤ a + 1
    · simp only [hle, ↓reduceIte]
      constructor
      · intro y hy1 hy2
        have hy : y = a + 1 := by omega
        subst hy; exact slopeLe_refl P a (a + 1)
      · intro c hc1 hc2; exfalso; omega
    · simp only [hle, ↓reduceIte]
      have hk : a + 1 ≤ k := by omega
      have hkn : k ≤ n := by omega
      obtain ⟨hPrev_max, hPrev_strict⟩ := ih hk hkn
      obtain ⟨hPrev_gt, hPrev_le⟩ := bestNextAux_bounds P a k hk
      by_cases hcmp : slopeLe P a (bestNextAux P a k) a (k + 1)
      · simp only [hcmp, ↓reduceIte]
        constructor
        · intro y hy1 hy2
          by_cases hyk : y = k + 1
          · subst hyk; exact slopeLe_refl P a (k + 1)
          · have hy_le_k : y ≤ k := by omega
            have hy_prev : slopeLe P a y a (bestNextAux P a k) := hPrev_max y hy1 hy_le_k
            exact slopeLe_trans P hy_prev hcmp
              (dr_pos P hPrev_gt (Nat.le_trans hPrev_le hkn))
              (dr_pos P hy1 (Nat.le_trans hy2 hlim_n))
              (dr_pos P (by omega) hlim_n)
        · intro c hc1 hc2; exfalso; omega
      · simp only [hcmp, ↓reduceIte]
        have hlt_k1 : slopeLt P a (k + 1) a (bestNextAux P a k) := by
          unfold slopeLe at hcmp; unfold slopeLt; omega
        constructor
        · intro y hy1 hy2
          by_cases hyk : y = k + 1
          · subst hyk; exact Int.le_of_lt hlt_k1
          · exact hPrev_max y hy1 (by omega)
        · intro c hc1 hc2
          by_cases hck : c = k + 1
          · subst hck; exact hlt_k1
          · exact hPrev_strict c hc1 (by omega)

/-- Fuel-bounded greedy HN filtration builder starting from `a ≤ n`. -/
def hnBuild {n : Nat} (P : RankDegProfile n) : Nat → Nat → List Nat
  | 0, a => [a]
  | fuel + 1, a =>
    if a < n then
      let b := bestNextAux P a n
      a :: hnBuild P fuel b
    else [a]

/-- Canonical constructive Harder-Narasimhan filtration of `P` on `{0, ..., n}`. -/
def hnFiltration {n : Nat} (P : RankDegProfile n) : List Nat :=
  hnBuild P n 0

theorem hnBuild_props {n : Nat} (P : RankDegProfile n) :
    ∀ (fuel a : Nat), a ≤ n → n - a ≤ fuel →
      (hnBuild P fuel a).head? = some a ∧
      (hnBuild P fuel a).getLast? = some n ∧
      StrictlyInc (hnBuild P fuel a) ∧
      AllLe n (hnBuild P fuel a) ∧
      StrictSlopesDec P (hnBuild P fuel a) ∧
      SemistableSegs P (hnBuild P fuel a) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a ha hfuel
    have han : a = n := by omega
    subst han
    exact ⟨rfl, rfl, trivial, ⟨Nat.le_refl _, trivial⟩, trivial, trivial⟩
  | succ f ih =>
    intro a ha hfuel
    unfold hnBuild
    by_cases hlt : a < n
    · simp only [hlt, ↓reduceIte]
      have ha1 : a + 1 ≤ n := by omega
      obtain ⟨hb_gt, hb_le⟩ := bestNextAux_bounds P a n ha1
      obtain ⟨hb_max, hb_strict⟩ := bestNextAux_spec P a n ha1 (Nat.le_refl n)
      let b := bestNextAux P a n
      have hnb_f : n - b ≤ f := by omega
      obtain ⟨hRec_head, hRec_last, hRec_inc, hRec_le, hRec_dec, hRec_ss⟩ := ih b hb_le hnb_f
      -- Unpack `hnBuild P f b = b :: rest`
      cases hEq : hnBuild P f b with
      | nil => rw [hEq] at hRec_head; cases hRec_head
      | cons b' rest =>
        rw [hEq] at hRec_head hRec_last hRec_inc hRec_le hRec_dec hRec_ss
        simp only [List.head?_cons, Option.some.injEq] at hRec_head
        subst hRec_head
        refine ⟨rfl, ?_, ⟨hb_gt, hRec_inc⟩, ⟨ha, hRec_le⟩, ?_, ?_⟩
        · simpa [List.getLast?_cons_cons] using hRec_last
        · cases rest with
          | nil => trivial
          | cons c tl =>
            refine ⟨?_, hRec_dec⟩
            have hbc : b < c := hRec_inc.1
            have hcn : c ≤ n := hRec_le.2.1
            have hac_lt_ab : slopeLt P a c a b := hb_strict c hbc hcn
            exact (mediant_gt_iff_left P a b c).mp hac_lt_ab
        · refine ⟨?_, hRec_ss⟩
          intro y hay hyb
          exact hb_max y hay (Nat.le_trans (Nat.le_of_lt hyb) hb_le)
    · simp only [hlt, ↓reduceIte]
      have han : a = n := by omega
      subst han
      exact ⟨rfl, rfl, trivial, ⟨Nat.le_refl _, trivial⟩, trivial, trivial⟩

/--
**Constructive Existence + Uniqueness of the Canonical HN Filtration:**
For EVERY finite rank-degree profile `P`, `hnFiltration P` is an HN filtration,
and EVERY HN filtration of `P` equals `hnFiltration P`.
-/
theorem hnFiltration_isHN {n : Nat} (P : RankDegProfile n) :
    IsHNFiltration P (hnFiltration P) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hnBuild_props P n 0 (Nat.zero_le n) (Nat.le_refl n)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem hn_exists_unique {n : Nat} (P : RankDegProfile n) :
    IsHNFiltration P (hnFiltration P) ∧ ∀ xs, IsHNFiltration P xs → xs = hnFiltration P :=
  ⟨hnFiltration_isHN P, fun _ hxs => hn_filtration_unique P hxs (hnFiltration_isHN P)⟩

-- ============================================================
-- Submodular Chain Concavity & Rational Polymatroid Fibring
-- ============================================================

/-- Submodular set function on bitmask subsets of `Fin m` over `Int`. -/
def IsSubmodular {m : Nat} (f : (Fin m → Bool) → Int) : Prop :=
  ∀ A B : Fin m → Bool,
    f (fun i => A i || B i) + f (fun i => A i && B i) ≤ f A + f B

/-- Consecutive range chain `[a, a+1, ..., b]` for `a ≤ b`. -/
def rangeChainFrom : Nat → Nat → List Nat
  | a, 0 => [a]
  | a, k + 1 => a :: rangeChainFrom (a + 1) k

theorem rangeChainFrom_props : ∀ (k a : Nat),
    (rangeChainFrom a k).head? = some a ∧
    (rangeChainFrom a k).getLast? = some (a + k) ∧
    StrictlyInc (rangeChainFrom a k) ∧
    AllLe (a + k) (rangeChainFrom a k) := by
  intro k
  induction k with
  | zero =>
    intro a
    exact ⟨rfl, rfl, trivial, ⟨Nat.le_refl _, trivial⟩⟩
  | succ k ih =>
    intro a
    obtain ⟨h1, h2, h3, h4⟩ := ih (a + 1)
    have hnorm : a + 1 + k = a + (k + 1) := by omega
    rw [hnorm] at h2 h4
    cases hEq : rangeChainFrom (a + 1) k with
    | nil => rw [hEq] at h1; cases h1
    | cons x rest =>
      rw [hEq] at h1 h2 h3 h4
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      simp only [rangeChainFrom, hEq]
      refine ⟨rfl, ?_, ⟨by omega, h3⟩, ⟨by omega, h4⟩⟩
      simpa [List.getLast?_cons_cons] using h2

theorem rangeChainFrom_semistable {n : Nat} (P : RankDegProfile n) :
    ∀ (k a : Nat), SemistableSegs P (rangeChainFrom a k) := by
  intro k
  induction k with
  | zero => intro a; trivial
  | succ k ih =>
    intro a
    cases hEq : rangeChainFrom (a + 1) k with
    | nil =>
      have hh := (rangeChainFrom_props k (a + 1)).1
      rw [hEq] at hh; cases hh
    | cons x rest =>
      have hh := (rangeChainFrom_props k (a + 1)).1
      rw [hEq] at hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      simp only [rangeChainFrom, hEq]
      refine ⟨fun y h1 h2 => by exfalso; omega, ?_⟩
      simpa [hEq] using ih (a + 1)

theorem rangeChainFrom_slopes_dec {n : Nat} (P : RankDegProfile n) :
    ∀ (k a : Nat),
      (∀ i, a ≤ i → i + 2 ≤ a + k → slopeLt P (i + 1) (i + 2) i (i + 1)) →
      StrictSlopesDec P (rangeChainFrom a k) := by
  intro k
  induction k with
  | zero => intro a _; trivial
  | succ k ih =>
    intro a hdec
    cases k with
    | zero => trivial
    | succ k' =>
      have hsub := ih (a + 1) (fun i hi1 hi2 => hdec i (by omega) (by omega))
      cases k' with
      | zero =>
        simp only [rangeChainFrom]
        exact ⟨hdec a (Nat.le_refl a) (by omega), trivial⟩
      | succ k'' =>
        simp only [rangeChainFrom] at hsub ⊢
        exact ⟨hdec a (Nat.le_refl a) (by omega), hsub⟩

/--
**Strictly Concave Submodular Marginal Chain Theorem:**
If a finite rank-degree profile `P` on `{0, ..., n}` has strictly decreasing unit slopes
`μ(i+1, i+2) < μ(i, i+1)` for all `i + 2 ≤ n` (as arises from strictly diminishing
submodular marginal gains), then the full chain `[0, 1, ..., n]` IS the unique
Harder-Narasimhan filtration of `P` (`hnFiltration P = rangeChainFrom 0 n`).
-/
theorem strictly_concave_full_chain_is_unique_hn {n : Nat} (P : RankDegProfile n)
    (hDec : ∀ i, i + 2 ≤ n → slopeLt P (i + 1) (i + 2) i (i + 1)) :
    IsHNFiltration P (rangeChainFrom 0 n) ∧ hnFiltration P = rangeChainFrom 0 n := by
  obtain ⟨h1, h2, h3, h4⟩ := rangeChainFrom_props n 0
  have h0n : 0 + n = n := Nat.zero_add n
  rw [h0n] at h2 h4
  have hHN : IsHNFiltration P (rangeChainFrom 0 n) :=
    ⟨h1, h2, h3, h4,
     rangeChainFrom_slopes_dec P n 0 (fun i _ hi2 => hDec i (by omega)),
     rangeChainFrom_semistable P n 0⟩
  exact ⟨hHN, (hn_exists_unique P).2 (rangeChainFrom 0 n) hHN |>.symm⟩

-- ============================================================
-- Integer Polymatroids, Conditional Mutual Information and the
-- Polymatroid Fibring Identity
-- ============================================================

/-- Subsets of the ground set `Fin m`, encoded as Boolean masks. -/
abbrev SetMask (m : Nat) := Fin m → Bool

namespace SetMask

/-- The empty subset. -/
def empty {m : Nat} : SetMask m := fun _ => false

/-- Union of two subsets. -/
def union {m : Nat} (A B : SetMask m) : SetMask m := fun i => A i || B i

/-- Intersection of two subsets. -/
def inter {m : Nat} (A B : SetMask m) : SetMask m := fun i => A i && B i

/-- Subset inclusion. -/
def Subset {m : Nat} (A B : SetMask m) : Prop := ∀ i, A i = true → B i = true

theorem subset_union_left {m : Nat} (A B : SetMask m) : Subset A (union A B) := by
  intro i h
  simp [union, h]

theorem subset_union_right {m : Nat} (A B : SetMask m) : Subset B (union A B) := by
  intro i h
  simp [union, h]

end SetMask

open SetMask in
/--
An integer-valued polymatroid on the ground set `Fin m`: normalized (`rank ∅ = 0`),
monotone, and submodular in the sense of `IsSubmodular`. The derived information
quantities (Ruzsa distances, which are half-integers) are evaluated exactly in `RatQ.Q`
through the ordered additive embedding `RatQ.ofInt`.
-/
structure RatPolymatroid (m : Nat) where
  rank : SetMask m → Int
  rank_empty : rank SetMask.empty = 0
  rank_mono : ∀ A B : SetMask m, Subset A B → rank A ≤ rank B
  rank_submod : IsSubmodular rank

namespace RatPolymatroid

open SetMask

/-- Submodularity restated with `union` / `inter`. -/
theorem rank_submod_union {m : Nat} (P : RatPolymatroid m) (A B : SetMask m) :
    P.rank (union A B) + P.rank (inter A B) ≤ P.rank A + P.rank B :=
  P.rank_submod A B

/-- Conditional mutual information `I_h(A : B | C) = h(A ∪ C) + h(B ∪ C) - h(A ∪ B ∪ C) - h(C)`. -/
def condMutualInfo {m : Nat} (P : RatPolymatroid m) (A B C : SetMask m) : Int :=
  P.rank (union A C) + P.rank (union B C) - P.rank (union (union A B) C) - P.rank C

/-- **Shannon-type inequality:** conditional mutual information of a polymatroid is nonnegative.
The proof applies `IsSubmodular` to `A ∪ C` and `B ∪ C` and monotonicity to `C ⊆ (A ∪ C) ∩ (B ∪ C)`. -/
theorem condMutualInfo_nonneg {m : Nat} (P : RatPolymatroid m) (A B C : SetMask m) :
    0 ≤ P.condMutualInfo A B C := by
  have hs := P.rank_submod_union (union A C) (union B C)
  have hU : union (union A C) (union B C) = union (union A B) C := by
    funext i
    simp only [union]
    cases A i <;> cases B i <;> cases C i <;> rfl
  rw [hU] at hs
  have hm := P.rank_mono C (inter (union A C) (union B C)) (by
    intro i hi
    simp [inter, union, hi])
  unfold condMutualInfo
  omega

/-- **Determinacy absorption:** if `C` is determined by `B` (`h(B ∪ C) = h(B)`), then `C` is
also determined by `A ∪ B`. Uses submodularity and monotonicity. -/
theorem rank_absorb {m : Nat} (P : RatPolymatroid m) (A B C : SetMask m)
    (hBC : P.rank (union B C) = P.rank B) :
    P.rank (union (union A B) C) = P.rank (union A B) := by
  have hs := P.rank_submod_union (union A B) (union B C)
  have hU : union (union A B) (union B C) = union (union A B) C := by
    funext i
    simp only [union]
    cases A i <;> cases B i <;> cases C i <;> rfl
  rw [hU] at hs
  have hm1 := P.rank_mono B (inter (union A B) (union B C)) (by
    intro i hi
    simp [inter, union, hi])
  have hm2 := P.rank_mono (union A B) (union (union A B) C) (subset_union_left _ _)
  omega

/-- The rational number `1/2`. -/
def half : RatQ.Q := RatQ.mk 1 2 (by decide)

theorem half_add_half : half + half = 1 := by decide

theorem ofInt_eq_half_mul_two (z : Int) : RatQ.ofInt z = half * RatQ.ofInt (2 * z) := by
  have h2 : 2 * z = z + z := by omega
  rw [h2, RatQ.ofInt_add, RatQ.left_distrib, ← RatQ.right_distrib, half_add_half, RatQ.one_mul]

theorem half_lin (a b c : Int) :
    RatQ.ofInt a - half * (RatQ.ofInt b + RatQ.ofInt c) = half * RatQ.ofInt (2 * a - b - c) := by
  have e : 2 * a - b - c = 2 * a + -(b + c) := by omega
  rw [RatQ.sub_eq_add_neg, e, RatQ.ofInt_add, RatQ.ofInt_neg, RatQ.ofInt_add,
    RatQ.left_distrib half (RatQ.ofInt (2 * a)), ← ofInt_eq_half_mul_two, RatQ.mul_neg]

/--
Polymatroid Ruzsa distance of `X` and `Y` realised by a difference variable `Z`:
`d_h(X, Y; Z) = h(Z) - ½ (h(X) + h(Y))`.
For the entropy `h = H` of independent group-valued `X, Y` and `Z = X - Y` this is the
entropic Ruzsa distance `d[X; Y]`.
-/
def ruzsaDist {m : Nat} (P : RatPolymatroid m) (X Y Z : SetMask m) : RatQ.Q :=
  RatQ.ofInt (P.rank Z) - half * (RatQ.ofInt (P.rank X) + RatQ.ofInt (P.rank Y))

/-- Joint-union form `h(X ∪ Y) - ½ (h(X) + h(Y))`, the special case `Z = X ∪ Y`. -/
def jointRuzsaDist {m : Nat} (P : RatPolymatroid m) (X Y : SetMask m) : RatQ.Q :=
  P.ruzsaDist X Y (union X Y)

/--
Conditional Ruzsa distance `d_h(X | U; Y | V; Z)`:
`(h(Z ∪ U ∪ V) - h(U ∪ V)) - ½ ((h(X ∪ U) - h(U)) + (h(Y ∪ V) - h(V)))`.
-/
def condRuzsaDist {m : Nat} (P : RatPolymatroid m) (X U Y V Z : SetMask m) : RatQ.Q :=
  (RatQ.ofInt (P.rank (union Z (union U V))) - RatQ.ofInt (P.rank (union U V))) -
    half * ((RatQ.ofInt (P.rank (union X U)) - RatQ.ofInt (P.rank U)) +
            (RatQ.ofInt (P.rank (union Y V)) - RatQ.ofInt (P.rank V)))

/--
**Polymatroid Fibring Identity** (polymatroid form of the Gowers–Green–Manners–Tao
fibring identity). Let `U, V, S` be the images of `X, Y, Z` under a fibration, so that
`U` is determined by `X`, `V` by `Y`, `S` by `Z`, and `S` by `(U, V)`. Then
`d_h(X, Y; Z) = d_h(U, V; S) + d_h(X | U; Y | V; Z) + I_h(Z : U ∪ V | S)`.
The defect is the conditional mutual information of the polymatroid, not a free parameter.
-/
theorem polymatroid_fibring_identity {m : Nat} (P : RatPolymatroid m) (X Y Z U V S : SetMask m)
    (hXU : P.rank (union X U) = P.rank X)
    (hYV : P.rank (union Y V) = P.rank Y)
    (hZS : P.rank (union Z S) = P.rank Z)
    (hUVS : P.rank (union (union U V) S) = P.rank (union U V)) :
    P.ruzsaDist X Y Z =
      P.ruzsaDist U V S + P.condRuzsaDist X U Y V Z +
        RatQ.ofInt (P.condMutualInfo Z (union U V) S) := by
  have hAbs := P.rank_absorb Z (union U V) S hUVS
  unfold ruzsaDist condRuzsaDist
  simp only [← RatQ.ofInt_sub]
  rw [half_lin, half_lin, half_lin, ofInt_eq_half_mul_two (P.condMutualInfo Z (union U V) S),
    ← RatQ.left_distrib, ← RatQ.left_distrib, ← RatQ.ofInt_add, ← RatQ.ofInt_add]
  have hInt : 2 * P.rank Z - P.rank X - P.rank Y =
      (2 * P.rank S - P.rank U - P.rank V) +
      (2 * (P.rank (union Z (union U V)) - P.rank (union U V)) -
        (P.rank (union X U) - P.rank U) - (P.rank (union Y V) - P.rank V)) +
      2 * P.condMutualInfo Z (union U V) S := by
    unfold condMutualInfo
    omega
  rw [hInt]

/--
**Polymatroid Fibring Drop:** under the fibring hypotheses,
`d_h(U, V; S) + d_h(X | U; Y | V; Z) ≤ d_h(X, Y; Z)`.
The inequality is exactly `condMutualInfo_nonneg`, i.e. submodularity of `h`.
-/
theorem polymatroid_fibring_drop_le {m : Nat} (P : RatPolymatroid m) (X Y Z U V S : SetMask m)
    (hXU : P.rank (union X U) = P.rank X)
    (hYV : P.rank (union Y V) = P.rank Y)
    (hZS : P.rank (union Z S) = P.rank Z)
    (hUVS : P.rank (union (union U V) S) = P.rank (union U V)) :
    P.ruzsaDist U V S + P.condRuzsaDist X U Y V Z ≤ P.ruzsaDist X Y Z := by
  rw [P.polymatroid_fibring_identity X Y Z U V S hXU hYV hZS hUVS]
  exact RatQ.le_add_of_nonneg_right (RatQ.ofInt_le (P.condMutualInfo_nonneg _ _ _))

/--
**Joint-union special case:** with `Z = X ∪ Y` and `S = U ∪ V`, only the two determinacy
hypotheses `h(X ∪ U) = h(X)` and `h(Y ∪ V) = h(Y)` are needed, and the fibring defect vanishes:
`h(X ∪ Y) - ½(h X + h Y) = [h(U ∪ V) - ½(h U + h V)] + d_h(X | U; Y | V; X ∪ Y)`.
-/
theorem joint_fibring_identity {m : Nat} (P : RatPolymatroid m) (X Y U V : SetMask m)
    (hXU : P.rank (union X U) = P.rank X)
    (hYV : P.rank (union Y V) = P.rank Y) :
    P.jointRuzsaDist X Y = P.jointRuzsaDist U V + P.condRuzsaDist X U Y V (union X Y) := by
  have a := P.rank_absorb Y X U hXU
  have b := P.rank_absorb (union X U) Y V hYV
  have e1 : union (union X Y) (union U V) = union (union (union X U) Y) V := by
    funext i
    simp only [union]
    cases X i <;> cases Y i <;> cases U i <;> cases V i <;> rfl
  have e2 : union (union X U) Y = union (union Y X) U := by
    funext i
    simp only [union]
    cases X i <;> cases Y i <;> cases U i <;> rfl
  have e3 : union Y X = union X Y := by
    funext i
    simp only [union]
    cases X i <;> cases Y i <;> rfl
  have hZS : P.rank (union (union X Y) (union U V)) = P.rank (union X Y) := by
    rw [e1, b, e2, a, e3]
  have eUU : union (union U V) (union U V) = union U V := by
    funext i
    simp only [union]
    cases U i <;> cases V i <;> rfl
  have hUVS : P.rank (union (union U V) (union U V)) = P.rank (union U V) := by rw [eUU]
  have hId := P.polymatroid_fibring_identity X Y (union X Y) U V (union U V) hXU hYV hZS hUVS
  have eA : union (union (union X Y) (union U V)) (union U V) = union (union X Y) (union U V) := by
    funext i
    simp only [union]
    cases X i <;> cases Y i <;> cases U i <;> cases V i <;> rfl
  have hI : P.condMutualInfo (union X Y) (union U V) (union U V) = 0 := by
    unfold condMutualInfo
    rw [eA, eUU]
    omega
  rw [hI] at hId
  unfold jointRuzsaDist
  rw [hId]
  exact RatQ.add_zero _

end RatPolymatroid

-- ============================================================
-- Coverage Polymatroids (General Submodularity Proof)
-- ============================================================

/-- Boolean disjunction over `Fin n`. -/
def finAny : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => f 0 || finAny (fun i => f i.succ)

/-- Indicator of a Boolean as an integer. -/
def b2i : Bool → Int
  | true => 1
  | false => 0

/-- Number of `true` values of a Boolean function on `Fin n`. -/
def finCount : {n : Nat} → (Fin n → Bool) → Int
  | 0, _ => 0
  | _ + 1, f => b2i (f 0) + finCount (fun i => f i.succ)

theorem finAny_or : ∀ {n : Nat} (f g : Fin n → Bool),
    finAny (fun i => f i || g i) = (finAny f || finAny g) := by
  intro n
  induction n with
  | zero => intro f g; rfl
  | succ n ih =>
    intro f g
    simp only [finAny]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    cases f 0 <;> cases g 0 <;> simp

theorem finAny_mono : ∀ {n : Nat} {f g : Fin n → Bool},
    (∀ i, f i = true → g i = true) → finAny f = true → finAny g = true := by
  intro n
  induction n with
  | zero => intro f g _ hf; exact hf
  | succ n ih =>
    intro f g h hf
    simp only [finAny, Bool.or_eq_true] at hf ⊢
    rcases hf with h0 | hr
    · exact Or.inl (h 0 h0)
    · exact Or.inr (ih (fun i hi => h i.succ hi) hr)

theorem finAny_false : ∀ (n : Nat), finAny (fun _ : Fin n => false) = false := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [finAny, ih, Bool.or_self]

theorem finCount_false : ∀ (n : Nat), finCount (fun _ : Fin n => false) = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finCount, ih]
    rfl

theorem finCount_le_add : ∀ {n : Nat} {f g p q : Fin n → Bool},
    (∀ i, b2i (f i) + b2i (g i) ≤ b2i (p i) + b2i (q i)) →
    finCount f + finCount g ≤ finCount p + finCount q := by
  intro n
  induction n with
  | zero => intro f g p q _; show (0 : Int) + 0 ≤ 0 + 0; decide
  | succ n ih =>
    intro f g p q h
    simp only [finCount]
    have h0 := h 0
    have hr := ih (f := fun i => f i.succ) (g := fun i => g i.succ)
      (p := fun i => p i.succ) (q := fun i => q i.succ) (fun i => h i.succ)
    omega

theorem finCount_mono : ∀ {n : Nat} {f g : Fin n → Bool},
    (∀ i, f i = true → g i = true) → finCount f ≤ finCount g := by
  intro n
  induction n with
  | zero => intro f g _; show (0 : Int) ≤ 0; decide
  | succ n ih =>
    intro f g h
    simp only [finCount]
    have h0 : b2i (f 0) ≤ b2i (g 0) := by
      cases hf : f 0
      · cases g 0 <;> decide
      · rw [h 0 hf]; decide
    have hr := ih (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i hi => h i.succ hi)
    omega

/-- Coverage rank `h_T(A) = |⋃_{i ∈ A} T_i|` for a cover table `T : Fin m → Fin k → Bool`. -/
def coverRank {m k : Nat} (T : Fin m → Fin k → Bool) (A : SetMask m) : Int :=
  finCount (fun e : Fin k => finAny (fun i : Fin m => A i && T i e))

/-- Every coverage function is submodular. -/
theorem coverRank_submod {m k : Nat} (T : Fin m → Fin k → Bool) : IsSubmodular (coverRank T) := by
  intro A B
  show finCount (fun e => finAny (fun i => (A i || B i) && T i e)) +
       finCount (fun e => finAny (fun i => (A i && B i) && T i e)) ≤
       finCount (fun e => finAny (fun i => A i && T i e)) +
       finCount (fun e => finAny (fun i => B i && T i e))
  apply finCount_le_add
  intro e
  have hU : finAny (fun i => (A i || B i) && T i e) =
      (finAny (fun i => A i && T i e) || finAny (fun i => B i && T i e)) := by
    rw [← finAny_or]
    have hfun : (fun i => (A i || B i) && T i e) = (fun i => A i && T i e || B i && T i e) := by
      funext i
      cases A i <;> cases B i <;> cases T i e <;> rfl
    rw [hfun]
  have hIA : finAny (fun i => (A i && B i) && T i e) = true → finAny (fun i => A i && T i e) = true :=
    finAny_mono (fun i hi => by
      simp only [Bool.and_eq_true] at hi ⊢
      exact ⟨hi.1.1, hi.2⟩)
  have hIB : finAny (fun i => (A i && B i) && T i e) = true → finAny (fun i => B i && T i e) = true :=
    finAny_mono (fun i hi => by
      simp only [Bool.and_eq_true] at hi ⊢
      exact ⟨hi.1.2, hi.2⟩)
  rw [hU]
  revert hIA hIB
  cases finAny (fun i => A i && T i e) <;> cases finAny (fun i => B i && T i e) <;>
    cases finAny (fun i => (A i && B i) && T i e) <;> decide

/-- Every coverage function is monotone. -/
theorem coverRank_mono {m k : Nat} (T : Fin m → Fin k → Bool) {A B : SetMask m}
    (hAB : SetMask.Subset A B) : coverRank T A ≤ coverRank T B :=
  finCount_mono (fun _ he => finAny_mono (fun i hi => by
    simp only [Bool.and_eq_true] at hi ⊢
    exact ⟨hAB i hi.1, hi.2⟩) he)

/-- Every coverage function is normalized. -/
theorem coverRank_empty {m k : Nat} (T : Fin m → Fin k → Bool) :
    coverRank T SetMask.empty = 0 := by
  unfold coverRank
  have h : (fun e : Fin k => finAny (fun i : Fin m => SetMask.empty i && T i e)) =
      (fun _ => false) := funext (fun _ => finAny_false m)
  rw [h]
  exact finCount_false k

/-- The coverage polymatroid of a cover table. -/
def coveragePolymatroid {m k : Nat} (T : Fin m → Fin k → Bool) : RatPolymatroid m where
  rank := coverRank T
  rank_empty := coverRank_empty T
  rank_mono := fun _ _ h => coverRank_mono T h
  rank_submod := coverRank_submod T

-- ============================================================
-- Concrete Non-Vacuous Fibring Witness on `Fin 6`
-- ============================================================

/-- Structural Boolean membership of a natural number in a list. -/
def natListHas : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, n => Nat.beq x n || natListHas xs n

/-- Ground-set mask of a list of indices. -/
def maskOf (m : Nat) (l : List Nat) : SetMask m := fun i => natListHas l i.val

/-- Cover rows on the 9-point universe for the ground elements
`X = 0, Y = 1, Z = 2, U = 3, V = 4, S = 5`. -/
def fibCoverRow : Nat → List Nat
  | 0 => [0, 2, 3, 8]
  | 1 => [1, 4]
  | 2 => [0, 1, 5, 6, 7, 8]
  | 3 => [0, 8]
  | 4 => [1]
  | _ => [0, 8]

/-- Cover table of the fibring witness. -/
def fibCoverTable : Fin 6 → Fin 9 → Bool := fun i e => natListHas (fibCoverRow i.val) e.val

/-- The concrete coverage polymatroid used as the fibring witness. -/
def fibWitness : RatPolymatroid 6 := coveragePolymatroid fibCoverTable

/-- Singleton ground elements of the witness. -/
def wX : SetMask 6 := maskOf 6 [0]
def wY : SetMask 6 := maskOf 6 [1]
def wZ : SetMask 6 := maskOf 6 [2]
def wU : SetMask 6 := maskOf 6 [3]
def wV : SetMask 6 := maskOf 6 [4]
def wS : SetMask 6 := maskOf 6 [5]

/-- The witness satisfies all four fibring determinacy hypotheses. -/
theorem fibWitness_hypotheses :
    fibWitness.rank (SetMask.union wX wU) = fibWitness.rank wX ∧
    fibWitness.rank (SetMask.union wY wV) = fibWitness.rank wY ∧
    fibWitness.rank (SetMask.union wZ wS) = fibWitness.rank wZ ∧
    fibWitness.rank (SetMask.union (SetMask.union wU wV) wS) =
      fibWitness.rank (SetMask.union wU wV) := by
  decide

/-- The fibring defect of the witness is exactly `I_h(Z : U ∪ V | S) = 1 > 0`. -/
theorem fibWitness_defect_one :
    fibWitness.condMutualInfo wZ (SetMask.union wU wV) wS = 1 := by
  decide

/-- Exact values: `d_h(X, Y; Z) = 3`, `d_h(U, V; S) = 1/2`, `d_h(X | U; Y | V; Z) = 3/2`. -/
theorem fibWitness_values :
    fibWitness.ruzsaDist wX wY wZ = 3 ∧
    fibWitness.ruzsaDist wU wV wS = RatPolymatroid.half ∧
    fibWitness.condRuzsaDist wX wU wY wV wZ = RatQ.mk 3 2 (by decide) := by
  decide

/-- **Non-vacuity of the fibring drop:** on the witness the drop is strict. -/
theorem fibWitness_strict_drop :
    fibWitness.ruzsaDist wU wV wS + fibWitness.condRuzsaDist wX wU wY wV wZ <
      fibWitness.ruzsaDist wX wY wZ := by
  decide

/-- The general fibring identity, instantiated on the witness. -/
theorem fibWitness_identity :
    fibWitness.ruzsaDist wX wY wZ =
      fibWitness.ruzsaDist wU wV wS + fibWitness.condRuzsaDist wX wU wY wV wZ +
        RatQ.ofInt (fibWitness.condMutualInfo wZ (SetMask.union wU wV) wS) :=
  fibWitness.polymatroid_fibring_identity wX wY wZ wU wV wS
    fibWitness_hypotheses.1 fibWitness_hypotheses.2.1
    fibWitness_hypotheses.2.2.1 fibWitness_hypotheses.2.2.2

end HarderNarasimhanPolygon
