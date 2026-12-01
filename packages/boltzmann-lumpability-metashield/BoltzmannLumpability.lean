-- SPDX-License-Identifier: MIT
/-
Exact Kemeny-Snell Markov lumpability, semigroup memorylessness,
detailed-balance / Boltzmann equilibrium preservation, all-β `Q[q]` Boltzmann
lumpability rigidity, and a sharp 3-state non-lumpable obstruction witness.

Pure `Init` Lean 4.36.0: axioms `[propext, Quot.sound]` only, no Mathlib, no
`Classical.choice`, no `sorry`, no `native_decide`.
-/
import RatQ

namespace BoltzmannLumpability

open RatQ

/-- Rational `m × n` matrix over `RatQ.Q`. -/
abbrev Mat (m n : Nat) : Type := Fin m → Fin n → Q

/-- Rational row vector of length `n` over `RatQ.Q`. -/
abbrev Vec (n : Nat) : Type := Fin n → Q

/-- Matrix multiplication `(A * B)_{i,j} = ∑_k A_{i,k} B_{k,j}`. -/
def matMul {m k n : Nat} (A : Mat m k) (B : Mat k n) : Mat m n :=
  fun i j => finSum (fun r => A i r * B r j)

/-- `n × n` identity matrix. -/
def matId (n : Nat) : Mat n n :=
  fun i j => if i = j then 1 else 0

/-- Matrix natural-number power `P^k`. -/
def matPow {n : Nat} (P : Mat n n) : Nat → Mat n n
  | 0 => matId n
  | k + 1 => matMul P (matPow P k)

/-- Row-vector times matrix `(μ^T A)_j = ∑_i μ_i A_{i,j}`. -/
def vecMatMul {m n : Nat} (μ : Vec m) (A : Mat m n) : Vec n :=
  fun j => finSum (fun i => μ i * A i j)

-- ============================================================
-- Matrix Algebra Laws over `RatQ.Q`
-- ============================================================

theorem matMul_assoc {m k r n : Nat} (A : Mat m k) (B : Mat k r) (C : Mat r n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc finSum (fun s => finSum (fun t => A i t * B t s) * C s j)
      = finSum (fun s => finSum (fun t => (A i t * B t s) * C s j)) := by
          apply finSum_congr; intro s; exact finSum_mul_right _ _
    _ = finSum (fun t => finSum (fun s => (A i t * B t s) * C s j)) := finSum_comm _
    _ = finSum (fun t => finSum (fun s => A i t * (B t s * C s j))) := by
          apply finSum_congr; intro t; apply finSum_congr; intro s; exact mul_assoc _ _ _
    _ = finSum (fun t => A i t * finSum (fun s => B t s * C s j)) := by
          apply finSum_congr; intro t; exact (finSum_mul_left _ _).symm

theorem matMul_id_left {m n : Nat} (A : Mat m n) : matMul (matId m) A = A := by
  funext i j
  simp only [matMul, matId]
  have h : finSum (fun r : Fin m => (if i = r then (1 : Q) else 0) * A r j) =
           finSum (fun r : Fin m => if i = r then A r j else 0) := by
    apply finSum_congr; intro r
    split
    · exact one_mul _
    · exact zero_mul _
  rw [h, finSum_ite_eq']

theorem matMul_id_right {m n : Nat} (A : Mat m n) : matMul A (matId n) = A := by
  funext i j
  simp only [matMul, matId]
  have h : finSum (fun r : Fin n => A i r * (if r = j then (1 : Q) else 0)) =
           finSum (fun r : Fin n => if j = r then A i r else 0) := by
    apply finSum_congr; intro r
    by_cases hrj : j = r
    · subst hrj; simp [mul_one]
    · have hrj' : r ≠ j := fun h => hrj h.symm
      simp [hrj, hrj', mul_zero]
  rw [h, finSum_ite_eq']

theorem vecMatMul_assoc {m k n : Nat} (μ : Vec m) (A : Mat m k) (B : Mat k n) :
    vecMatMul (vecMatMul μ A) B = vecMatMul μ (matMul A B) := by
  funext j
  simp only [vecMatMul, matMul]
  calc finSum (fun r => finSum (fun i => μ i * A i r) * B r j)
      = finSum (fun r => finSum (fun i => (μ i * A i r) * B r j)) := by
          apply finSum_congr; intro r; exact finSum_mul_right _ _
    _ = finSum (fun i => finSum (fun r => (μ i * A i r) * B r j)) := finSum_comm _
    _ = finSum (fun i => finSum (fun r => μ i * (A i r * B r j))) := by
          apply finSum_congr; intro i; apply finSum_congr; intro r; exact mul_assoc _ _ _
    _ = finSum (fun i => μ i * finSum (fun r => A i r * B r j)) := by
          apply finSum_congr; intro i; exact (finSum_mul_left _ _).symm

-- ============================================================
-- Markov Kernels, Partitions, and Kemeny-Snell Intertwiners
-- ============================================================

/-- Finite-state exact rational Markov transition kernel. -/
def IsMarkovKernel {n : Nat} (P : Mat n n) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, finSum (fun j => P i j) = 1)

/-- Finite-state exact rational probability distribution. -/
def IsProbDist {n : Nat} (μ : Vec n) : Prop :=
  (∀ i, 0 ≤ μ i) ∧ finSum μ = 1

/-- Partition indicator matrix `V_{i, a} = 1` iff `φ i = a`. -/
def partMat {n m : Nat} (φ : Fin n → Fin m) : Mat n m :=
  fun i a => if φ i = a then 1 else 0

/-- Coarse-grained (lumped) macro-distribution `π̄_a = ∑_{i : φ i = a} π_i = (π^T V)_a`. -/
def lumpDist {n m : Nat} (φ : Fin n → Fin m) (μ : Vec n) : Vec m :=
  vecMatMul μ (partMat φ)

/-- Stationary distribution condition `π^T P = π`. -/
def IsStationary {n : Nat} (P : Mat n n) (π : Vec n) : Prop :=
  vecMatMul π P = π

/-- Detailed balance (reversibility / Boltzmann equilibrium) `π_i P_{i,j} = π_j P_{j,i}`. -/
def IsDetailedBalance {n : Nat} (P : Mat n n) (π : Vec n) : Prop :=
  ∀ i j, π i * P i j = π j * P j i

/-- Entrywise formula for `lumpDist`: sum over the fiber `φ⁻¹(a)`. -/
theorem lumpDist_eq_fiber_sum {n m : Nat} (φ : Fin n → Fin m) (μ : Vec n) (a : Fin m) :
    lumpDist φ μ a = finSum (fun i => if φ i = a then μ i else 0) := by
  simp only [lumpDist, vecMatMul, partMat]
  apply finSum_congr
  intro i
  split
  · exact mul_one _
  · exact mul_zero _

/-- Lumping preserves probability distributions. -/
theorem lumpDist_isProbDist {n m : Nat} (φ : Fin n → Fin m) {μ : Vec n}
    (hμ : IsProbDist μ) : IsProbDist (lumpDist φ μ) := by
  constructor
  · intro a
    rw [lumpDist_eq_fiber_sum]
    apply finSum_nonneg
    intro i
    split
    · exact hμ.1 i
    · exact le_refl 0
  · have hsum : finSum (lumpDist φ μ) =
                finSum (fun a => finSum (fun i => if φ i = a then μ i else 0)) := by
      apply finSum_congr; intro a; exact lumpDist_eq_fiber_sum φ μ a
    rw [hsum, finSum_fiber φ μ, hμ.2]

theorem matMul_partMat {n m : Nat} (P : Mat n n) (φ : Fin n → Fin m) (i : Fin n) (b : Fin m) :
    matMul P (partMat φ) i b = finSum (fun j => if φ j = b then P i j else 0) := by
  simp only [matMul, partMat]
  apply finSum_congr; intro j
  split
  · exact mul_one _
  · exact mul_zero _

theorem partMat_matMul {n m : Nat} (φ : Fin n → Fin m) (Pbar : Mat m m) (i : Fin n) (b : Fin m) :
    matMul (partMat φ) Pbar i b = Pbar (φ i) b := by
  simp only [matMul, partMat]
  have h : finSum (fun a : Fin m => (if φ i = a then (1 : Q) else 0) * Pbar a b) =
           finSum (fun a : Fin m => if φ i = a then Pbar a b else 0) := by
    apply finSum_congr; intro a
    split
    · exact one_mul _
    · exact zero_mul _
  rw [h, finSum_ite_eq']

/--
**Kemeny-Snell Intertwining Equivalence:**
`P V = V P̄` holds if and only if for every micro-state `i` and macro-block `b`,
the block transition sum `∑_{j ∈ b} P_{i,j}` equals `P̄_{φ(i), b}`.
-/
theorem intertwiner_iff_kemeny_snell {n m : Nat} (P : Mat n n) (φ : Fin n → Fin m) (Pbar : Mat m m) :
    matMul P (partMat φ) = matMul (partMat φ) Pbar ↔
    ∀ i b, finSum (fun j => if φ j = b then P i j else 0) = Pbar (φ i) b := by
  constructor
  · intro h i b
    have hij := congrArg (fun M => M i b) h
    rwa [matMul_partMat, partMat_matMul] at hij
  · intro h
    funext i b
    rw [matMul_partMat, partMat_matMul]
    exact h i b

/-- Markov kernels are closed under matrix multiplication. -/
theorem markovKernel_mul {n : Nat} {P R : Mat n n}
    (hP : IsMarkovKernel P) (hR : IsMarkovKernel R) : IsMarkovKernel (matMul P R) := by
  constructor
  · intro i j
    apply finSum_nonneg
    intro k
    exact mul_nonneg (hP.1 i k) (hR.1 k j)
  · intro i
    simp only [matMul]
    rw [finSum_comm]
    calc finSum (fun k => finSum (fun j => P i k * R k j))
        = finSum (fun k => P i k * finSum (fun j => R k j)) := by
            apply finSum_congr; intro k; exact (finSum_mul_left _ _).symm
      _ = finSum (fun k => P i k * 1) := by
            apply finSum_congr; intro k; rw [hR.2 k]
      _ = finSum (fun k => P i k) := by
            apply finSum_congr; intro k; exact mul_one _
      _ = 1 := hP.2 i

/-- Markov kernels are closed under natural-number powers. -/
theorem markovKernel_pow {n : Nat} {P : Mat n n} (hP : IsMarkovKernel P) :
    ∀ k : Nat, IsMarkovKernel (matPow P k)
  | 0 => by
    constructor
    · intro i j
      simp only [matPow, matId]
      split
      · exact zero_le_one
      · exact le_refl 0
    · intro i
      simp only [matPow, matId]
      exact finSum_ite_eq i 1
  | k + 1 => markovKernel_mul hP (markovKernel_pow hP k)

/-- If `P` is Markov, `φ` is surjective, and `P V = V P̄`, then `P̄` is a Markov kernel. -/
theorem lumped_isMarkovKernel {n m : Nat} {P : Mat n n} {φ : Fin n → Fin m} {Pbar : Mat m m}
    (hP : IsMarkovKernel P) (hSurj : ∀ a : Fin m, ∃ i : Fin n, φ i = a)
    (hInter : matMul P (partMat φ) = matMul (partMat φ) Pbar) :
    IsMarkovKernel Pbar := by
  have hKS := (intertwiner_iff_kemeny_snell P φ Pbar).mp hInter
  constructor
  · intro a b
    obtain ⟨i, hi⟩ := hSurj a
    rw [← hi, ← hKS i b]
    apply finSum_nonneg; intro j
    split
    · exact hP.1 i j
    · exact le_refl 0
  · intro a
    obtain ⟨i, hi⟩ := hSurj a
    have hrow : finSum (fun b => Pbar a b) =
                finSum (fun b => finSum (fun j => if φ j = b then P i j else 0)) := by
      apply finSum_congr; intro b
      rw [← hi, hKS i b]
    rw [hrow, finSum_fiber φ (fun j => P i j), hP.2 i]

-- ============================================================
-- Theorem A1: Exact Lumpability Semigroup & Shadow Evolution
-- ============================================================

/--
**Exact Lumpability Semigroup Theorem:**
If `P V = V P̄`, then for ALL steps `k : Nat`, `P^k V = V P̄^k`.
-/
theorem lumpability_semigroup {n m : Nat} (P : Mat n n) (Pbar : Mat m m) (V : Mat n m)
    (hInter : matMul P V = matMul V Pbar) :
    ∀ k : Nat, matMul (matPow P k) V = matMul V (matPow Pbar k)
  | 0 => by
    simp only [matPow, matMul_id_left, matMul_id_right]
  | k + 1 => by
    simp only [matPow]
    calc matMul (matMul P (matPow P k)) V
        = matMul P (matMul (matPow P k) V) := matMul_assoc P (matPow P k) V
      _ = matMul P (matMul V (matPow Pbar k)) := by rw [lumpability_semigroup P Pbar V hInter k]
      _ = matMul (matMul P V) (matPow Pbar k) := (matMul_assoc P V (matPow Pbar k)).symm
      _ = matMul (matMul V Pbar) (matPow Pbar k) := by rw [hInter]
      _ = matMul V (matMul Pbar (matPow Pbar k)) := matMul_assoc V Pbar (matPow Pbar k)

/--
**Exact Coarse-Grained Shadow Memorylessness:**
For any initial micro-distribution `μ` and any horizon `k : Nat`, coarse-graining
after `k` micro-steps equals running the lumped kernel `P̄` for `k` macro-steps.
-/
theorem lumpability_shadow_evolution {n m : Nat} (P : Mat n n) (φ : Fin n → Fin m) (Pbar : Mat m m)
    (hInter : matMul P (partMat φ) = matMul (partMat φ) Pbar)
    (μ : Vec n) (k : Nat) :
    lumpDist φ (vecMatMul μ (matPow P k)) = vecMatMul (lumpDist φ μ) (matPow Pbar k) := by
  simp only [lumpDist]
  rw [vecMatMul_assoc, lumpability_semigroup P Pbar (partMat φ) hInter k, ← vecMatMul_assoc]

-- ============================================================
-- Theorem A2: Stationary & Detailed-Balance (Boltzmann) Preservation
-- ============================================================

/-- Any detailed-balance distribution of a Markov kernel is stationary. -/
theorem stationary_of_detailed_balance {n : Nat} {P : Mat n n} {π : Vec n}
    (hP : IsMarkovKernel P) (hDB : IsDetailedBalance P π) :
    IsStationary P π := by
  funext j
  simp only [vecMatMul]
  calc finSum (fun i => π i * P i j)
      = finSum (fun i => π j * P j i) := by apply finSum_congr; intro i; exact hDB i j
    _ = π j * finSum (fun i => P j i) := (finSum_mul_left _ _).symm
    _ = π j * 1 := by rw [hP.2 j]
    _ = π j := mul_one _

/-- If `P V = V P̄` and `π` is stationary for `P`, then `π̄ = π^T V` is stationary for `P̄`. -/
theorem lumped_stationary {n m : Nat} {P : Mat n n} {φ : Fin n → Fin m} {Pbar : Mat m m}
    {π : Vec n} (hInter : matMul P (partMat φ) = matMul (partMat φ) Pbar)
    (hStat : IsStationary P π) :
    IsStationary Pbar (lumpDist φ π) := by
  simp only [IsStationary, lumpDist] at hStat ⊢
  rw [vecMatMul_assoc, ← hInter, ← vecMatMul_assoc, hStat]

/--
**Exact Coarse-Grained Detailed-Balance (Boltzmann Equilibrium) Theorem:**
If `P V = V P̄` and `π` satisfies detailed balance for `P` (`π_i P_{i,j} = π_j P_{j,i}`),
then the lumped distribution `π̄_a = ∑_{i ∈ a} π_i` satisfies exact detailed balance
for `P̄` (`π̄_a P̄_{a,b} = π̄_b P̄_{b,a}`).
-/
theorem lumped_detailed_balance {n m : Nat} {P : Mat n n} {φ : Fin n → Fin m} {Pbar : Mat m m}
    {π : Vec n} (hInter : matMul P (partMat φ) = matMul (partMat φ) Pbar)
    (hDB : IsDetailedBalance P π) :
    IsDetailedBalance Pbar (lumpDist φ π) := by
  have hKS := (intertwiner_iff_kemeny_snell P φ Pbar).mp hInter
  intro a b
  have hL : lumpDist φ π a * Pbar a b =
            finSum (fun i => finSum (fun j => if φ i = a then (if φ j = b then π i * P i j else 0) else 0)) := by
    rw [lumpDist_eq_fiber_sum, finSum_mul_right]
    apply finSum_congr; intro i
    by_cases hia : φ i = a
    · simp only [hia, ↓reduceIte]
      rw [← hia, ← hKS i b, finSum_mul_left]
      apply finSum_congr; intro j
      split
      · rfl
      · exact mul_zero _
    · simp only [hia, ↓reduceIte, zero_mul]
      exact (finSum_zero n).symm
  have hR : lumpDist φ π b * Pbar b a =
            finSum (fun j => finSum (fun i => if φ j = b then (if φ i = a then π j * P j i else 0) else 0)) := by
    rw [lumpDist_eq_fiber_sum, finSum_mul_right]
    apply finSum_congr; intro j
    by_cases hjb : φ j = b
    · simp only [hjb, ↓reduceIte]
      rw [← hjb, ← hKS j a, finSum_mul_left]
      apply finSum_congr; intro i
      split
      · rfl
      · exact mul_zero _
    · simp only [hjb, ↓reduceIte, zero_mul]
      exact (finSum_zero n).symm
  rw [hL, hR, finSum_comm]
  apply finSum_congr; intro j
  apply finSum_congr; intro i
  by_cases hia : φ i = a <;> by_cases hjb : φ j = b
  · simp only [hia, hjb, ↓reduceIte]
    exact hDB i j
  · simp [hia, hjb]
  · simp [hia, hjb]
  · simp [hia, hjb]

/-- Combined Exact Boltzmann Equilibrium Preservation under Kemeny-Snell Lumpability. -/
theorem lumped_boltzmann_equilibrium {n m : Nat} {P : Mat n n} {φ : Fin n → Fin m} {Pbar : Mat m m}
    {π : Vec n} (hP : IsMarkovKernel P) (hSurj : ∀ a : Fin m, ∃ i : Fin n, φ i = a)
    (hInter : matMul P (partMat φ) = matMul (partMat φ) Pbar)
    (hProb : IsProbDist π) (hDB : IsDetailedBalance P π) :
    IsMarkovKernel Pbar ∧ IsProbDist (lumpDist φ π) ∧
    IsDetailedBalance Pbar (lumpDist φ π) ∧ IsStationary Pbar (lumpDist φ π) := by
  have hPbar := lumped_isMarkovKernel hP hSurj hInter
  have hProbBar := lumpDist_isProbDist φ hProb
  have hDBBar := lumped_detailed_balance hInter hDB
  have hStatBar := stationary_of_detailed_balance hPbar hDBBar
  exact ⟨hPbar, hProbBar, hDBBar, hStatBar⟩

-- ============================================================
-- Theorem A3: All-β Q[q] Boltzmann Lumpability Rigidity
-- ============================================================

/-- Sharp degree bound for polynomial multiplication:
if `p.length ≤ a + 1` and `q.length ≤ b + 1`, then `(polyMul p q).length ≤ a + b + 1`. -/
theorem polyMul_length_sharp : ∀ (a b : Nat) (p q : Poly),
    p.length ≤ a + 1 → q.length ≤ b + 1 → (polyMul p q).length ≤ a + b + 1 := by
  intro a
  induction a with
  | zero =>
    intro b p q hp hq
    cases p with
    | nil => simp [polyMul]
    | cons x rest =>
      cases rest with
      | nil =>
        simp only [polyMul]
        have h1 := polyAdd_length_le (polyScale x q) [0]
        rw [polyScale_length] at h1
        simp only [List.length_cons, List.length_nil] at h1
        omega
      | cons _ _ =>
        simp only [List.length_cons] at hp
        omega
  | succ a' ih =>
    intro b p q hp hq
    cases p with
    | nil => simp [polyMul]
    | cons x rest =>
      simp only [polyMul]
      have hrest : rest.length ≤ a' + 1 := by
        simp only [List.length_cons] at hp; omega
      have hrec := ih b rest q hrest hq
      have h1 := polyAdd_length_le (polyScale x q) (0 :: polyMul rest q)
      rw [polyScale_length, List.length_cons] at h1
      omega

/-- Sum of polynomials over `Fin n`. -/
def finPolySum : {n : Nat} → (Fin n → Poly) → Poly
  | 0, _ => []
  | n + 1, f => polyAdd (finPolySum (fun i : Fin n => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem eval_finPolySum {n : Nat} (f : Fin n → Poly) (x : Q) :
    eval (finPolySum f) x = finSum (fun i => eval (f i) x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finPolySum, eval_add, finSum, ih]

theorem finPolySum_length_le {n : Nat} (bound : Nat) (f : Fin n → Poly)
    (hf : ∀ i, (f i).length ≤ bound) : (finPolySum f).length ≤ bound := by
  induction n with
  | zero => simp [finPolySum]
  | succ k ih =>
    simp only [finPolySum]
    have h1 := polyAdd_length_le (finPolySum (fun i : Fin k => f i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩)
    have h2 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h3 := hf ⟨k, Nat.lt_succ_self k⟩
    omega

/--
A Boltzmann-type transition graph on `Fin n` whose edge weights are rational polynomials
`w_{i,j}(q) = ∑_{c=0}^{maxCost} a_{i,j,c} q^c ∈ Q[q]`, stored as `edgePoly i j` with length
`≤ maxCost + 1`. The physical integer-cost case (`q = e^{-β}`, nonnegative integer
multiplicities `a_{i,j,c}` of edges of cost `c`) is a special case; the structure itself allows
arbitrary rational (including negative) coefficients, and the rigidity theorem
`boltzmann_lumpability_all_beta` holds in that generality. The normalized kernel
`boltzmannKernel G q` is a Markov kernel only under nonnegative edge weights at `q` and nonzero
partition functions (`boltzmannKernel_isMarkov`).
-/
structure BoltzmannGraph (n : Nat) where
  maxCost : Nat
  edgePoly : Fin n → Fin n → Poly
  edgePoly_len : ∀ i j, (edgePoly i j).length ≤ maxCost + 1

/-- Partition function polynomial `Z_i(q) = ∑_j w_{i,j}(q)`. -/
def partitionPoly {n : Nat} (G : BoltzmannGraph n) (i : Fin n) : Poly :=
  finPolySum (fun j => G.edgePoly i j)

/-- Block flux polynomial `F_{i,B}(q) = ∑_{j : φ j = B} w_{i,j}(q)`. -/
def blockFluxPoly {n m : Nat} (G : BoltzmannGraph n) (φ : Fin n → Fin m)
    (i : Fin n) (B : Fin m) : Poly :=
  finPolySum (fun j => if φ j = B then G.edgePoly i j else [])

/-- Cleared-denominator Boltzmann lumpability discrepancy polynomial
`Δ_{i,i',B}(q) = F_{i,B}(q) Z_{i'}(q) - F_{i',B}(q) Z_i(q)` (degree `≤ 2 * maxCost`). -/
def lumpDiscrepancyPoly {n m : Nat} (G : BoltzmannGraph n) (φ : Fin n → Fin m)
    (i i' : Fin n) (B : Fin m) : Poly :=
  polySub (polyMul (blockFluxPoly G φ i B) (partitionPoly G i'))
          (polyMul (blockFluxPoly G φ i' B) (partitionPoly G i))

theorem lumpDiscrepancyPoly_length_le {n m : Nat} (G : BoltzmannGraph n) (φ : Fin n → Fin m)
    (i i' : Fin n) (B : Fin m) :
    (lumpDiscrepancyPoly G φ i i' B).length ≤ 2 * G.maxCost + 1 := by
  unfold lumpDiscrepancyPoly
  have hZi : (partitionPoly G i).length ≤ G.maxCost + 1 :=
    finPolySum_length_le _ _ (fun j => G.edgePoly_len i j)
  have hZi' : (partitionPoly G i').length ≤ G.maxCost + 1 :=
    finPolySum_length_le _ _ (fun j => G.edgePoly_len i' j)
  have hFi : (blockFluxPoly G φ i B).length ≤ G.maxCost + 1 := by
    apply finPolySum_length_le
    intro j
    split
    · exact G.edgePoly_len i j
    · simp
  have hFi' : (blockFluxPoly G φ i' B).length ≤ G.maxCost + 1 := by
    apply finPolySum_length_le
    intro j
    split
    · exact G.edgePoly_len i' j
    · simp
  have hm1 := polyMul_length_sharp G.maxCost G.maxCost _ _ hFi hZi'
  have hm2 := polyMul_length_sharp G.maxCost G.maxCost _ _ hFi' hZi
  have hsub := polySub_length_le (polyMul (blockFluxPoly G φ i B) (partitionPoly G i'))
                                 (polyMul (blockFluxPoly G φ i' B) (partitionPoly G i))
  omega

/-- Cleared-denominator Boltzmann lumpability predicate at parameter `q = e^{-β} ∈ Q`. -/
def IsBoltzmannLumpableAt {n m : Nat} (G : BoltzmannGraph n) (φ : Fin n → Fin m) (q : Q) : Prop :=
  ∀ i i' : Fin n, φ i = φ i' → ∀ B : Fin m, eval (lumpDiscrepancyPoly G φ i i' B) q = 0

/-- Normalized Boltzmann transition matrix `P(q)_{i,j} = w_{i,j}(q) / Z_i(q)` at `q : Q`. -/
def boltzmannKernel {n : Nat} (G : BoltzmannGraph n) (q : Q) : Mat n n :=
  fun i j => eval (G.edgePoly i j) q / eval (partitionPoly G i) q

/--
**All-β Boltzmann Lumpability Rigidity Theorem:**
If a finite-state Boltzmann graph with edge polynomials of length `≤ maxCost + 1` is
lumpable at `2 * maxCost + 1` pairwise distinct rational parameters `q ∈ qs`,
then it is Boltzmann-lumpable at **ALL** `q : Q`!
-/
theorem boltzmann_lumpability_all_beta {n m : Nat} (G : BoltzmannGraph n) (φ : Fin n → Fin m)
    (qs : List Q) (hDist : NoDup qs) (hLen : 2 * G.maxCost + 1 ≤ qs.length)
    (hLump : ∀ q ∈ qs, IsBoltzmannLumpableAt G φ q) :
    ∀ q : Q, IsBoltzmannLumpableAt G φ q := by
  intro q i i' hφ B
  exact poly_eval_zero_of_roots (2 * G.maxCost + 1)
    (lumpDiscrepancyPoly G φ i i' B) qs
    (lumpDiscrepancyPoly_length_le G φ i i' B)
    hDist hLen
    (fun r hr => hLump r hr i i' hφ B)
    q

/-- With nonnegative edge weights at `q` and nonzero partition functions `Z_i(q)`,
the normalized kernel `P(q)_{i,j} = w_{i,j}(q) / Z_i(q)` is a Markov kernel. -/
theorem boltzmannKernel_isMarkov {n : Nat} (G : BoltzmannGraph n) (q : Q)
    (hW : ∀ i j, 0 ≤ eval (G.edgePoly i j) q)
    (hZ : ∀ i, eval (partitionPoly G i) q ≠ 0) :
    IsMarkovKernel (boltzmannKernel G q) := by
  have hZsum : ∀ i, eval (partitionPoly G i) q = finSum (fun j => eval (G.edgePoly i j) q) :=
    fun i => eval_finPolySum _ _
  have hZnn : ∀ i, 0 ≤ eval (partitionPoly G i) q := fun i => by
    rw [hZsum]
    exact finSum_nonneg (hW i)
  refine ⟨fun i j => mul_nonneg (hW i j) (inv_nonneg (hZnn i)), fun i => ?_⟩
  change finSum (fun j => eval (G.edgePoly i j) q * inv (eval (partitionPoly G i) q)) = 1
  rw [← finSum_mul_right, ← hZsum, mul_inv_cancel (hZ i)]

/-- At any `q : Q` where all partition functions `Z_i(q)` are nonzero,
cleared-denominator Boltzmann lumpability implies exact Kemeny-Snell intertwining
`P(q) V = V P̄(q)` for any representative selector `rep : Fin m → Fin n` with `φ (rep a) = a`. -/
theorem boltzmannKernel_intertwines {n m : Nat} (G : BoltzmannGraph n) (φ : Fin n → Fin m)
    (rep : Fin m → Fin n) (hRep : ∀ a, φ (rep a) = a)
    (q : Q) (hZ : ∀ i, eval (partitionPoly G i) q ≠ 0)
    (hLump : IsBoltzmannLumpableAt G φ q) :
    let P := boltzmannKernel G q
    let Pbar : Mat m m := fun a b => finSum (fun j => if φ j = b then P (rep a) j else 0)
    matMul P (partMat φ) = matMul (partMat φ) Pbar := by
  intro P Pbar
  rw [intertwiner_iff_kemeny_snell]
  intro i B
  have hφ : φ i = φ (rep (φ i)) := (hRep (φ i)).symm
  have hdisc := hLump i (rep (φ i)) hφ B
  unfold lumpDiscrepancyPoly at hdisc
  rw [eval_sub, eval_mul, eval_mul, sub_eq_zero_iff] at hdisc
  have hFi_eval : eval (blockFluxPoly G φ i B) q =
                  finSum (fun j => if φ j = B then eval (G.edgePoly i j) q else 0) := by
    unfold blockFluxPoly
    rw [eval_finPolySum]
    apply finSum_congr; intro j
    split <;> rfl
  have hFr_eval : eval (blockFluxPoly G φ (rep (φ i)) B) q =
                  finSum (fun j => if φ j = B then eval (G.edgePoly (rep (φ i)) j) q else 0) := by
    unfold blockFluxPoly
    rw [eval_finPolySum]
    apply finSum_congr; intro j
    split <;> rfl
  have hLsum : finSum (fun j => if φ j = B then P i j else 0) =
               eval (blockFluxPoly G φ i B) q / eval (partitionPoly G i) q := by
    rw [hFi_eval]
    change finSum (fun j => if φ j = B then eval (G.edgePoly i j) q * inv (eval (partitionPoly G i) q) else 0) =
           finSum (fun j => if φ j = B then eval (G.edgePoly i j) q else 0) * inv (eval (partitionPoly G i) q)
    rw [finSum_mul_right]
    apply finSum_congr; intro j
    split
    · rfl
    · exact (zero_mul _).symm
  have hRsum : Pbar (φ i) B =
               eval (blockFluxPoly G φ (rep (φ i)) B) q / eval (partitionPoly G (rep (φ i))) q := by
    change finSum (fun j => if φ j = B then P (rep (φ i)) j else 0) = _
    rw [hFr_eval]
    change finSum (fun j => if φ j = B then eval (G.edgePoly (rep (φ i)) j) q * inv (eval (partitionPoly G (rep (φ i))) q) else 0) =
           finSum (fun j => if φ j = B then eval (G.edgePoly (rep (φ i)) j) q else 0) * inv (eval (partitionPoly G (rep (φ i))) q)
    rw [finSum_mul_right]
    apply finSum_congr; intro j
    split
    · rfl
    · exact (zero_mul _).symm
  rw [hLsum, hRsum]
  have hZi_ne : eval (partitionPoly G i) q ≠ 0 := hZ i
  have hZr_ne : eval (partitionPoly G (rep (φ i))) q ≠ 0 := hZ (rep (φ i))
  calc eval (blockFluxPoly G φ i B) q / eval (partitionPoly G i) q
      = (eval (blockFluxPoly G φ i B) q * inv (eval (partitionPoly G i) q)) *
        (eval (partitionPoly G (rep (φ i))) q * inv (eval (partitionPoly G (rep (φ i))) q)) := by
          rw [mul_inv_cancel hZr_ne, mul_one]; rfl
    _ = (eval (blockFluxPoly G φ i B) q * eval (partitionPoly G (rep (φ i))) q) *
        (inv (eval (partitionPoly G i) q) * inv (eval (partitionPoly G (rep (φ i))) q)) := by
          rw [mul_assoc, ← mul_assoc (inv (eval (partitionPoly G i) q)),
              mul_comm (inv (eval (partitionPoly G i) q)) (eval (partitionPoly G (rep (φ i))) q),
              mul_assoc, ← mul_assoc]
    _ = (eval (blockFluxPoly G φ (rep (φ i)) B) q * eval (partitionPoly G i) q) *
        (inv (eval (partitionPoly G i) q) * inv (eval (partitionPoly G (rep (φ i))) q)) := by
          rw [hdisc]
    _ = eval (blockFluxPoly G φ (rep (φ i)) B) q *
        ((eval (partitionPoly G i) q * inv (eval (partitionPoly G i) q)) *
         inv (eval (partitionPoly G (rep (φ i))) q)) := by
          rw [mul_assoc, ← mul_assoc (eval (partitionPoly G i) q)]
    _ = eval (blockFluxPoly G φ (rep (φ i)) B) q / eval (partitionPoly G (rep (φ i))) q := by
          rw [mul_inv_cancel hZi_ne, one_mul]; rfl

-- ============================================================
-- Theorem A4: Sharp 3-State Non-Lumpable Obstruction Witness
-- ============================================================

private def q1_3 : Q := RatQ.mk 1 3 (by decide)
private def q2_3 : Q := RatQ.mk 2 3 (by decide)
private def q1_2 : Q := RatQ.mk 1 2 (by decide)
private def q1_6 : Q := RatQ.mk 1 6 (by decide)
private def q5_6 : Q := RatQ.mk 5 6 (by decide)

/-- Explicit 3-state symmetric reversible rational Markov kernel:
`[[2/3, 1/3, 0], [1/3, 1/3, 1/3], [0, 1/3, 2/3]]`. -/
def witness3P : Mat 3 3
  | ⟨0, _⟩, ⟨0, _⟩ => q2_3
  | ⟨0, _⟩, ⟨1, _⟩ => q1_3
  | ⟨0, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => q1_3
  | ⟨1, _⟩, ⟨1, _⟩ => q1_3
  | ⟨1, _⟩, ⟨2, _⟩ => q1_3
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => q1_3
  | ⟨2, _⟩, ⟨2, _⟩ => q2_3

/-- Uniform stationary distribution `(1/3, 1/3, 1/3)`. -/
def witness3Pi : Vec 3 := fun _ => q1_3

/-- Partition `{0, 1} ↦ block 0`, `{2} ↦ block 1`. -/
def witness3Phi : Fin 3 → Fin 2
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩

/-- Canonical `π`-weighted lumped transition matrix `[[5/6, 1/6], [1/3, 2/3]]`. -/
def witness3Pbar : Mat 2 2
  | ⟨0, _⟩, ⟨0, _⟩ => q5_6
  | ⟨0, _⟩, ⟨1, _⟩ => q1_6
  | ⟨1, _⟩, ⟨0, _⟩ => q1_3
  | ⟨1, _⟩, ⟨1, _⟩ => q2_3

/-- Stationary distribution conditioned on block 0: `(1/2, 1/2, 0)`. -/
def witness3Mu0 : Vec 3
  | ⟨0, _⟩ => q1_2
  | ⟨1, _⟩ => q1_2
  | ⟨2, _⟩ => 0

/-- `witness3P` is a genuine exact rational Markov kernel. -/
theorem witness3_isMarkov : IsMarkovKernel witness3P :=
  ⟨by decide, by decide⟩

/-- `witness3Pi` satisfies exact detailed balance for `witness3P`. -/
theorem witness3_detailed_balance : IsDetailedBalance witness3P witness3Pi := by
  unfold IsDetailedBalance
  decide

/-- `witness3P` violates Kemeny-Snell row-sum constancy:
NO `2 × 2` matrix `P̄` satisfies `P V = V P̄`. -/
theorem witness3_not_lumpable :
    ∀ Pbar : Mat 2 2, matMul witness3P (partMat witness3Phi) ≠ matMul (partMat witness3Phi) Pbar := by
  intro Pbar hEq
  have h0 := congrArg (fun M => M ⟨0, by decide⟩ ⟨1, by decide⟩) hEq
  have h1 := congrArg (fun M => M ⟨1, by decide⟩ ⟨1, by decide⟩) hEq
  rw [partMat_matMul] at h0 h1
  -- Both `(V P̄)_{0,1}` and `(V P̄)_{1,1}` equal `P̄_{0,1}`
  have hsame : matMul witness3P (partMat witness3Phi) ⟨0, by decide⟩ ⟨1, by decide⟩ =
               matMul witness3P (partMat witness3Phi) ⟨1, by decide⟩ ⟨1, by decide⟩ :=
    h0.trans h1.symm
  have hdiff : matMul witness3P (partMat witness3Phi) ⟨0, by decide⟩ ⟨1, by decide⟩ ≠
               matMul witness3P (partMat witness3Phi) ⟨1, by decide⟩ ⟨1, by decide⟩ := by decide
  exact hdiff hsame

/--
**Sharp 2-Step Non-Lumpable Obstruction Witness:**
For EVERY `2 × 2` rational matrix `P̄`, `P^2 V ≠ V P̄^2`
(specifically `(P^2 V)_{0,1} = 1/9 ≠ 1/3 = (P^2 V)_{1,1}`).
-/
theorem witness3_p2_obstruction :
    ∀ Pbar : Mat 2 2,
      matMul (matPow witness3P 2) (partMat witness3Phi) ≠
      matMul (partMat witness3Phi) (matPow Pbar 2) := by
  intro Pbar hEq
  have h0 := congrArg (fun M => M ⟨0, by decide⟩ ⟨1, by decide⟩) hEq
  have h1 := congrArg (fun M => M ⟨1, by decide⟩ ⟨1, by decide⟩) hEq
  rw [partMat_matMul] at h0 h1
  have hsame : matMul (matPow witness3P 2) (partMat witness3Phi) ⟨0, by decide⟩ ⟨1, by decide⟩ =
               matMul (matPow witness3P 2) (partMat witness3Phi) ⟨1, by decide⟩ ⟨1, by decide⟩ :=
    h0.trans h1.symm
  have hdiff : matMul (matPow witness3P 2) (partMat witness3Phi) ⟨0, by decide⟩ ⟨1, by decide⟩ ≠
               matMul (matPow witness3P 2) (partMat witness3Phi) ⟨1, by decide⟩ ⟨1, by decide⟩ := by decide
  exact hdiff hsame

/-- Even with stationary-conditioned initial law `μ₀ = (1/2, 1/2, 0)`, step 1 agrees
EXACTLY (`(μ₀^T P V) = (μ̄₀^T P̄) = (5/6, 1/6)`), while step 2 leaks memory
(`(μ₀^T P^2 V)_1 = 2/9 = 8/36 ≠ 9/36 = 1/4 = (μ̄₀^T P̄^2)_1`, exact discrepancy `1/36`)! -/
theorem witness3_step1_agrees_step2_leaks :
    lumpDist witness3Phi (vecMatMul witness3Mu0 (matPow witness3P 1)) =
      vecMatMul (lumpDist witness3Phi witness3Mu0) (matPow witness3Pbar 1) ∧
    lumpDist witness3Phi (vecMatMul witness3Mu0 (matPow witness3P 2)) ≠
      vecMatMul (lumpDist witness3Phi witness3Mu0) (matPow witness3Pbar 2) := by
  constructor
  · funext b
    revert b
    decide
  · intro hEq
    have h1 := congrArg (fun v => v ⟨1, by decide⟩) hEq
    have hne : lumpDist witness3Phi (vecMatMul witness3Mu0 (matPow witness3P 2)) ⟨1, by decide⟩ ≠
               vecMatMul (lumpDist witness3Phi witness3Mu0) (matPow witness3Pbar 2) ⟨1, by decide⟩ := by
      decide
    exact hne h1

end BoltzmannLumpability
