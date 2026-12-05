module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brij Nandan Tripathi, Hanumant Singh
   Shekhawat, Seip Weiland, "Tensor-based empirical interpolation method and its application in
   model reduction", arXiv:2410.21770, https://arxiv.org/abs/2410.21770. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Papers.arxiv_2410_21770.MatrixDifferentialReduction

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# ODE Complexity Tables (Tables 4 & 5) and 2D Allen–Cahn Model Instantiation

Formalization of the computational complexity tables and the 2D Allen–Cahn semi-linear test
problem in Section 4
of Tripathi, Shekhawat, and Weiland,
*"Tensor-based empirical interpolation method and its application in model reduction"*
(`arXiv:2410.21770`):

1. **Online and offline Runge–Kutta complexity counts (Tables `\label{tab:tableN1}` &
   `\label{tab:tableN2}`)**:
   `teimMatrixOdeOnlineCostLR`, `teimMatrixOdeOnlineCostRL`, `vecOdeOnlineCost`,
   `vecTeimExplicitKronCost`, `teimMatrixOdeOnlineCostLR_lt_RL_iff`,
   `teimMatrixOdeOnlineCostLR_lt_vecOdeOnlineCost`, `tensorPodOfflineCost`, `svdPodOfflineCost`,
   `twoDimDeimOfflineCost`, `deimOfflineCost`, `teimMatrixPrecomputeCost`,
   `teimVecPrecomputeCost`, `podDeimPrecomputeCost`, `teimMatrixOfflineTotalCost`,
   `teimVecOfflineTotalCost`, `podDeimOfflineTotalCost`, and dominance theorems.
2. **2D Allen–Cahn finite-difference discretization and joint non-vacuity instantiation**:
   `allenCahnNonlinearity`, `allenCahnInit`, and `allenCahn_teim_nonvacuous` (using
   `-Matrix.dirichletLaplacian1D`, `Matrix.isSymm_dirichletLaplacian1D`, and
   `Matrix.posDef_dirichletLaplacian1D`).

## Source correspondence

* Table `\label{tab:tableN1}`: `teimMatrixOdeOnlineCostLR`, `teimMatrixOdeOnlineCostRL`,
  `vecOdeOnlineCost`, `vecTeimExplicitKronCost`, `teimMatrixOdeOnlineCostLR_lt_RL_iff`,
  `teimMatrixOdeOnlineCostLR_lt_vecOdeOnlineCost`.
* Table `\label{tab:tableN2}`: `tensorPodOfflineCost`, `svdPodOfflineCost`,
  `twoDimDeimOfflineCost`, `deimOfflineCost`, `teimMatrixPrecomputeCost`,
  `teimVecPrecomputeCost`, `podDeimPrecomputeCost`, `teimMatrixOfflineTotalCost`,
  `teimVecOfflineTotalCost`, `podDeimOfflineTotalCost`,
  `tensorPodOfflineCost_lt_svdPodOfflineCost_iff`, `twoDimDeimOfflineCost_lt_deimOfflineCost`,
  `teimMatrixPrecomputeCost_lt_teimVecPrecomputeCost`,
  `teimMatrixOfflineTotalCost_lt_teimVecOfflineTotalCost`,
  `teimMatrixOfflineTotalCost_lt_podDeimOfflineTotalCost`.
* Section 4.2.1: `allenCahnNonlinearity`, `allenCahnInit`,
  `allenCahn_teim_nonvacuous`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2410_21770

/-! ### 1. Online and Offline Computational Complexity Counts (Tables 4 & 5) -/

section OdeComplexity

/-- Leading online scalar multiplication count per Runge–Kutta step for the TEIM-reduced
semi-linear matrix ODE (eq. `\label{eqn5667}`) using left-to-right nonlinear evaluation
(Table `\label{tab:tableN1}`): `k₁² k₂ + k₂² k₁ + k₁ m₁ m₂ + k₁ k₂ m₂`. -/
def teimMatrixOdeOnlineCostLR (k₁ k₂ m₁ m₂ : ℕ) : ℕ :=
  k₁ ^ 2 * k₂ + k₂ ^ 2 * k₁ + k₁ * m₁ * m₂ + k₁ * k₂ * m₂

/-- Definitional expansion of `teimMatrixOdeOnlineCostLR`. -/
theorem teimMatrixOdeOnlineCostLR_def (k₁ k₂ m₁ m₂ : ℕ) :
    teimMatrixOdeOnlineCostLR k₁ k₂ m₁ m₂ =
      k₁ ^ 2 * k₂ + k₂ ^ 2 * k₁ + k₁ * m₁ * m₂ + k₁ * k₂ * m₂ := rfl

/-- Leading online scalar multiplication count per Runge–Kutta step for the TEIM-reduced
semi-linear matrix ODE (eq. `\label{eqn5667}`) using right-to-left nonlinear evaluation
(Table `\label{tab:tableN1}`): `k₁² k₂ + k₂² k₁ + k₂ m₁ m₂ + k₁ k₂ m₁`. -/
def teimMatrixOdeOnlineCostRL (k₁ k₂ m₁ m₂ : ℕ) : ℕ :=
  k₁ ^ 2 * k₂ + k₂ ^ 2 * k₁ + k₂ * m₁ * m₂ + k₁ * k₂ * m₁

/-- Definitional expansion of `teimMatrixOdeOnlineCostRL`. -/
theorem teimMatrixOdeOnlineCostRL_def (k₁ k₂ m₁ m₂ : ℕ) :
    teimMatrixOdeOnlineCostRL k₁ k₂ m₁ m₂ =
      k₁ ^ 2 * k₂ + k₂ ^ 2 * k₁ + k₂ * m₁ * m₂ + k₁ * k₂ * m₁ := rfl

/-- Leading online scalar multiplication count per Runge–Kutta step for the TEIM-reduced vector
ODE and POD–DEIM vector ODE with `k = k₁ k₂` and `m = m₁ m₂` (Table `\label{tab:tableN1}`):
`k₁² k₂² + k₁ k₂ m₁ m₂`. -/
def vecOdeOnlineCost (k₁ k₂ m₁ m₂ : ℕ) : ℕ :=
  k₁ ^ 2 * k₂ ^ 2 + k₁ * k₂ * m₁ * m₂

/-- Definitional expansion of `vecOdeOnlineCost`. -/
theorem vecOdeOnlineCost_def (k₁ k₂ m₁ m₂ : ℕ) :
    vecOdeOnlineCost k₁ k₂ m₁ m₂ = k₁ ^ 2 * k₂ ^ 2 + k₁ * k₂ * m₁ * m₂ := rfl

/-- Online scalar multiplication count per step `k² + k m₁² m₂²` for the vectorized TEIM
reduced system without pre-collapsing `Vᵀ (W₂ ⊗_k W₁)` (Section 4.3). -/
def vecTeimExplicitKronCost (k m₁ m₂ : ℕ) : ℕ :=
  k ^ 2 + k * m₁ ^ 2 * m₂ ^ 2

/-- Definitional expansion of `vecTeimExplicitKronCost`. -/
theorem vecTeimExplicitKronCost_def (k m₁ m₂ : ℕ) :
    vecTeimExplicitKronCost k m₁ m₂ = k ^ 2 + k * m₁ ^ 2 * m₂ ^ 2 := rfl

/-- Exact evaluation-direction comparison for `teimMatrixOdeOnlineCostLR` vs.
`teimMatrixOdeOnlineCostRL`: when `k₁ = k₂ = k > 0`, left-to-right nonlinear evaluation uses
strictly fewer scalar multiplications than right-to-left iff `m₂ < m₁`. -/
theorem teimMatrixOdeOnlineCostLR_lt_RL_iff {k : ℕ} (hk : 0 < k) (m₁ m₂ : ℕ) :
    teimMatrixOdeOnlineCostLR k k m₁ m₂ < teimMatrixOdeOnlineCostRL k k m₁ m₂ ↔ m₂ < m₁ := by
  simp only [teimMatrixOdeOnlineCostLR_def, teimMatrixOdeOnlineCostRL_def]
  have hk2 : 0 < k * k := Nat.mul_pos hk hk
  constructor
  · intro h
    by_contra hle
    have hge : m₁ ≤ m₂ := Nat.le_of_not_lt hle
    have h1 : k * k * m₁ ≤ k * k * m₂ := Nat.mul_le_mul_left (k * k) hge
    have h2 : k * m₁ * m₂ = k * m₁ * m₂ := rfl
    omega
  · intro h
    have h1 : k * k * m₂ < k * k * m₁ := Nat.mul_lt_mul_of_pos_left h hk2
    omega

/-- **Online ODE complexity dominance** (Table `\label{tab:tableN1}`): whenever `1 ≤ k₁`, `2 ≤ k₂`,
`1 ≤ m₁`, `1 ≤ m₂`, and `k₁ + k₂ + m₂ ≤ k₁ * k₂`, the matrix TEIM ODE requires strictly fewer
online scalar multiplications per step than the vectorized TEIM / POD–DEIM ODE. -/
theorem teimMatrixOdeOnlineCostLR_lt_vecOdeOnlineCost {k₁ k₂ m₁ m₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 2 ≤ k₂) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hdom : k₁ + k₂ + m₂ ≤ k₁ * k₂) :
    teimMatrixOdeOnlineCostLR k₁ k₂ m₁ m₂ < vecOdeOnlineCost k₁ k₂ m₁ m₂ := by
  simp only [teimMatrixOdeOnlineCostLR_def, vecOdeOnlineCost_def]
  have h1 : k₁ ^ 2 * k₂ + k₂ ^ 2 * k₁ + k₁ * k₂ * m₂ ≤ k₁ ^ 2 * k₂ ^ 2 := by
    calc k₁ ^ 2 * k₂ + k₂ ^ 2 * k₁ + k₁ * k₂ * m₂
        = k₁ * k₂ * (k₁ + k₂ + m₂) := by ring
      _ ≤ k₁ * k₂ * (k₁ * k₂) := Nat.mul_le_mul_left (k₁ * k₂) hdom
      _ = k₁ ^ 2 * k₂ ^ 2 := by ring
  have h2 : k₁ * m₁ * m₂ < k₁ * k₂ * m₁ * m₂ := by
    have hpos : 0 < k₁ * m₁ * m₂ := Nat.mul_pos (Nat.mul_pos hk₁ hm₁) hm₂
    calc k₁ * m₁ * m₂
        = 1 * (k₁ * m₁ * m₂) := (Nat.one_mul _).symm
      _ < k₂ * (k₁ * m₁ * m₂) := Nat.mul_lt_mul_of_pos_right hk₂ hpos
      _ = k₁ * k₂ * m₁ * m₂ := by ring
  omega

/-- Offline tensor POD basis computation cost `n₁² n₂ n_s + n₂² n₁ n_s`
(Table `\label{tab:tableN2}`). -/
def tensorPodOfflineCost (n₁ n₂ n_s : ℕ) : ℕ :=
  n₁ ^ 2 * n₂ * n_s + n₂ ^ 2 * n₁ * n_s

/-- Definitional expansion of `tensorPodOfflineCost`. -/
theorem tensorPodOfflineCost_def (n₁ n₂ n_s : ℕ) :
    tensorPodOfflineCost n₁ n₂ n_s = n₁ ^ 2 * n₂ * n_s + n₂ ^ 2 * n₁ * n_s := rfl

/-- Offline SVD POD basis computation cost `n₁ n₂ n_s²` (Table `\label{tab:tableN2}`). -/
def svdPodOfflineCost (n₁ n₂ n_s : ℕ) : ℕ :=
  n₁ * n₂ * n_s ^ 2

/-- Definitional expansion of `svdPodOfflineCost`. -/
theorem svdPodOfflineCost_def (n₁ n₂ n_s : ℕ) :
    svdPodOfflineCost n₁ n₂ n_s = n₁ * n₂ * n_s ^ 2 := rfl

/-- Offline 2D-DEIM index selection cost `(m₁⁴ + m₁ n₁) + (m₂⁴ + m₂ n₂)`
(Table `\label{tab:tableN2}`). -/
def twoDimDeimOfflineCost (n₁ n₂ m₁ m₂ : ℕ) : ℕ :=
  (m₁ ^ 4 + m₁ * n₁) + (m₂ ^ 4 + m₂ * n₂)

/-- Definitional expansion of `twoDimDeimOfflineCost`. -/
theorem twoDimDeimOfflineCost_def (n₁ n₂ m₁ m₂ : ℕ) :
    twoDimDeimOfflineCost n₁ n₂ m₁ m₂ = (m₁ ^ 4 + m₁ * n₁) + (m₂ ^ 4 + m₂ * n₂) := rfl

/-- Offline flattened DEIM index selection cost `m₁⁴ m₂⁴ + m₁ m₂ n₁ n₂`
(Table `\label{tab:tableN2}`). -/
def deimOfflineCost (n₁ n₂ m₁ m₂ : ℕ) : ℕ :=
  m₁ ^ 4 * m₂ ^ 4 + m₁ * m₂ * n₁ * n₂

/-- Definitional expansion of `deimOfflineCost`. -/
theorem deimOfflineCost_def (n₁ n₂ m₁ m₂ : ℕ) :
    deimOfflineCost n₁ n₂ m₁ m₂ = m₁ ^ 4 * m₂ ^ 4 + m₁ * m₂ * n₁ * n₂ := rfl

/-- Offline precomputation cost for the TEIM-reduced semi-linear matrix ODE
(Table `\label{tab:tableN2}`): precomputing `A_r`, `B_r`, `V₁ᵀ U₁ (P₃ U₁)⁻¹`, and
`V₂ᵀ U₂ (P₄ U₂)⁻¹`. -/
def teimMatrixPrecomputeCost (n₁ n₂ k₁ k₂ m₁ m₂ : ℕ) : ℕ :=
  (n₁ ^ 2 * k₁ + n₁ * k₁ ^ 2) + (n₂ ^ 2 * k₂ + n₂ * k₂ ^ 2) +
    (n₁ * k₁ * m₁ + m₁ ^ 2 * n₁ + m₁ ^ 3) + (n₂ * k₂ * m₂ + m₂ ^ 2 * n₂ + m₂ ^ 3)

/-- Definitional expansion of `teimMatrixPrecomputeCost`. -/
theorem teimMatrixPrecomputeCost_def (n₁ n₂ k₁ k₂ m₁ m₂ : ℕ) :
    teimMatrixPrecomputeCost n₁ n₂ k₁ k₂ m₁ m₂ =
      (n₁ ^ 2 * k₁ + n₁ * k₁ ^ 2) + (n₂ ^ 2 * k₂ + n₂ * k₂ ^ 2) +
        (n₁ * k₁ * m₁ + m₁ ^ 2 * n₁ + m₁ ^ 3) + (n₂ * k₂ * m₂ + m₂ ^ 2 * n₂ + m₂ ^ 3) := rfl

/-- Offline precomputation cost for the TEIM-reduced vector ODE (Table `\label{tab:tableN2}`). -/
def teimVecPrecomputeCost (n₁ n₂ k₁ k₂ m₁ m₂ : ℕ) : ℕ :=
  (n₁ ^ 2 * n₂ ^ 2 * k₁ * k₂ + n₁ * n₂ * k₁ ^ 2 * k₂ ^ 2) +
    (n₁ * m₁ ^ 2 + n₂ * m₂ ^ 2 + m₁ ^ 3 + m₂ ^ 3 +
      n₁ * m₁ * m₂ * n₂ + k₁ * k₂ * n₁ * n₂ * m₁ * m₂)

/-- Definitional expansion of `teimVecPrecomputeCost`. -/
theorem teimVecPrecomputeCost_def (n₁ n₂ k₁ k₂ m₁ m₂ : ℕ) :
    teimVecPrecomputeCost n₁ n₂ k₁ k₂ m₁ m₂ =
      (n₁ ^ 2 * n₂ ^ 2 * k₁ * k₂ + n₁ * n₂ * k₁ ^ 2 * k₂ ^ 2) +
        (n₁ * m₁ ^ 2 + n₂ * m₂ ^ 2 + m₁ ^ 3 + m₂ ^ 3 +
          n₁ * m₁ * m₂ * n₂ + k₁ * k₂ * n₁ * n₂ * m₁ * m₂) := rfl

/-- Offline precomputation cost for the POD–DEIM vector ODE (Table `\label{tab:tableN2}`). -/
def podDeimPrecomputeCost (n₁ n₂ k₁ k₂ m₁ m₂ : ℕ) : ℕ :=
  (n₁ ^ 2 * n₂ ^ 2 * k₁ * k₂ + n₁ * n₂ * k₁ ^ 2 * k₂ ^ 2) +
    (n₁ * n₂ * k₁ * k₂ * m₁ * m₂ + m₁ ^ 2 * m₂ ^ 2 * n₁ * n₂ + m₁ ^ 3 * m₂ ^ 3)

/-- Definitional expansion of `podDeimPrecomputeCost`. -/
theorem podDeimPrecomputeCost_def (n₁ n₂ k₁ k₂ m₁ m₂ : ℕ) :
    podDeimPrecomputeCost n₁ n₂ k₁ k₂ m₁ m₂ =
      (n₁ ^ 2 * n₂ ^ 2 * k₁ * k₂ + n₁ * n₂ * k₁ ^ 2 * k₂ ^ 2) +
        (n₁ * n₂ * k₁ * k₂ * m₁ * m₂ + m₁ ^ 2 * m₂ ^ 2 * n₁ * n₂ + m₁ ^ 3 * m₂ ^ 3) := rfl

/-- Total offline construction cost for the TEIM-reduced semi-linear matrix ODE
(Table `\label{tab:tableN2}`). -/
def teimMatrixOfflineTotalCost (n₁ n₂ n_s k₁ k₂ m₁ m₂ : ℕ) : ℕ :=
  tensorPodOfflineCost n₁ n₂ n_s + twoDimDeimOfflineCost n₁ n₂ m₁ m₂ +
    teimMatrixPrecomputeCost n₁ n₂ k₁ k₂ m₁ m₂

/-- Definitional expansion of `teimMatrixOfflineTotalCost`. -/
theorem teimMatrixOfflineTotalCost_def (n₁ n₂ n_s k₁ k₂ m₁ m₂ : ℕ) :
    teimMatrixOfflineTotalCost n₁ n₂ n_s k₁ k₂ m₁ m₂ =
      tensorPodOfflineCost n₁ n₂ n_s + twoDimDeimOfflineCost n₁ n₂ m₁ m₂ +
        teimMatrixPrecomputeCost n₁ n₂ k₁ k₂ m₁ m₂ := rfl

/-- Total offline construction cost for the TEIM-reduced vector ODE (Table `\label{tab:tableN2}`).
-/
def teimVecOfflineTotalCost (n₁ n₂ n_s k₁ k₂ m₁ m₂ : ℕ) : ℕ :=
  tensorPodOfflineCost n₁ n₂ n_s + twoDimDeimOfflineCost n₁ n₂ m₁ m₂ +
    teimVecPrecomputeCost n₁ n₂ k₁ k₂ m₁ m₂

/-- Definitional expansion of `teimVecOfflineTotalCost`. -/
theorem teimVecOfflineTotalCost_def (n₁ n₂ n_s k₁ k₂ m₁ m₂ : ℕ) :
    teimVecOfflineTotalCost n₁ n₂ n_s k₁ k₂ m₁ m₂ =
      tensorPodOfflineCost n₁ n₂ n_s + twoDimDeimOfflineCost n₁ n₂ m₁ m₂ +
        teimVecPrecomputeCost n₁ n₂ k₁ k₂ m₁ m₂ := rfl

/-- Total offline construction cost for the POD–DEIM vector ODE (Table `\label{tab:tableN2}`). -/
def podDeimOfflineTotalCost (n₁ n₂ n_s k₁ k₂ m₁ m₂ : ℕ) : ℕ :=
  svdPodOfflineCost n₁ n₂ n_s + deimOfflineCost n₁ n₂ m₁ m₂ +
    podDeimPrecomputeCost n₁ n₂ k₁ k₂ m₁ m₂

/-- Definitional expansion of `podDeimOfflineTotalCost`. -/
theorem podDeimOfflineTotalCost_def (n₁ n₂ n_s k₁ k₂ m₁ m₂ : ℕ) :
    podDeimOfflineTotalCost n₁ n₂ n_s k₁ k₂ m₁ m₂ =
      svdPodOfflineCost n₁ n₂ n_s + deimOfflineCost n₁ n₂ m₁ m₂ +
        podDeimPrecomputeCost n₁ n₂ k₁ k₂ m₁ m₂ := rfl

/-- Exact basis-generation cost comparison (Table `\label{tab:tableN2}`): for `0 < n₁, n₂, n_s`,
`tensorPodOfflineCost n₁ n₂ n_s < svdPodOfflineCost n₁ n₂ n_s ↔ n₁ + n₂ < n_s`. -/
theorem tensorPodOfflineCost_lt_svdPodOfflineCost_iff {n₁ n₂ n_s : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hns : 0 < n_s) :
    tensorPodOfflineCost n₁ n₂ n_s < svdPodOfflineCost n₁ n₂ n_s ↔ n₁ + n₂ < n_s := by
  simp only [tensorPodOfflineCost_def, svdPodOfflineCost_def]
  have hL : n₁ ^ 2 * n₂ * n_s + n₂ ^ 2 * n₁ * n_s = n₁ * n₂ * n_s * (n₁ + n₂) := by ring
  have hR : n₁ * n₂ * n_s ^ 2 = n₁ * n₂ * n_s * n_s := by ring
  have hpos : 0 < n₁ * n₂ * n_s := Nat.mul_pos (Nat.mul_pos hn₁ hn₂) hns
  rw [hL, hR]
  exact Nat.mul_lt_mul_left hpos

private lemma add_lt_mul_of_four_le {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) : a + b < a * b := by
  have h1 : 4 * a ≤ a * b := by
    rw [Nat.mul_comm a b]
    exact Nat.mul_le_mul_right a hb
  have h2 : 4 * b ≤ a * b := Nat.mul_le_mul_right b ha
  omega

private lemma mul4_le {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℕ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (h₄ : a₄ ≤ b₄) :
    a₁ * a₂ * a₃ * a₄ ≤ b₁ * b₂ * b₃ * b₄ :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃) h₄

/-- Offline index-selection dominance: `twoDimDeimOfflineCost < deimOfflineCost` for
`2 ≤ m₁, 2 ≤ m₂, 0 < n₁, 0 < n₂`. -/
theorem twoDimDeimOfflineCost_lt_deimOfflineCost {n₁ n₂ m₁ m₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) :
    twoDimDeimOfflineCost n₁ n₂ m₁ m₂ < deimOfflineCost n₁ n₂ m₁ m₂ := by
  simp only [twoDimDeimOfflineCost_def, deimOfflineCost_def]
  have hp1 : 4 ≤ m₁ ^ 4 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hm₁ 4)
  have hp2 : 4 ≤ m₂ ^ 4 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hm₂ 4)
  have hpow := add_lt_mul_of_four_le hp1 hp2
  have ha : 2 * (m₁ * n₁) ≤ m₁ * m₂ * n₁ * n₂ := by
    calc 2 * (m₁ * n₁) = m₁ * 2 * n₁ * 1 := by ring
      _ ≤ m₁ * m₂ * n₁ * n₂ := mul4_le le_rfl hm₂ le_rfl hn₂
  have hb : 2 * (m₂ * n₂) ≤ m₁ * m₂ * n₁ * n₂ := by
    calc 2 * (m₂ * n₂) = 2 * m₂ * 1 * n₂ := by ring
      _ ≤ m₁ * m₂ * n₁ * n₂ := mul4_le hm₁ le_rfl hn₁ le_rfl
  omega

/-- Offline operator precomputation dominance: `teimMatrixPrecomputeCost < teimVecPrecomputeCost`
for `2 ≤ n₁, 2 ≤ n₂` and `1 ≤ k₁, k₂, m₁, m₂`. -/
theorem teimMatrixPrecomputeCost_lt_teimVecPrecomputeCost {n₁ n₂ k₁ k₂ m₁ m₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    teimMatrixPrecomputeCost n₁ n₂ k₁ k₂ m₁ m₂ <
      teimVecPrecomputeCost n₁ n₂ k₁ k₂ m₁ m₂ := by
  simp only [teimMatrixPrecomputeCost_def, teimVecPrecomputeCost_def]
  have hn1_sq : 4 ≤ n₁ ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hn₁ 2)
  have hn2_sq : 4 ≤ n₂ ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hn₂ 2)
  have hk1_sq : 1 ≤ k₁ ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hk₁ 2)
  have hk2_sq : 1 ≤ k₂ ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hk₂ 2)
  have ha1 : 4 * (n₁ ^ 2 * k₁) ≤ n₁ ^ 2 * n₂ ^ 2 * k₁ * k₂ := by
    calc 4 * (n₁ ^ 2 * k₁) = n₁ ^ 2 * 4 * k₁ * 1 := by ring
      _ ≤ n₁ ^ 2 * n₂ ^ 2 * k₁ * k₂ := mul4_le le_rfl hn2_sq le_rfl hk₂
  have ha2 : 4 * (n₂ ^ 2 * k₂) ≤ n₁ ^ 2 * n₂ ^ 2 * k₁ * k₂ := by
    calc 4 * (n₂ ^ 2 * k₂) = 4 * n₂ ^ 2 * 1 * k₂ := by ring
      _ ≤ n₁ ^ 2 * n₂ ^ 2 * k₁ * k₂ := mul4_le hn1_sq le_rfl hk₁ le_rfl
  have hp1 : 0 < n₁ ^ 2 * n₂ ^ 2 * k₁ * k₂ := by positivity
  have hb1 : 2 * (n₁ * k₁ ^ 2) ≤ n₁ * n₂ * k₁ ^ 2 * k₂ ^ 2 := by
    calc 2 * (n₁ * k₁ ^ 2) = n₁ * 2 * k₁ ^ 2 * 1 := by ring
      _ ≤ n₁ * n₂ * k₁ ^ 2 * k₂ ^ 2 := mul4_le le_rfl hn₂ le_rfl hk2_sq
  have hb2 : 2 * (n₂ * k₂ ^ 2) ≤ n₁ * n₂ * k₁ ^ 2 * k₂ ^ 2 := by
    calc 2 * (n₂ * k₂ ^ 2) = 2 * n₂ * 1 * k₂ ^ 2 := by ring
      _ ≤ n₁ * n₂ * k₁ ^ 2 * k₂ ^ 2 := mul4_le hn₁ le_rfl hk1_sq le_rfl
  have hc1 : 2 * (n₁ * k₁ * m₁) ≤ k₁ * k₂ * n₁ * n₂ * m₁ * m₂ := by
    calc 2 * (n₁ * k₁ * m₁) = (k₁ * 1 * n₁ * 2) * (m₁ * 1) := by ring
      _ ≤ (k₁ * k₂ * n₁ * n₂) * (m₁ * m₂) :=
          Nat.mul_le_mul (mul4_le le_rfl hk₂ le_rfl hn₂) (Nat.mul_le_mul le_rfl hm₂)
      _ = k₁ * k₂ * n₁ * n₂ * m₁ * m₂ := by ring
  have hc2 : 2 * (n₂ * k₂ * m₂) ≤ k₁ * k₂ * n₁ * n₂ * m₁ * m₂ := by
    calc 2 * (n₂ * k₂ * m₂) = (1 * k₂ * 2 * n₂) * (1 * m₂) := by ring
      _ ≤ (k₁ * k₂ * n₁ * n₂) * (m₁ * m₂) :=
          Nat.mul_le_mul (mul4_le hk₁ le_rfl hn₁ le_rfl) (Nat.mul_le_mul hm₁ le_rfl)
      _ = k₁ * k₂ * n₁ * n₂ * m₁ * m₂ := by ring
  have hm1_eq : m₁ ^ 2 * n₁ = n₁ * m₁ ^ 2 := by ring
  have hm2_eq : m₂ ^ 2 * n₂ = n₂ * m₂ ^ 2 := by ring
  omega

/-- Total offline dominance of the matrix TEIM ODE over the vectorized TEIM ODE
(Table `\label{tab:tableN2}`). -/
theorem teimMatrixOfflineTotalCost_lt_teimVecOfflineTotalCost {n₁ n₂ n_s k₁ k₂ m₁ m₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    teimMatrixOfflineTotalCost n₁ n₂ n_s k₁ k₂ m₁ m₂ <
      teimVecOfflineTotalCost n₁ n₂ n_s k₁ k₂ m₁ m₂ := by
  simp only [teimMatrixOfflineTotalCost_def, teimVecOfflineTotalCost_def]
  have h := teimMatrixPrecomputeCost_lt_teimVecPrecomputeCost hn₁ hn₂ hk₁ hk₂ hm₁ hm₂
  omega

/-- Total offline dominance of the matrix TEIM ODE over the POD–DEIM ODE
(Table `\label{tab:tableN2}`) when `n₁ + n₂ < n_s`. -/
theorem teimMatrixOfflineTotalCost_lt_podDeimOfflineTotalCost {n₁ n₂ n_s k₁ k₂ m₁ m₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) (hns : n₁ + n₂ < n_s) :
    teimMatrixOfflineTotalCost n₁ n₂ n_s k₁ k₂ m₁ m₂ <
      podDeimOfflineTotalCost n₁ n₂ n_s k₁ k₂ m₁ m₂ := by
  have hpod := tensorPodOfflineCost_lt_svdPodOfflineCost_iff
    (lt_of_lt_of_le (by decide) hn₁) (lt_of_lt_of_le (by decide) hn₂) (by omega) |>.mpr hns
  have hdeim := twoDimDeimOfflineCost_lt_deimOfflineCost
    (lt_of_lt_of_le (by decide) hn₁) (lt_of_lt_of_le (by decide) hn₂) hm₁ hm₂
  have hpre : teimMatrixPrecomputeCost n₁ n₂ k₁ k₂ m₁ m₂ ≤
      podDeimPrecomputeCost n₁ n₂ k₁ k₂ m₁ m₂ := by
    simp only [teimMatrixPrecomputeCost_def, podDeimPrecomputeCost_def]
    have hn1_sq : 4 ≤ n₁ ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hn₁ 2)
    have hn2_sq : 4 ≤ n₂ ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hn₂ 2)
    have hk1_sq : 1 ≤ k₁ ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hk₁ 2)
    have hk2_sq : 1 ≤ k₂ ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hk₂ 2)
    have hm1_cu : 4 ≤ m₁ ^ 3 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hm₁ 3)
    have hm2_cu : 4 ≤ m₂ ^ 3 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hm₂ 3)
    have ha1 : 4 * (n₁ ^ 2 * k₁) ≤ n₁ ^ 2 * n₂ ^ 2 * k₁ * k₂ := by
      calc 4 * (n₁ ^ 2 * k₁) = n₁ ^ 2 * 4 * k₁ * 1 := by ring
        _ ≤ n₁ ^ 2 * n₂ ^ 2 * k₁ * k₂ := mul4_le le_rfl hn2_sq le_rfl hk₂
    have ha2 : 4 * (n₂ ^ 2 * k₂) ≤ n₁ ^ 2 * n₂ ^ 2 * k₁ * k₂ := by
      calc 4 * (n₂ ^ 2 * k₂) = 4 * n₂ ^ 2 * 1 * k₂ := by ring
        _ ≤ n₁ ^ 2 * n₂ ^ 2 * k₁ * k₂ := mul4_le hn1_sq le_rfl hk₁ le_rfl
    have hb1 : 2 * (n₁ * k₁ ^ 2) ≤ n₁ * n₂ * k₁ ^ 2 * k₂ ^ 2 := by
      calc 2 * (n₁ * k₁ ^ 2) = n₁ * 2 * k₁ ^ 2 * 1 := by ring
        _ ≤ n₁ * n₂ * k₁ ^ 2 * k₂ ^ 2 := mul4_le le_rfl hn₂ le_rfl hk2_sq
    have hb2 : 2 * (n₂ * k₂ ^ 2) ≤ n₁ * n₂ * k₁ ^ 2 * k₂ ^ 2 := by
      calc 2 * (n₂ * k₂ ^ 2) = 2 * n₂ * 1 * k₂ ^ 2 := by ring
        _ ≤ n₁ * n₂ * k₁ ^ 2 * k₂ ^ 2 := mul4_le hn₁ le_rfl hk1_sq le_rfl
    have hc1 : 2 * (n₁ * k₁ * m₁) ≤ n₁ * n₂ * k₁ * k₂ * m₁ * m₂ := by
      calc 2 * (n₁ * k₁ * m₁) = (n₁ * 2 * k₁ * 1) * (m₁ * 1) := by ring
        _ ≤ (n₁ * n₂ * k₁ * k₂) * (m₁ * m₂) :=
            Nat.mul_le_mul (mul4_le le_rfl hn₂ le_rfl hk₂)
              (Nat.mul_le_mul le_rfl (by omega))
        _ = n₁ * n₂ * k₁ * k₂ * m₁ * m₂ := by ring
    have hc2 : 2 * (n₂ * k₂ * m₂) ≤ n₁ * n₂ * k₁ * k₂ * m₁ * m₂ := by
      calc 2 * (n₂ * k₂ * m₂) = (2 * n₂ * 1 * k₂) * (1 * m₂) := by ring
        _ ≤ (n₁ * n₂ * k₁ * k₂) * (m₁ * m₂) :=
            Nat.mul_le_mul (mul4_le hn₁ le_rfl hk₁ le_rfl)
              (Nat.mul_le_mul (by omega) le_rfl)
        _ = n₁ * n₂ * k₁ * k₂ * m₁ * m₂ := by ring
    have hm1_sq : 2 ≤ m₁ ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hm₁ 2)
    have hm2_sq : 2 ≤ m₂ ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hm₂ 2)
    have hd1 : 2 * (m₁ ^ 2 * n₁) ≤ m₁ ^ 2 * m₂ ^ 2 * n₁ * n₂ := by
      calc 2 * (m₁ ^ 2 * n₁) = m₁ ^ 2 * 2 * n₁ * 1 := by ring
        _ ≤ m₁ ^ 2 * m₂ ^ 2 * n₁ * n₂ := mul4_le le_rfl hm2_sq le_rfl (by omega)
    have hd2 : 2 * (m₂ ^ 2 * n₂) ≤ m₁ ^ 2 * m₂ ^ 2 * n₁ * n₂ := by
      calc 2 * (m₂ ^ 2 * n₂) = 2 * m₂ ^ 2 * 1 * n₂ := by ring
        _ ≤ m₁ ^ 2 * m₂ ^ 2 * n₁ * n₂ := mul4_le hm1_sq le_rfl (by omega) le_rfl
    have he := add_lt_mul_of_four_le hm1_cu hm2_cu
    omega
  simp only [teimMatrixOfflineTotalCost_def, podDeimOfflineTotalCost_def]
  omega

end OdeComplexity

/-! ### 2. 2D Allen–Cahn Discretization and Joint Intended-Domain Non-Vacuity Witness -/

section AllenCahnInstantiation

/-- Pointwise cubic reaction nonlinearity `F(u) = -(1 / ε₂²) (u³ - u)` of the 2D Allen–Cahn
equation (Section 4.2.1). -/
noncomputable def allenCahnNonlinearity {nx ny : ℕ} (ε₂ : ℝ) (U : Matrix (Fin nx) (Fin ny) ℝ) :
    Matrix (Fin nx) (Fin ny) ℝ :=
  Matrix.of fun i j ↦ -(1 / ε₂ ^ 2) * (U i j ^ 3 - U i j)

/-- Definitional expansion of `allenCahnNonlinearity`. -/
theorem allenCahnNonlinearity_def {nx ny : ℕ} (ε₂ : ℝ) (U : Matrix (Fin nx) (Fin ny) ℝ) :
    allenCahnNonlinearity ε₂ U = Matrix.of fun i j ↦ -(1 / ε₂ ^ 2) * (U i j ^ 3 - U i j) := rfl

/-- Entrywise evaluation of `allenCahnNonlinearity`. -/
@[simp, grind =]
theorem allenCahnNonlinearity_apply {nx ny : ℕ} (ε₂ : ℝ) (U : Matrix (Fin nx) (Fin ny) ℝ)
    (i : Fin nx) (j : Fin ny) :
    allenCahnNonlinearity ε₂ U i j = -(1 / ε₂ ^ 2) * (U i j ^ 3 - U i j) := rfl

/-- Discretized initial state `u(x_i, y_j, 0) = 0.05 sin(x_i) cos(y_j)` on `[0, 2π]²` for the 2D
Allen–Cahn equation (Section 4.2.1). -/
noncomputable def allenCahnInit (nx ny : ℕ) : Matrix (Fin nx) (Fin ny) ℝ :=
  Matrix.of fun i j ↦
    0.05 * Real.sin (2 * Real.pi * ((i.1 : ℝ) + 1) / ((nx : ℝ) + 1)) *
      Real.cos (2 * Real.pi * ((j.1 : ℝ) + 1) / ((ny : ℝ) + 1))

/-- Definitional expansion of `allenCahnInit`. -/
theorem allenCahnInit_def (nx ny : ℕ) :
    allenCahnInit nx ny = Matrix.of fun i j ↦
      0.05 * Real.sin (2 * Real.pi * ((i.1 : ℝ) + 1) / ((nx : ℝ) + 1)) *
        Real.cos (2 * Real.pi * ((j.1 : ℝ) + 1) / ((ny : ℝ) + 1)) := rfl

/-- Entrywise evaluation of `allenCahnInit`. -/
@[simp, grind =]
theorem allenCahnInit_apply (nx ny : ℕ) (i : Fin nx) (j : Fin ny) :
    allenCahnInit nx ny i j =
      0.05 * Real.sin (2 * Real.pi * ((i.1 : ℝ) + 1) / ((nx : ℝ) + 1)) *
        Real.cos (2 * Real.pi * ((j.1 : ℝ) + 1) / ((ny : ℝ) + 1)) := rfl

private lemma rectBasis_isQOrthonormal (n k : ℕ) (hk : k ≤ n) :
    let V : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) V := by
  intro V
  rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
  ext a b
  simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  have hsum : (∑ x : Fin n,
      (if x.1 = a.1 then (1 : ℝ) else 0) * (if x.1 = b.1 then 1 else 0)) =
      if a = b then 1 else 0 := by
    have ha : a.1 < n := lt_of_lt_of_le a.isLt hk
    rw [Finset.sum_eq_single ⟨a.1, ha⟩]
    · by_cases hab : a = b
      · subst hab; simp
      · have hab' : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
        simp [hab, hab']
    · intro x _ hx
      have hx' : x.1 ≠ a.1 := fun h ↦ hx (Fin.ext h)
      simp [hx']
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  exact hsum

/-- **Joint intended-domain non-vacuity witness on the `30 × 30` 2D Allen–Cahn model**
(Section 4.2.1, Table `\label{tab:table6}` row 1: `n_x = n_y = 30`,
`k₁ = k₂ = m₁ = m₂ = 5`, `ε₁ = 10⁻²`, `ε₂ = 1`): confirms that the discrete 2D Dirichlet Laplacian
operators `A = B = -ε₁ L_{30, h}` (`Matrix.dirichletLaplacian1D`), cubic nonlinearity `F`, nonzero
initial state `X₀`, orthonormal state basis matrices `V₁, V₂`, and linearly independent
interpolation bases `U₁, U₂` jointly satisfy symmetry, strict negative-definiteness of the
diffusion operators, Galerkin projection, DEIM/TEIM invertibility, and complexity dominance. -/
theorem allenCahn_teim_nonvacuous :
    let h := 2 * Real.pi / 31
    let A : Matrix (Fin 30) (Fin 30) ℝ := -(0.01 : ℝ) • Matrix.dirichletLaplacian1D 30 h
    let B : Matrix (Fin 30) (Fin 30) ℝ := -(0.01 : ℝ) • Matrix.dirichletLaplacian1D 30 h
    let F : Matrix (Fin 30) (Fin 30) ℝ → ℝ → Matrix (Fin 30) (Fin 30) ℝ :=
      fun U _ ↦ allenCahnNonlinearity 1 U
    let X₀ := allenCahnInit 30 30
    let V₁ : Matrix (Fin 30) (Fin 5) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let V₂ : Matrix (Fin 30) (Fin 5) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let U₁ : Matrix (Fin 30) (Fin 5) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let U₂ : Matrix (Fin 30) (Fin 5) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    (A.IsSymm ∧ B.IsSymm ∧ (-A).PosDef ∧ (-B).PosDef) ∧
      X₀ ≠ 0 ∧
      (Matrix.IsQOrthonormal (1 : Matrix (Fin 30) (Fin 30) ℝ) V₁ ∧
        Matrix.IsQOrthonormal (1 : Matrix (Fin 30) (Fin 30) ℝ) V₂) ∧
      (LinearIndependent ℝ U₁.col ∧ LinearIndependent ℝ U₂.col) ∧
      (IsUnit (twoDimDeimRowSelector U₁ * U₁) ∧ IsUnit (twoDimDeimColSelector U₂ * U₂)) ∧
      (∀ Xr t, V₁ᵀ * fomMatrixRhs A B F (V₁ * Xr * V₂ᵀ) t * V₂ =
        galerkinMatrixRhs A B F V₁ V₂ Xr t) ∧
      (teimMatrixOdeOnlineCostLR 5 5 5 5 < vecOdeOnlineCost 5 5 5 5 ∧
        teimMatrixOfflineTotalCost 30 30 200 5 5 5 5 <
          podDeimOfflineTotalCost 30 30 200 5 5 5 5) := by
  intro h A B F X₀ V₁ V₂ U₁ U₂
  have hh : h ≠ 0 := by
    dsimp only [h]
    positivity
  have hpos : ((0.01 : ℝ) • Matrix.dirichletLaplacian1D 30 h).PosDef :=
    (Matrix.posDef_dirichletLaplacian1D 30 hh).smul (by positivity : (0 : ℝ) < 0.01)
  have hnegA : -A = (0.01 : ℝ) • Matrix.dirichletLaplacian1D 30 h := by simp [A]
  have hsymm : A.IsSymm ∧ B.IsSymm ∧ (-A).PosDef ∧ (-B).PosDef :=
    ⟨(Matrix.isSymm_dirichletLaplacian1D 30 h).smul (-0.01),
      (Matrix.isSymm_dirichletLaplacian1D 30 h).smul (-0.01),
      hnegA ▸ hpos, hnegA ▸ hpos⟩
  have hX₀ : X₀ ≠ 0 := by
    intro hz
    have h00 := congrArg (fun M : Matrix (Fin 30) (Fin 30) ℝ ↦ M 0 0) hz
    dsimp only [X₀] at h00
    rw [allenCahnInit_apply, Matrix.zero_apply] at h00
    have hpi : 0 < Real.pi := Real.pi_pos
    have harg_pos : 0 < 2 * Real.pi * (((0 : Fin 30).1 : ℝ) + 1) / ((30 : ℝ) + 1) := by
      norm_num; positivity
    have harg_lt_half : 2 * Real.pi * (((0 : Fin 30).1 : ℝ) + 1) / ((30 : ℝ) + 1) <
        Real.pi / 2 := by
      norm_num; linarith
    have hsin : 0 < Real.sin (2 * Real.pi * (((0 : Fin 30).1 : ℝ) + 1) / ((30 : ℝ) + 1)) :=
      Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith)
    have hcos : 0 < Real.cos (2 * Real.pi * (((0 : Fin 30).1 : ℝ) + 1) / ((30 : ℝ) + 1)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, harg_lt_half⟩
    have hprod : 0 < 0.05 * Real.sin (2 * Real.pi * (((0 : Fin 30).1 : ℝ) + 1) / ((30 : ℝ) + 1)) *
        Real.cos (2 * Real.pi * (((0 : Fin 30).1 : ℝ) + 1) / ((30 : ℝ) + 1)) := by
      positivity
    exact hprod.ne' h00
  have hV₁ : Matrix.IsQOrthonormal (1 : Matrix (Fin 30) (Fin 30) ℝ) V₁ :=
    rectBasis_isQOrthonormal 30 5 (by decide)
  have hV₂ : Matrix.IsQOrthonormal (1 : Matrix (Fin 30) (Fin 30) ℝ) V₂ :=
    rectBasis_isQOrthonormal 30 5 (by decide)
  have hU₁ : LinearIndependent ℝ U₁.col :=
    Matrix.mulVec_injective_iff.mp hV₁.mulVec_injective
  have hU₂ : LinearIndependent ℝ U₂.col :=
    Matrix.mulVec_injective_iff.mp hV₂.mulVec_injective
  have hU₁_inv : IsUnit (twoDimDeimRowSelector U₁ * U₁) := by
    rw [twoDimDeimRowSelector_def]
    exact isUnit_deimRowSelector_mul hU₁
  have hU₂_inv : IsUnit (twoDimDeimColSelector U₂ * U₂) := by
    rw [twoDimDeimColSelector_def]
    exact isUnit_deimRowSelector_mul hU₂
  have hV₁T : V₁ᵀ * V₁ = 1 := by
    simpa only [Matrix.isQOrthonormal_def, Matrix.mul_one] using hV₁
  have hV₂T : V₂ᵀ * V₂ = 1 := by
    simpa only [Matrix.isQOrthonormal_def, Matrix.mul_one] using hV₂
  refine ⟨hsymm, hX₀, ⟨hV₁, hV₂⟩, ⟨hU₁, hU₂⟩, ⟨hU₁_inv, hU₂_inv⟩, ?_, ?_⟩
  · intro Xr t
    exact galerkinMatrixRhs_eq_proj A B F hV₁T hV₂T Xr t
  · refine ⟨?_, ?_⟩
    · exact teimMatrixOdeOnlineCostLR_lt_vecOdeOnlineCost
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact teimMatrixOfflineTotalCost_lt_podDeimOfflineTotalCost
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end AllenCahnInstantiation

end Papers.arxiv_2410_21770
