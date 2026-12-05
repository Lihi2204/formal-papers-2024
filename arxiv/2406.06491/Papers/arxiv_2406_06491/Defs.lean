module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Culp, Wilten Nicola, "Input Driven
   Synchronization of Chaotic Neural Networks with Analyticaly Determined Conditional Lyapunov
   Exponents", arXiv:2406.06491 (v1), https://arxiv.org/abs/2406.06491v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for Input-Driven Synchronization of Chaotic Neural Networks

This module defines the canonical mathematical objects for `arXiv:2406.06491v1` (Jordan Culp and
Wilten Nicola, *Input Driven Synchronization of Chaotic Neural Networks with Analyticaly Determined
Conditional Lyapunov Exponents*):

- Row sums $\Omega_i = \sum_{j=1}^N \omega_{ij}$, exact excitatory-inhibitory row-balance
  $\sum_{j=1}^N \omega_{ij} = 0$, the empirical row-centering projection
  $\omega_{ij} = J_{ij} - \frac{1}{N}\sum_{k=1}^N J_{ik}$, and its expectation and second-moment
  identities on a measure space when $\mathbb{E}[J_{ij}] = 0$ and $\mathbb{E}[J_{ij}^2] = g^2 / N$.
- Spatially homogeneous states `syncVec`, the common-input recurrent neural network vector field
  `rnnCommonField`, the neuron-specific-input vector field `rnnGeneralField`, the synchronizing
  forcing profile `syncForcingInput`, and the variation-of-constants scalar trajectory `syncSol`.
- The synchronous variational matrix $-I_N + \phi'(x_s(t))\omega$, the $2 \times 2$ real
  master-stability-function block matrix for complex-conjugate eigenvalue pairs $\mu \pm i\kappa$,
  the perturbation amplitude factor $A_i(t) = \exp(-t + \mu_i \int_0^t \phi'(x_s(s))\,ds)$, the
  finite-horizon and asymptotic time averages of $\phi' \circ x_s$, the conditional Lyapunov
  exponent formula $l_i = -1 + \mu_i q$, and complex diagonalizability of $\omega$ bridged to
  `Module.End.HasEigenvalue`.

## Main declarations

* `Papers.arxiv_2406_06491.rowSum`, `Papers.arxiv_2406_06491.IsRowBalanced`,
  `Papers.arxiv_2406_06491.rowBalance`: row sums, zero-row-sum balance predicate, and empirical
  row-centering operator, together with `isRowBalanced_rowBalance`, `integral_rowBalance_eq_zero`,
  and `integral_rowBalance_sq_eq`.
* `Papers.arxiv_2406_06491.syncVec`, `Papers.arxiv_2406_06491.rnnCommonField`,
  `Papers.arxiv_2406_06491.rnnGeneralField`, `Papers.arxiv_2406_06491.syncForcingInput`,
  `Papers.arxiv_2406_06491.syncSol`: network state and trajectory definitions.
* `Papers.arxiv_2406_06491.variationalMatrix`, `Papers.arxiv_2406_06491.msfBlockMatrix`,
  `Papers.arxiv_2406_06491.msfAmplitude`, `Papers.arxiv_2406_06491.timeAvgDeriv`,
  `Papers.arxiv_2406_06491.HasTimeAvgDeriv`, `Papers.arxiv_2406_06491.condLyapunovExp`,
  `Papers.arxiv_2406_06491.IsComplexDiagonalizable`: master-stability-function and spectral
  carriers.

## Source correspondence

* `manuscript.tex` (`arXiv:2406.06491v1`):
  - Equation `\label{rnn1}` (lines 56–58): `rnnCommonField`.
  - Equation `\label{rsbalance}` and coupling moments (lines 60–69): `rowBalance`, `IsRowBalanced`,
    `isRowBalanced_rowBalance`, `integral_rowBalance_eq_zero`, `integral_rowBalance_sq_eq`.
  - Synchronous solution integral (lines 75–77): `syncVec`, `syncSol`.
  - Equation `\label{mr1}` and time average $q$ (lines 86–98): `timeAvgDeriv`, `HasTimeAvgDeriv`,
    `condLyapunovExp`.
  - Variational matrix, diagonalization, MSF block `\label{bs2}`, and amplitude $A_i(t)$
    (lines 118–170): `variationalMatrix`, `IsComplexDiagonalizable`, `msfBlockMatrix`,
    `msfAmplitude`.
  - Non-row-balanced row sum $\Omega_i$ and neuron-specific input (lines 190–197): `rowSum`,
    `rnnGeneralField`, `syncForcingInput`.

## Formalization Notes

None in this definitions module; see `README.md#formalization-notes` for statement
discrepancies analyzed in downstream proof modules.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_06491

open Filter MeasureTheory
open scoped Matrix Topology

/-! ### Row sums, exact row-balance, and random coupling moments -/

/-- The $i$-th row sum $\Omega_i = \sum_{j=1}^N \omega_{ij}$ of an $N \times N$ real weight matrix
$\omega$. -/
def rowSum {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, ω i j

theorem rowSum_def {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    rowSum ω i = ∑ j : Fin N, ω i j := by
  rfl

@[simp]
theorem rowSum_zero {N : ℕ} (i : Fin N) : rowSum (0 : Matrix (Fin N) (Fin N) ℝ) i = 0 := by
  simp [rowSum]

@[simp]
theorem rowSum_add {N : ℕ} (ω₁ ω₂ : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    rowSum (ω₁ + ω₂) i = rowSum ω₁ i + rowSum ω₂ i := by
  simp [rowSum, Finset.sum_add_distrib]

@[simp]
theorem rowSum_smul {N : ℕ} (a : ℝ) (ω : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    rowSum (a • ω) i = a * rowSum ω i := by
  simp [rowSum, Finset.mul_sum]

/-- Exact excitatory-inhibitory row-balance condition $\sum_{j=1}^N \omega_{ij} = 0$ for every
neuron $i$. -/
def IsRowBalanced {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i : Fin N, rowSum ω i = 0

theorem isRowBalanced_def {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) :
    IsRowBalanced ω = ∀ i : Fin N, rowSum ω i = 0 := by
  rfl

@[simp]
theorem isRowBalanced_iff {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ} :
    IsRowBalanced ω ↔ ∀ i : Fin N, rowSum ω i = 0 := by
  rfl

theorem isRowBalanced_iff_sum_eq_zero {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ} :
    IsRowBalanced ω ↔ ∀ i : Fin N, ∑ j : Fin N, ω i j = 0 := by
  rfl

theorem IsRowBalanced.rowSum_eq_zero {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    (hω : IsRowBalanced ω) (i : Fin N) : rowSum ω i = 0 :=
  hω i

theorem IsRowBalanced.sum_eq_zero {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    (hω : IsRowBalanced ω) (i : Fin N) : ∑ j : Fin N, ω i j = 0 :=
  hω i

theorem isRowBalanced_zero (N : ℕ) : IsRowBalanced (0 : Matrix (Fin N) (Fin N) ℝ) :=
  fun i ↦ rowSum_zero i

theorem IsRowBalanced.smul {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    (hω : IsRowBalanced ω) (g : ℝ) : IsRowBalanced (g • ω) := by
  intro i
  rw [rowSum_smul, hω.rowSum_eq_zero, mul_zero]

/-- Empirical row-centering construction $\omega_{ij} = J_{ij} - \frac{1}{N}\sum_{k=1}^N J_{ik}$
producing a row-balanced weight matrix from an arbitrary coupling matrix $J$. -/
def rowBalance {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ J i j - (N : ℝ)⁻¹ * ∑ k : Fin N, J i k

theorem rowBalance_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) :
    rowBalance J = Matrix.of fun i j ↦ J i j - (N : ℝ)⁻¹ * ∑ k : Fin N, J i k := by
  rfl

@[simp]
theorem rowBalance_apply {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    rowBalance J i j = J i j - (N : ℝ)⁻¹ * ∑ k : Fin N, J i k := by
  rfl

/-- For $N \neq 0$, every row of `rowBalance J` sums to zero. -/
@[simp]
theorem rowSum_rowBalance {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    rowSum (rowBalance J) i = 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [rowSum_def, rowBalance_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul, sub_self]

/-- For $N \neq 0$, the centered coupling matrix $\omega_{ij} = J_{ij} - \frac{1}{N}\sum_k J_{ik}$
satisfies exact row-balance $\sum_{j=1}^N \omega_{ij} = 0$. -/
theorem isRowBalanced_rowBalance {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ) :
    IsRowBalanced (rowBalance J) :=
  fun i ↦ rowSum_rowBalance J i

/-- `rowBalance` fixes a matrix $J$ (with $N \neq 0$) if and only if $J$ is already row-balanced. -/
theorem rowBalance_eq_self_iff {N : ℕ} [NeZero N] {J : Matrix (Fin N) (Fin N) ℝ} :
    rowBalance J = J ↔ IsRowBalanced J := by
  constructor
  · intro h
    rw [← h]
    exact isRowBalanced_rowBalance J
  · intro hJ
    ext i j
    simp [rowBalance_apply, hJ.sum_eq_zero i]

@[simp]
theorem rowBalance_idem {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ) :
    rowBalance (rowBalance J) = rowBalance J :=
  rowBalance_eq_self_iff.mpr (isRowBalanced_rowBalance J)

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun ω₀ ↦ ∑ k ∈ s, f k ω₀) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    (∫ ω₀, (∑ k ∈ s, f k ω₀) ∂μ) = ∑ k ∈ s, ∫ ω₀, f k ω₀ ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hs_int : Integrable (fun ω₀ ↦ ∑ k ∈ s, f k ω₀) μ :=
        integrable_sum_finset s fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      rw [integral_add ha_int hs_int, ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

/-- If a random coupling matrix $J$ on a measure space $(\Omega, \mu)$ has integrable centered
entries $\int J_{ij}\,d\mu = 0$, then its row-balanced weights $\omega = \mathrm{rowBalance}(J)$
also have zero expectation entrywise. -/
theorem integral_rowBalance_eq_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (J : Ω → Matrix (Fin N) (Fin N) ℝ)
    (hint : ∀ i j : Fin N, Integrable (fun ω₀ ↦ J ω₀ i j) μ)
    (hmean : ∀ i j : Fin N, ∫ ω₀, J ω₀ i j ∂μ = 0) (i j : Fin N) :
    ∫ ω₀, rowBalance (J ω₀) i j ∂μ = 0 := by
  have hsum_int : Integrable (fun ω₀ ↦ ∑ k : Fin N, J ω₀ i k) μ :=
    integrable_sum_finset Finset.univ fun k _ ↦ hint i k
  have hsub := integral_sub (hint i j) (hsum_int.const_mul (N : ℝ)⁻¹)
  simp only [rowBalance_apply]
  rw [hsub, integral_const_mul, integral_sum_finset Finset.univ fun k _ ↦ hint i k]
  simp [hmean]

/-- If a random coupling matrix $J$ ($N \neq 0$) has pairwise uncorrelated entries along row $i$
with second moment $\int J_{ik}^2\,d\mu = g^2 / N$, then the row-balanced weights satisfy
$\int (\mathrm{rowBalance}(J)_{ij})^2\,d\mu = \frac{N - 1}{N} \cdot \frac{g^2}{N}$. -/
theorem integral_rowBalance_sq_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    [NeZero N] (J : Ω → Matrix (Fin N) (Fin N) ℝ) (g : ℝ) (i j : Fin N)
    (hint : ∀ a b : Fin N, Integrable (fun ω₀ ↦ J ω₀ i a * J ω₀ i b) μ)
    (hvar : ∀ k : Fin N, ∫ ω₀, (J ω₀ i k) ^ 2 ∂μ = g ^ 2 / N)
    (huncorr : ∀ a b : Fin N, a ≠ b → ∫ ω₀, J ω₀ i a * J ω₀ i b ∂μ = 0) :
    ∫ ω₀, (rowBalance (J ω₀) i j) ^ 2 ∂μ = ((N : ℝ) - 1) / N * (g ^ 2 / N) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let f₁ : Ω → ℝ := fun ω₀ ↦ (J ω₀ i j) ^ 2
  let f₂ : Ω → ℝ := fun ω₀ ↦ 2 * (N : ℝ)⁻¹ * ∑ k : Fin N, J ω₀ i j * J ω₀ i k
  let f₃ : Ω → ℝ := fun ω₀ ↦ ((N : ℝ)⁻¹) ^ 2 * ∑ a : Fin N, ∑ b : Fin N, J ω₀ i a * J ω₀ i b
  have hsq_eq : (fun ω₀ ↦ (rowBalance (J ω₀) i j) ^ 2) = (f₁ - f₂) + f₃ := by
    ext ω₀
    simp only [rowBalance_apply, Pi.add_apply, Pi.sub_apply, f₁, f₂, f₃]
    have h1 : (∑ k : Fin N, J ω₀ i k) ^ 2 =
        ∑ a : Fin N, ∑ b : Fin N, J ω₀ i a * J ω₀ i b := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
    have h2 : J ω₀ i j * ∑ k : Fin N, J ω₀ i k = ∑ k : Fin N, J ω₀ i j * J ω₀ i k :=
      Finset.mul_sum _ _ _
    calc
      (J ω₀ i j - (N : ℝ)⁻¹ * ∑ k : Fin N, J ω₀ i k) ^ 2
        = (J ω₀ i j) ^ 2 - 2 * (N : ℝ)⁻¹ * (J ω₀ i j * ∑ k : Fin N, J ω₀ i k) +
            ((N : ℝ)⁻¹) ^ 2 * (∑ k : Fin N, J ω₀ i k) ^ 2 := by ring
      _ = (J ω₀ i j) ^ 2 - 2 * (N : ℝ)⁻¹ * ∑ k : Fin N, J ω₀ i j * J ω₀ i k +
            ((N : ℝ)⁻¹) ^ 2 * ∑ a : Fin N, ∑ b : Fin N, J ω₀ i a * J ω₀ i b := by
          rw [h1, h2]
  rw [hsq_eq]
  have hint_f₁ : Integrable f₁ μ := by
    simpa [f₁, sq] using hint j j
  have hint_single : Integrable (fun ω₀ ↦ ∑ k : Fin N, J ω₀ i j * J ω₀ i k) μ :=
    integrable_sum_finset Finset.univ fun k _ ↦ hint j k
  have hint_double : Integrable (fun ω₀ ↦ ∑ a : Fin N, ∑ b : Fin N, J ω₀ i a * J ω₀ i b) μ :=
    integrable_sum_finset Finset.univ fun a _ ↦
      integrable_sum_finset Finset.univ fun b _ ↦ hint a b
  have hint_f₂ : Integrable f₂ μ := hint_single.const_mul _
  have hint_f₃ : Integrable f₃ μ := hint_double.const_mul _
  have h_int₁₂ : (∫ ω₀, (f₁ - f₂) ω₀ ∂μ) = (∫ ω₀, f₁ ω₀ ∂μ) - ∫ ω₀, f₂ ω₀ ∂μ :=
    integral_sub hint_f₁ hint_f₂
  have h_int₁₂₃ : (∫ ω₀, ((f₁ - f₂) + f₃) ω₀ ∂μ) = (∫ ω₀, (f₁ - f₂) ω₀ ∂μ) + ∫ ω₀, f₃ ω₀ ∂μ :=
    integral_add (hint_f₁.sub hint_f₂) hint_f₃
  change (∫ ω₀, ((f₁ - f₂) + f₃) ω₀ ∂μ) = _
  rw [h_int₁₂₃, h_int₁₂]
  simp only [f₁, f₂, f₃]
  rw [integral_const_mul, integral_const_mul,
    integral_sum_finset Finset.univ fun k _ ↦ hint j k,
    integral_sum_finset Finset.univ fun a _ ↦
      integrable_sum_finset Finset.univ fun b _ ↦ hint a b]
  have hrow : ∀ a : Fin N, ∑ b : Fin N, ∫ ω₀, J ω₀ i a * J ω₀ i b ∂μ = g ^ 2 / N := by
    intro a
    rw [Finset.sum_eq_single a]
    · simpa [sq] using hvar a
    · intro b _ hba
      exact huncorr a b hba.symm
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have hdouble_val :
      (∑ a : Fin N, ∫ ω₀, (∑ b : Fin N, J ω₀ i a * J ω₀ i b) ∂μ) = (N : ℝ) * (g ^ 2 / N) := by
    have hstep : ∀ a : Fin N,
        (∫ ω₀, (∑ b : Fin N, J ω₀ i a * J ω₀ i b) ∂μ) = g ^ 2 / N := by
      intro a
      rw [integral_sum_finset Finset.univ fun b _ ↦ hint a b, hrow a]
    simp [hstep]
  rw [hvar j, hrow j, hdouble_val]
  field_simp [hN]
  ring

/-! ### Network state vectors, RNN vector fields, and synchronous trajectory -/

/-- The spatially homogeneous (synchronous) state $(s, s, \dots, s) \in \mathbb{R}^N$. -/
def syncVec (N : ℕ) (s : ℝ) : Fin N → ℝ :=
  fun _ ↦ s

theorem syncVec_def (N : ℕ) (s : ℝ) : syncVec N s = fun _ ↦ s := by
  rfl

@[simp]
theorem syncVec_apply (N : ℕ) (s : ℝ) (i : Fin N) : syncVec N s i = s := by
  rfl

@[simp]
theorem syncVec_zero (N : ℕ) : syncVec N 0 = 0 := by
  rfl

theorem syncVec_add (N : ℕ) (s₁ s₂ : ℝ) :
    syncVec N (s₁ + s₂) = syncVec N s₁ + syncVec N s₂ := by
  rfl

theorem syncVec_sub (N : ℕ) (s₁ s₂ : ℝ) :
    syncVec N (s₁ - s₂) = syncVec N s₁ - syncVec N s₂ := by
  rfl

theorem syncVec_smul (N : ℕ) (a s : ℝ) :
    syncVec N (a * s) = a • syncVec N s := by
  rfl

@[simp]
theorem mulVec_syncVec {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (s : ℝ) (i : Fin N) :
    (ω *ᵥ syncVec N s) i = rowSum ω i * s := by
  simp [Matrix.mulVec, dotProduct, rowSum_def, Finset.sum_mul]

/-- Right-hand side of the common-input recurrent neural network
$\dot{x}_i = -x_i + \sum_{j=1}^N \omega_{ij}\phi(x_j) + c(t)$. -/
def rnnCommonField {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (φ c : ℝ → ℝ)
    (t : ℝ) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ -x i + (∑ j : Fin N, ω i j * φ (x j)) + c t

theorem rnnCommonField_def {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (φ c : ℝ → ℝ)
    (t : ℝ) (x : Fin N → ℝ) :
    rnnCommonField ω φ c t x = fun i ↦ -x i + (∑ j : Fin N, ω i j * φ (x j)) + c t := by
  rfl

@[simp]
theorem rnnCommonField_apply {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (φ c : ℝ → ℝ)
    (t : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    rnnCommonField ω φ c t x i = -x i + (∑ j : Fin N, ω i j * φ (x j)) + c t := by
  rfl

/-- Right-hand side of the general recurrent neural network with neuron-specific inputs
$\dot{x}_i = -x_i + \sum_{j=1}^N \omega_{ij}\phi(x_j) + c_i(t)$. -/
def rnnGeneralField {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (φ : ℝ → ℝ)
    (c : ℝ → Fin N → ℝ) (t : ℝ) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ -x i + (∑ j : Fin N, ω i j * φ (x j)) + c t i

theorem rnnGeneralField_def {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (φ : ℝ → ℝ)
    (c : ℝ → Fin N → ℝ) (t : ℝ) (x : Fin N → ℝ) :
    rnnGeneralField ω φ c t x = fun i ↦ -x i + (∑ j : Fin N, ω i j * φ (x j)) + c t i := by
  rfl

@[simp]
theorem rnnGeneralField_apply {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (φ : ℝ → ℝ)
    (c : ℝ → Fin N → ℝ) (t : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    rnnGeneralField ω φ c t x i = -x i + (∑ j : Fin N, ω i j * φ (x j)) + c t i := by
  rfl

@[simp]
theorem rnnGeneralField_syncVec_input {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (φ c : ℝ → ℝ) :
    rnnGeneralField ω φ (fun t ↦ syncVec N (c t)) = rnnCommonField ω φ c := by
  rfl

/-- Neuron-specific forcing profile $c_i(t) = \dot{x}_s(t) + x_s(t) - \Omega_i \phi(x_s(t))$
eliciting the synchronous trajectory $x_s(t)$ in a non-row-balanced network. -/
def syncForcingInput {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (φ x_s : ℝ → ℝ)
    (t : ℝ) (i : Fin N) : ℝ :=
  deriv x_s t + x_s t - rowSum ω i * φ (x_s t)

theorem syncForcingInput_def {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (φ x_s : ℝ → ℝ)
    (t : ℝ) (i : Fin N) :
    syncForcingInput ω φ x_s t i = deriv x_s t + x_s t - rowSum ω i * φ (x_s t) := by
  rfl

@[simp]
theorem syncForcingInput_apply {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (φ x_s : ℝ → ℝ)
    (t : ℝ) (i : Fin N) :
    syncForcingInput ω φ x_s t i = deriv x_s t + x_s t - rowSum ω i * φ (x_s t) := by
  rfl

theorem IsRowBalanced.syncForcingInput_eq {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    (hω : IsRowBalanced ω) (φ x_s : ℝ → ℝ) (t : ℝ) (i : Fin N) :
    syncForcingInput ω φ x_s t i = deriv x_s t + x_s t := by
  simp [hω.rowSum_eq_zero]

/-- Variation-of-constants synchronous solution
$x_s(t) = \int_0^t \exp(t' - t) c(t')\,dt' + x_0 \exp(-t)$ of $\dot{x}_s = -x_s + c(t)$ with
$x_s(0) = x_0$. -/
def syncSol (c : ℝ → ℝ) (x₀ t : ℝ) : ℝ :=
  (∫ s in 0..t, Real.exp (s - t) * c s) + x₀ * Real.exp (-t)

theorem syncSol_def (c : ℝ → ℝ) (x₀ t : ℝ) :
    syncSol c x₀ t = (∫ s in 0..t, Real.exp (s - t) * c s) + x₀ * Real.exp (-t) := by
  rfl

@[simp]
theorem syncSol_at_zero (c : ℝ → ℝ) (x₀ : ℝ) : syncSol c x₀ 0 = x₀ := by
  simp [syncSol]

/-! ### Variational matrix, MSF blocks, time averages, and conditional Lyapunov exponents -/

/-- Synchronous variational matrix $-I_N + \phi'(x_s(t))\omega$ governing leading-order
perturbations $\dot{\epsilon} = (-I_N + \phi'(x_s(t))\omega)\epsilon$ around $x_s(t)$. -/
def variationalMatrix {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (φ x_s : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  -1 + deriv φ (x_s t) • ω

theorem variationalMatrix_def {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (φ x_s : ℝ → ℝ) (t : ℝ) :
    variationalMatrix ω φ x_s t = -1 + deriv φ (x_s t) • ω := by
  rfl

@[simp]
theorem variationalMatrix_mulVec_apply {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (φ x_s : ℝ → ℝ) (t : ℝ) (ε : Fin N → ℝ) (i : Fin N) :
    (variationalMatrix ω φ x_s t *ᵥ ε) i =
      -ε i + deriv φ (x_s t) * ∑ j : Fin N, ω i j * ε j := by
  rw [variationalMatrix, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec]
  simp [Matrix.mulVec, dotProduct]

/-- The $2 \times 2$ real master-stability-function block matrix associated with a complex-conjugate
eigenvalue pair $\mu \pm i\kappa$:
$$\begin{pmatrix} -1 + \mu\phi'(x_s(t)) & -\kappa\phi'(x_s(t)) \\
\kappa\phi'(x_s(t)) & -1 + \mu\phi'(x_s(t)) \end{pmatrix}.$$ -/
def msfBlockMatrix (μ κ : ℝ) (φ x_s : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -1 + μ * deriv φ (x_s t) else -(κ * deriv φ (x_s t))
    else
      if j = 0 then κ * deriv φ (x_s t) else -1 + μ * deriv φ (x_s t)

theorem msfBlockMatrix_def (μ κ : ℝ) (φ x_s : ℝ → ℝ) (t : ℝ) :
    msfBlockMatrix μ κ φ x_s t = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then -1 + μ * deriv φ (x_s t) else -(κ * deriv φ (x_s t))
      else
        if j = 0 then κ * deriv φ (x_s t) else -1 + μ * deriv φ (x_s t) := by
  rfl

@[simp]
theorem msfBlockMatrix_zero_zero (μ κ : ℝ) (φ x_s : ℝ → ℝ) (t : ℝ) :
    msfBlockMatrix μ κ φ x_s t 0 0 = -1 + μ * deriv φ (x_s t) := by
  rfl

@[simp]
theorem msfBlockMatrix_zero_one (μ κ : ℝ) (φ x_s : ℝ → ℝ) (t : ℝ) :
    msfBlockMatrix μ κ φ x_s t 0 1 = -(κ * deriv φ (x_s t)) := by
  rfl

@[simp]
theorem msfBlockMatrix_one_zero (μ κ : ℝ) (φ x_s : ℝ → ℝ) (t : ℝ) :
    msfBlockMatrix μ κ φ x_s t 1 0 = κ * deriv φ (x_s t) := by
  rfl

@[simp]
theorem msfBlockMatrix_one_one (μ κ : ℝ) (φ x_s : ℝ → ℝ) (t : ℝ) :
    msfBlockMatrix μ κ φ x_s t 1 1 = -1 + μ * deriv φ (x_s t) := by
  rfl

@[simp]
theorem msfBlockMatrix_mulVec_zero (μ κ : ℝ) (φ x_s : ℝ → ℝ) (t : ℝ) (η : Fin 2 → ℝ) :
    (msfBlockMatrix μ κ φ x_s t *ᵥ η) 0 =
      (-1 + μ * deriv φ (x_s t)) * η 0 - κ * deriv φ (x_s t) * η 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

@[simp]
theorem msfBlockMatrix_mulVec_one (μ κ : ℝ) (φ x_s : ℝ → ℝ) (t : ℝ) (η : Fin 2 → ℝ) :
    (msfBlockMatrix μ κ φ x_s t *ᵥ η) 1 =
      (-1 + μ * deriv φ (x_s t)) * η 1 + κ * deriv φ (x_s t) * η 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Modal perturbation amplitude factor
$A_i(t) = \exp\bigl(-t + \mu_i \int_0^t \phi'(x_s(s))\,ds\bigr)$. -/
def msfAmplitude (μ : ℝ) (φ x_s : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-t + μ * ∫ s in 0..t, deriv φ (x_s s))

theorem msfAmplitude_def (μ : ℝ) (φ x_s : ℝ → ℝ) (t : ℝ) :
    msfAmplitude μ φ x_s t = Real.exp (-t + μ * ∫ s in 0..t, deriv φ (x_s s)) := by
  rfl

@[simp]
theorem msfAmplitude_zero (μ : ℝ) (φ x_s : ℝ → ℝ) : msfAmplitude μ φ x_s 0 = 1 := by
  simp [msfAmplitude]

theorem msfAmplitude_pos (μ : ℝ) (φ x_s : ℝ → ℝ) (t : ℝ) : 0 < msfAmplitude μ φ x_s t :=
  Real.exp_pos _

@[simp]
theorem log_msfAmplitude (μ : ℝ) (φ x_s : ℝ → ℝ) (t : ℝ) :
    Real.log (msfAmplitude μ φ x_s t) = -t + μ * ∫ s in 0..t, deriv φ (x_s s) :=
  Real.log_exp _

/-- Finite-horizon Cesàro average $q^*(T) = \frac{1}{T}\int_0^T \phi'(x_s(s))\,ds$. -/
def timeAvgDeriv (φ x_s : ℝ → ℝ) (T : ℝ) : ℝ :=
  T⁻¹ * ∫ s in 0..T, deriv φ (x_s s)

theorem timeAvgDeriv_def (φ x_s : ℝ → ℝ) (T : ℝ) :
    timeAvgDeriv φ x_s T = T⁻¹ * ∫ s in 0..T, deriv φ (x_s s) := by
  rfl

/-- Convergence of the long-time average
$q = \lim_{T \to \infty} \frac{1}{T}\int_0^T \phi'(x_s(s))\,ds$. -/
def HasTimeAvgDeriv (φ x_s : ℝ → ℝ) (q : ℝ) : Prop :=
  Tendsto (timeAvgDeriv φ x_s) atTop (𝓝 q)

theorem hasTimeAvgDeriv_def (φ x_s : ℝ → ℝ) (q : ℝ) :
    HasTimeAvgDeriv φ x_s q = Tendsto (timeAvgDeriv φ x_s) atTop (𝓝 q) := by
  rfl

@[simp]
theorem hasTimeAvgDeriv_iff {φ x_s : ℝ → ℝ} {q : ℝ} :
    HasTimeAvgDeriv φ x_s q ↔ Tendsto (timeAvgDeriv φ x_s) atTop (𝓝 q) := by
  rfl

theorem HasTimeAvgDeriv.unique {φ x_s : ℝ → ℝ} {q₁ q₂ : ℝ}
    (h₁ : HasTimeAvgDeriv φ x_s q₁) (h₂ : HasTimeAvgDeriv φ x_s q₂) : q₁ = q₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Analytical conditional Lyapunov exponent $l_i = -1 + \mu_i q$ associated with eigenvalue real
part $\mu_i$ and asymptotic slope average $q$. -/
def condLyapunovExp (μ q : ℝ) : ℝ :=
  -1 + μ * q

theorem condLyapunovExp_def (μ q : ℝ) : condLyapunovExp μ q = -1 + μ * q := by
  rfl

@[simp]
theorem condLyapunovExp_zero_left (q : ℝ) : condLyapunovExp 0 q = -1 := by
  simp [condLyapunovExp]

@[simp]
theorem condLyapunovExp_zero_right (μ : ℝ) : condLyapunovExp μ 0 = -1 := by
  simp [condLyapunovExp]

/-! ### Complex diagonalizability and eigenvalue correspondence -/

/-- A real $N \times N$ weight matrix $\omega$ is complex-diagonalizable if over $\mathbb{C}$ there
exist an invertible matrix $P$ and diagonal entries $\lambda_1, \dots, \lambda_N \in \mathbb{C}$
such that $\omega = P^{-1} \mathrm{diag}(\lambda) P$. -/
def IsComplexDiagonalizable {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ (P : (Matrix (Fin N) (Fin N) ℂ)ˣ) (eig : Fin N → ℂ),
    ω.map Complex.ofReal = P⁻¹.val * Matrix.diagonal eig * P.val

theorem isComplexDiagonalizable_def {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) :
    IsComplexDiagonalizable ω = ∃ (P : (Matrix (Fin N) (Fin N) ℂ)ˣ) (eig : Fin N → ℂ),
      ω.map Complex.ofReal = P⁻¹.val * Matrix.diagonal eig * P.val := by
  rfl

@[simp]
theorem isComplexDiagonalizable_iff {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ} :
    IsComplexDiagonalizable ω ↔ ∃ (P : (Matrix (Fin N) (Fin N) ℂ)ˣ) (eig : Fin N → ℂ),
      ω.map Complex.ofReal = P⁻¹.val * Matrix.diagonal eig * P.val := by
  rfl

/-- Equivalent similarity formulation $P \omega_{\mathbb{C}} P^{-1} = \mathrm{diag}(\lambda)$. -/
theorem mul_map_ofReal_mul_inv_eq_diagonal {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {P : (Matrix (Fin N) (Fin N) ℂ)ˣ} {eig : Fin N → ℂ}
    (hP : ω.map Complex.ofReal = P⁻¹.val * Matrix.diagonal eig * P.val) :
    P.val * ω.map Complex.ofReal * P⁻¹.val = Matrix.diagonal eig := by
  rw [hP]
  simp [Matrix.mul_assoc]

/-- Every diagonal entry $\lambda_i$ in a complex diagonalization
$\omega = P^{-1}\mathrm{diag}(\lambda)P$ is an eigenvalue of $\omega_{\mathbb{C}}$. -/
theorem hasEigenvalue_of_eq_inv_mul_diagonal_mul {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {P : (Matrix (Fin N) (Fin N) ℂ)ˣ} {eig : Fin N → ℂ}
    (hP : ω.map Complex.ofReal = P⁻¹.val * Matrix.diagonal eig * P.val) (i : Fin N) :
    Module.End.HasEigenvalue (ω.map Complex.ofReal).mulVecLin (eig i) := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  refine ⟨P⁻¹.val *ᵥ Pi.single i 1, ?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, hP]
    calc
      (P⁻¹.val * Matrix.diagonal eig * P.val) *ᵥ (P⁻¹.val *ᵥ Pi.single i 1)
        = P⁻¹.val *ᵥ (Matrix.diagonal eig *ᵥ ((P.val * P⁻¹.val) *ᵥ Pi.single i 1)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = P⁻¹.val *ᵥ (Matrix.diagonal eig *ᵥ Pi.single i 1) := by
          rw [Units.mul_inv, Matrix.one_mulVec]
      _ = P⁻¹.val *ᵥ (eig i • Pi.single i 1) := by
          congr 1
          ext k
          simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs with hki <;> simp [hki]
      _ = eig i • (P⁻¹.val *ᵥ Pi.single i 1) := Matrix.mulVec_smul _ _ _
  · intro hzero
    have h1 : (P.val *ᵥ (P⁻¹.val *ᵥ (Pi.single i (1 : ℂ) : Fin N → ℂ))) i = 0 := by
      rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, Pi.single_eq_same] at h1
    exact one_ne_zero h1

/-- Conversely, every complex eigenvalue of $\omega_{\mathbb{C}} = P^{-1}\mathrm{diag}(\lambda)P$
appears among the diagonal entries $\lambda_1, \dots, \lambda_N$. -/
theorem exists_eq_eig_of_hasEigenvalue {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {P : (Matrix (Fin N) (Fin N) ℂ)ˣ} {eig : Fin N → ℂ}
    (hP : ω.map Complex.ofReal = P⁻¹.val * Matrix.diagonal eig * P.val) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (ω.map Complex.ofReal).mulVecLin μ) :
    ∃ i : Fin N, μ = eig i := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hμ
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv_mem
  have hPv_ne : P.val *ᵥ v ≠ 0 := by
    intro h0
    apply hv_ne
    calc
      v = (P⁻¹.val * P.val) *ᵥ v := by simp
      _ = P⁻¹.val *ᵥ (P.val *ᵥ v) := (Matrix.mulVec_mulVec v P⁻¹.val P.val).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hPv_ne
  refine ⟨i, ?_⟩
  have hdiag : Matrix.diagonal eig *ᵥ (P.val *ᵥ v) = μ • (P.val *ᵥ v) := by
    calc
      Matrix.diagonal eig *ᵥ (P.val *ᵥ v)
        = (P.val * P⁻¹.val) *ᵥ (Matrix.diagonal eig *ᵥ (P.val *ᵥ v)) := by simp
      _ = P.val *ᵥ ((P⁻¹.val * Matrix.diagonal eig * P.val) *ᵥ v) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = P.val *ᵥ ((ω.map Complex.ofReal) *ᵥ v) := by rw [← hP]
      _ = P.val *ᵥ (μ • v) := by rw [hv_mem]
      _ = μ • (P.val *ᵥ v) := Matrix.mulVec_smul _ _ _
  have hi_eq := congr_fun hdiag i
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi_eq
  exact (mul_right_cancel₀ hi hi_eq).symm

/-- Universal quantification over all complex eigenvalues of
$\omega_{\mathbb{C}} = P^{-1}\mathrm{diag}(\lambda)P$ is equivalent to quantification over the
diagonal index $i \in \mathrm{Fin}\,N$. -/
theorem forall_hasEigenvalue_iff_forall_eig {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {P : (Matrix (Fin N) (Fin N) ℂ)ˣ} {eig : Fin N → ℂ}
    (hP : ω.map Complex.ofReal = P⁻¹.val * Matrix.diagonal eig * P.val) (Q : ℂ → Prop) :
    (∀ μ : ℂ, Module.End.HasEigenvalue (ω.map Complex.ofReal).mulVecLin μ → Q μ) ↔
      ∀ i : Fin N, Q (eig i) := by
  constructor
  · intro h i
    exact h (eig i) (hasEigenvalue_of_eq_inv_mul_diagonal_mul hP i)
  · intro h μ hμ
    obtain ⟨i, rfl⟩ := exists_eq_eig_of_hasEigenvalue hP hμ
    exact h i

end Papers.arxiv_2406_06491
