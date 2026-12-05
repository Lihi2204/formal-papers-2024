module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nan Chen and Honghu Liu,
   "Minimum Reduced-Order Models via Causal Inference", arXiv:2407.00271 (v2),
   https://arxiv.org/abs/2407.00271v2.
   Original paper copyright (c) 2024 Nan Chen and Honghu Liu, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse ROM Parameter Estimation, POD-Galerkin KSE Projection, and EnKBF

Formalization of Sections 2.3, 3.1.2, and 3.4 of Nan Chen and Honghu Liu,
*Minimum Reduced-Order Models via Causal Inference* (`arXiv:2407.00271v2`), on genuine real
matrices, `L^2([0, L])` interval integrals, smooth periodic functions, and finite-ensemble
Kalman--Bucy filter operators.

## Main declarations

- **Sparse ROM parameter estimation (`Subsec:ParameterEstimation`)**:
  - `Dynamics.ROM.ActiveTerm`, `Dynamics.ROM.card_activeTerm_eq_sum`,
    `Dynamics.ROM.romDesignMatrix`, `Dynamics.ROM.romDesignMatrix_mulVec_apply`: block-sparse
    ROM model matrix $M(a) \in \mathbb{R}^{n \times s}$ and row-wise active-term expansion.
  - `Dynamics.ROM.augDesignMatrix`, `Dynamics.ROM.augParam`,
    `Dynamics.ROM.augDesignMatrix_mulVec_augParam`, `Dynamics.ROM.romDriftWithKnown`:
    constant-forcing augmentation $[M(a)\;\; I_n]$ and known-drift extension $M(a)\Theta + Q(a)$.
  - `Dynamics.ROM.romDiagGaussianNLL`, `Dynamics.ROM.rowDesignMatrix`,
    `Dynamics.ROM.rowResponse`, `Dynamics.ROM.romDiagGaussianNLL_eq_sum_olsObjective`,
    `Dynamics.ROM.isMinOn_romDiagGaussianNLL_iff`,
    `Dynamics.ROM.isMinOn_romDiagGaussianNLL_iff_of_diag_noise`: exact row decoupling of the
    diagonal-noise Gaussian negative log-likelihood and proof that its unique full-rank global
    minimizer equals the row-wise unweighted OLS estimator, independently of the nonzero
    diagonal noise standard deviations.
- **POD-Galerkin projection of the 1D KSE (`Sec_Galerkin_POD`)**:
  - `Dynamics.ROM.l2Inner`, `Dynamics.ROM.podLinearMatrix`, `Dynamics.ROM.podQuadTensor`,
    `Dynamics.ROM.podField`, `Dynamics.ROM.podGalerkinRHS`: $L^2([0, L])$ inner product,
    POD-Galerkin linear operator matrix $A_{nj}$, quadratic advection tensor $B_{ij}^n$,
    reconstructed field $u_G^{\mathrm{POD}}$, and Galerkin vector field.
  - `Dynamics.ROM.podField_energy_eq_sum_sq`: Parseval kinetic energy identity
    $\int_0^L (u_G^{\mathrm{POD}}(x))^2\,dx = \sum_n a_n^2$ for continuous orthonormal POD modes.
  - `Dynamics.ROM.podLinearMatrix_isSymm`: symmetry of the projected KSE linear operator
    $A_{nj} = A_{jn}$ for $C^4$ $L$-periodic POD modes via iterated integration by parts.
  - `Dynamics.ROM.podQuadTensor_energy_conservation`,
    `Dynamics.ROM.podGalerkinRHS_energy_balance`: exact quadratic energy conservation
    $\sum_{n,i,j} B_{ij}^n a_i a_j a_n = 0$ for $C^1$ $L$-periodic POD modes.
- **Ensemble Kalman--Bucy Filter (`Sec_DA_results`)**:
  - `Dynamics.ROM.ensembleMean`, `Dynamics.ROM.ensembleSampleCov`,
    `Dynamics.ROM.ensembleCrossCov`, `Dynamics.ROM.enkbfGain`, `Dynamics.ROM.enkbfDrift`:
    sample ensemble mean, covariance, cross-covariance, repaired EnKBF Kalman gain, and
    ensemble drift.
  - `Dynamics.ROM.ensembleSampleCov_isSymm`, `Dynamics.ROM.ensembleSampleCov_posSemidef`:
    symmetry and positive semidefiniteness (for $p \ge 2$) of the sample covariance matrix.
  - `Dynamics.ROM.ensembleMean_const`, `Dynamics.ROM.ensembleSampleCov_const`,
    `Dynamics.ROM.enkbfGain_const`, `Dynamics.ROM.enkbfDrift_const`: collapsed-ensemble
    behavior when all ensemble members coincide.
  - `Dynamics.ROM.ensembleMean_affine`, `Dynamics.ROM.ensembleCrossCov_affine`,
    `Dynamics.ROM.enkbfGain_affine`: exact linear-Gaussian Kalman--Bucy gain reduction
    $P_{zz} H^{\mathsf{T}} (\sigma_{11}\sigma_{11}^{\mathsf{T}})^{-1}$.
  - `Dynamics.ROM.enkbfGainPaperWritten`,
    `Dynamics.ROM.enkbfGainPaperWritten_fails_linear_gaussian`: formalization of the printed
    gain formula in `EnKBF_Variance` (whose `m × m` codomain cannot multiply an `r`-dimensional
    innovation whenever `m ≠ r`, such as `17 ≠ 3`) and disproof showing failure to assimilate
    observations even in the square `r = m = 1` linear-Gaussian case.

## Source correspondence

From `Chen_Liu24_manuscript_v2.tex` (`arXiv:2407.00271v2`):

- `\label{Subsec:ParameterEstimation}`, `\label{Identified_Model}`: `ActiveTerm`,
  `romDesignMatrix`, `romDesignMatrix_mulVec_apply`, `augDesignMatrix`, `augParam`,
  `augDesignMatrix_mulVec_augParam`, `romDiagGaussianNLL`,
  `romDiagGaussianNLL_eq_sum_olsObjective`, `isMinOn_romDiagGaussianNLL_iff`.
- `\label{RHS_Model}`: `romDriftWithKnown`.
- `\label{Sec_Galerkin_POD}`, `\label{Fig_KSE_bif}`: `l2Inner`, `podLinearMatrix`, `podQuadTensor`,
  `podField`, `podGalerkinRHS`, `podField_energy_eq_sum_sq`, `podLinearMatrix_isSymm`,
  `podQuadTensor_energy_conservation`, `podGalerkinRHS_energy_balance`.
- `\label{Sec_DA_results}`, `\label{Eq_EnKBF}`: `ensembleMean`, `ensembleSampleCov`,
  `ensembleCrossCov`, `enkbfGain`, `enkbfDrift`, `ensembleSampleCov_isSymm`,
  `ensembleSampleCov_posSemidef`, `enkbfGain_const`, `enkbfDrift_const`,
  `ensembleCrossCov_affine`, `enkbfGain_affine`, `enkbfGainPaperWritten`,
  `enkbfGainPaperWritten_fails_linear_gaussian`.

## Formalization Notes

In Equation `EnKBF_Variance` (`Sec_DA_results`), the manuscript writes the EnKBF gain using the
unobserved drift $g_2$ and unobserved noise covariance $C = \sigma_{22}\sigma_{22}^{\mathsf{T}}$,
producing an $(n-r)\times(n-r)$ matrix that cannot multiply the $r$-dimensional observation
innovation $g_1 - \dot{y}_{\mathrm{obs}} + \sigma_{11}\dot{W}_{1,i}$ in `Eq_EnKBF` whenever
$n - r \neq r$ (in particular $17 \neq 3$ in the paper's KSE experiment), and fails to recover
the Kalman--Bucy gain even when $n - r = r = 1$. The standard EnKBF gain `enkbfGain` uses
$g_1$ and $\sigma_{11}\sigma_{11}^{\mathsf{T}}$ instead; both the repaired formulation and the
disproof of the printed formula (`enkbfGainPaperWritten`) are formalized below.
-/

@[expose] public section

open scoped Matrix

namespace Dynamics.ROM

/-! ### 1. Sparse ROM Model Matrix, Parameter Estimation, and Diagonal-Noise MLE = OLS -/

section SparseROMParameterEstimation

/-- Index type of all active `(equation, library-feature)` pairs selected by a per-equation
sparsity support `S : Fin n → Finset (Fin M)`. -/
abbrev ActiveTerm {n M : ℕ} (S : Fin n → Finset (Fin M)) : Type :=
  {p : Fin n × Fin M // p.2 ∈ S p.1}

/-- The total number of active parameters `s = Fintype.card (ActiveTerm S)` equals the sum of
active term counts across all `n` equations. -/
theorem card_activeTerm_eq_sum {n M : ℕ} (S : Fin n → Finset (Fin M)) :
    Fintype.card (ActiveTerm S) = ∑ i : Fin n, (S i).card := by
  have heq : ActiveTerm S ≃ Σ i : Fin n, {m : Fin M // m ∈ S i} :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun q ↦ ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Fintype.card_coe (S i)

/-- The `n × s` sparse ROM design matrix $M(a)$ whose `(i, (j, m))` entry equals $f_m(a)$ if
`j = i` and `0` otherwise. -/
def romDesignMatrix {n M : ℕ} (S : Fin n → Finset (Fin M))
    (f : Fin M → (Fin n → ℝ) → ℝ) (a : Fin n → ℝ) :
    Matrix (Fin n) (ActiveTerm S) ℝ :=
  fun i p ↦ if p.1.1 = i then f p.1.2 a else 0

lemma romDesignMatrix_def {n M : ℕ} (S : Fin n → Finset (Fin M))
    (f : Fin M → (Fin n → ℝ) → ℝ) (a : Fin n → ℝ) :
    romDesignMatrix S f a = fun i p ↦ if p.1.1 = i then f p.1.2 a else 0 := rfl

@[simp, grind =]
lemma romDesignMatrix_apply {n M : ℕ} (S : Fin n → Finset (Fin M))
    (f : Fin M → (Fin n → ℝ) → ℝ) (a : Fin n → ℝ) (i : Fin n) (p : ActiveTerm S) :
    romDesignMatrix S f a i p = if p.1.1 = i then f p.1.2 a else 0 := rfl

/-- Row-wise evaluation of the sparse ROM drift $M(a)\Theta$: the `i`-th coordinate sums only over
the active feature indices `m ∈ S i`. -/
theorem romDesignMatrix_mulVec_apply {n M : ℕ} (S : Fin n → Finset (Fin M))
    (f : Fin M → (Fin n → ℝ) → ℝ) (a : Fin n → ℝ) (Θ : ActiveTerm S → ℝ) (i : Fin n) :
    (romDesignMatrix S f a *ᵥ Θ) i = ∑ m : S i, Θ ⟨(i, m.1), m.2⟩ * f m.1 a := by
  rw [Matrix.mulVec, dotProduct]
  have hsum :
      (∑ p : ActiveTerm S, romDesignMatrix S f a i p * Θ p) =
        ∑ p ∈ Finset.univ.filter (fun p : ActiveTerm S ↦ p.1.1 = i), f p.1.2 a * Θ p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : p.1.1 = i <;> simp [h]
  rw [hsum]
  refine Finset.sum_bij (fun p hp ↦ ⟨p.1.2, ?_⟩) ?_ ?_ ?_ ?_
  · have hpi : p.1.1 = i := (Finset.mem_filter.mp hp).2
    simpa [hpi] using p.2
  · intro _ _
    exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ heq
    have h₁ : p₁.1.1 = i := (Finset.mem_filter.mp hp₁).2
    have h₂ : p₂.1.1 = i := (Finset.mem_filter.mp hp₂).2
    have hm : p₁.1.2 = p₂.1.2 := congrArg Subtype.val heq
    apply Subtype.ext
    exact Prod.ext (h₁.trans h₂.symm) hm
  · intro m _
    refine ⟨⟨(i, m.1), m.2⟩, ?_, rfl⟩
    simp
  · intro p hp
    have hpi : p.1.1 = i := (Finset.mem_filter.mp hp).2
    have hp_eq : p = ⟨(i, p.1.2), by simpa [hpi] using p.2⟩ :=
      Subtype.ext (Prod.ext hpi rfl)
    conv_lhs => rw [hp_eq]
    exact mul_comm _ _

/-- Constant-forcing augmentation $[M(a)\;\; I_n] \in \mathbb{R}^{n \times (s + n)}$ appending the
`n × n` identity matrix to the right of `romDesignMatrix S f a`. -/
def augDesignMatrix {n M : ℕ} (S : Fin n → Finset (Fin M))
    (f : Fin M → (Fin n → ℝ) → ℝ) (a : Fin n → ℝ) :
    Matrix (Fin n) (ActiveTerm S ⊕ Fin n) ℝ :=
  Matrix.fromCols (romDesignMatrix S f a) 1

lemma augDesignMatrix_def {n M : ℕ} (S : Fin n → Finset (Fin M))
    (f : Fin M → (Fin n → ℝ) → ℝ) (a : Fin n → ℝ) :
    augDesignMatrix S f a = Matrix.fromCols (romDesignMatrix S f a) 1 := rfl

/-- Augmented parameter vector $[\Theta; b] \in \mathbb{R}^{s + n}$ combining sparse library
coefficients `Θ` with a constant forcing vector `b`. -/
def augParam {n M : ℕ} {S : Fin n → Finset (Fin M)}
    (Θ : ActiveTerm S → ℝ) (b : Fin n → ℝ) : ActiveTerm S ⊕ Fin n → ℝ :=
  Sum.elim Θ b

lemma augParam_def {n M : ℕ} {S : Fin n → Finset (Fin M)}
    (Θ : ActiveTerm S → ℝ) (b : Fin n → ℝ) :
    augParam Θ b = Sum.elim Θ b := rfl

/-- Constant-forcing identity: augmenting $M(a)$ with $I_n$ and $\Theta$ with $b$ adds the
constant forcing vector $b$ to the ROM drift $M(a)\Theta$. -/
theorem augDesignMatrix_mulVec_augParam {n M : ℕ} (S : Fin n → Finset (Fin M))
    (f : Fin M → (Fin n → ℝ) → ℝ) (a : Fin n → ℝ)
    (Θ : ActiveTerm S → ℝ) (b : Fin n → ℝ) :
    augDesignMatrix S f a *ᵥ augParam Θ b = romDesignMatrix S f a *ᵥ Θ + b := by
  ext i
  simp [augDesignMatrix_def, augParam_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.one_apply]

/-- ROM drift extended with a known parameter-free vector field component $Q(a)$:
$\Phi(a) = M(a)\Theta + Q(a)$. -/
def romDriftWithKnown {n M : ℕ} (S : Fin n → Finset (Fin M))
    (f : Fin M → (Fin n → ℝ) → ℝ) (Q : (Fin n → ℝ) → (Fin n → ℝ))
    (a : Fin n → ℝ) (Θ : ActiveTerm S → ℝ) : Fin n → ℝ :=
  romDesignMatrix S f a *ᵥ Θ + Q a

lemma romDriftWithKnown_def {n M : ℕ} (S : Fin n → Finset (Fin M))
    (f : Fin M → (Fin n → ℝ) → ℝ) (Q : (Fin n → ℝ) → (Fin n → ℝ))
    (a : Fin n → ℝ) (Θ : ActiveTerm S → ℝ) :
    romDriftWithKnown S f Q a Θ = romDesignMatrix S f a *ᵥ Θ + Q a := rfl

@[simp, grind =]
lemma romDriftWithKnown_apply {n M : ℕ} (S : Fin n → Finset (Fin M))
    (f : Fin M → (Fin n → ℝ) → ℝ) (Q : (Fin n → ℝ) → (Fin n → ℝ))
    (a : Fin n → ℝ) (Θ : ActiveTerm S → ℝ) (i : Fin n) :
    romDriftWithKnown S f Q a Θ i = (romDesignMatrix S f a *ᵥ Θ) i + Q a i := rfl

/-- Quadratic term of the Gaussian negative log-likelihood for training snapshots `(a, adot)` under
diagonal noise standard deviations `d : Fin n → ℝ`. -/
noncomputable def romDiagGaussianNLL {n M N_t : ℕ} (S : Fin n → Finset (Fin M))
    (f : Fin M → (Fin n → ℝ) → ℝ) (a : Fin N_t → (Fin n → ℝ))
    (adot : Fin N_t → (Fin n → ℝ)) (d : Fin n → ℝ) (Θ : ActiveTerm S → ℝ) : ℝ :=
  ∑ t : Fin N_t, ∑ i : Fin n,
    (d i ^ 2)⁻¹ * (adot t i - (romDesignMatrix S f (a t) *ᵥ Θ) i) ^ 2

lemma romDiagGaussianNLL_def {n M N_t : ℕ} (S : Fin n → Finset (Fin M))
    (f : Fin M → (Fin n → ℝ) → ℝ) (a : Fin N_t → (Fin n → ℝ))
    (adot : Fin N_t → (Fin n → ℝ)) (d : Fin n → ℝ) (Θ : ActiveTerm S → ℝ) :
    romDiagGaussianNLL S f a adot d Θ =
      ∑ t : Fin N_t, ∑ i : Fin n,
        (d i ^ 2)⁻¹ * (adot t i - (romDesignMatrix S f (a t) *ᵥ Θ) i) ^ 2 := rfl

/-- The diagonal-noise Gaussian negative log-likelihood objective is nonnegative. -/
theorem romDiagGaussianNLL_nonneg {n M N_t : ℕ} (S : Fin n → Finset (Fin M))
    (f : Fin M → (Fin n → ℝ) → ℝ) (a : Fin N_t → (Fin n → ℝ))
    (adot : Fin N_t → (Fin n → ℝ)) (d : Fin n → ℝ) (Θ : ActiveTerm S → ℝ) :
    0 ≤ romDiagGaussianNLL S f a adot d Θ := by
  refine Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
  positivity

/-- Per-equation OLS design matrix for equation `i` across `N_t` training snapshots, with columns
indexed by the active terms `S i`. -/
def rowDesignMatrix {n M N_t : ℕ} (S : Fin n → Finset (Fin M))
    (f : Fin M → (Fin n → ℝ) → ℝ) (a : Fin N_t → (Fin n → ℝ)) (i : Fin n) :
    Matrix (Fin N_t) (S i) ℝ :=
  fun t m ↦ f m.1 (a t)

lemma rowDesignMatrix_def {n M N_t : ℕ} (S : Fin n → Finset (Fin M))
    (f : Fin M → (Fin n → ℝ) → ℝ) (a : Fin N_t → (Fin n → ℝ)) (i : Fin n) :
    rowDesignMatrix S f a i = fun t m ↦ f m.1 (a t) := rfl

@[simp, grind =]
lemma rowDesignMatrix_apply {n M N_t : ℕ} (S : Fin n → Finset (Fin M))
    (f : Fin M → (Fin n → ℝ) → ℝ) (a : Fin N_t → (Fin n → ℝ)) (i : Fin n)
    (t : Fin N_t) (m : S i) :
    rowDesignMatrix S f a i t m = f m.1 (a t) := rfl

/-- Per-equation training response vector `(adot 0 i, ..., adot (N_t - 1) i)`. -/
def rowResponse {n N_t : ℕ} (adot : Fin N_t → (Fin n → ℝ)) (i : Fin n) : Fin N_t → ℝ :=
  fun t ↦ adot t i

lemma rowResponse_def {n N_t : ℕ} (adot : Fin N_t → (Fin n → ℝ)) (i : Fin n) :
    rowResponse adot i = fun t ↦ adot t i := rfl

@[simp, grind =]
lemma rowResponse_apply {n N_t : ℕ} (adot : Fin N_t → (Fin n → ℝ)) (i : Fin n) (t : Fin N_t) :
    rowResponse adot i t = adot t i := rfl

/-- Agreement between the per-equation design matrix product and the `i`-th coordinate of the
coupled sparse ROM drift `romDesignMatrix S f (a t) *ᵥ Θ`. -/
theorem rowDesignMatrix_mulVec_apply {n M N_t : ℕ} (S : Fin n → Finset (Fin M))
    (f : Fin M → (Fin n → ℝ) → ℝ) (a : Fin N_t → (Fin n → ℝ))
    (Θ : ActiveTerm S → ℝ) (i : Fin n) (t : Fin N_t) :
    (rowDesignMatrix S f a i *ᵥ fun m ↦ Θ ⟨(i, m.1), m.2⟩) t =
      (romDesignMatrix S f (a t) *ᵥ Θ) i := by
  rw [romDesignMatrix_mulVec_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact mul_comm _ _

/-- Exact row decoupling: the diagonal-noise Gaussian negative log-likelihood separates into a
weighted sum of independent per-equation unweighted OLS objectives. -/
theorem romDiagGaussianNLL_eq_sum_olsObjective {n M N_t : ℕ}
    (S : Fin n → Finset (Fin M)) (f : Fin M → (Fin n → ℝ) → ℝ)
    (a : Fin N_t → (Fin n → ℝ)) (adot : Fin N_t → (Fin n → ℝ))
    (d : Fin n → ℝ) (Θ : ActiveTerm S → ℝ) :
    romDiagGaussianNLL S f a adot d Θ =
      ∑ i : Fin n, (d i ^ 2)⁻¹ *
        ProbabilityTheory.olsObjective (rowDesignMatrix S f a i) (rowResponse adot i)
          (fun m ↦ Θ ⟨(i, m.1), m.2⟩) := by
  rw [romDiagGaussianNLL_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ProbabilityTheory.olsObjective_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [rowResponse_apply, rowDesignMatrix_mulVec_apply]

/-- Diagonal-noise Gaussian MLE equals row-wise unweighted OLS: when every diagonal noise entry
`d i` is nonzero and every per-equation design matrix `rowDesignMatrix S f a i` has full column
rank, `Θ` is a global minimizer of `romDiagGaussianNLL S f a adot d` on `Set.univ` if and only if
each row block equals `ProbabilityTheory.multipleOlsEstimate`. -/
theorem isMinOn_romDiagGaussianNLL_iff {n M N_t : ℕ}
    (S : Fin n → Finset (Fin M)) (f : Fin M → (Fin n → ℝ) → ℝ)
    (a : Fin N_t → (Fin n → ℝ)) (adot : Fin N_t → (Fin n → ℝ))
    (d : Fin n → ℝ) (hd : ∀ i : Fin n, d i ≠ 0)
    (hfull : ∀ i : Fin n, Function.Injective (rowDesignMatrix S f a i).mulVec)
    (Θ : ActiveTerm S → ℝ) :
    IsMinOn (romDiagGaussianNLL S f a adot d) Set.univ Θ ↔
      ∀ (i : Fin n) (m : S i),
        Θ ⟨(i, m.1), m.2⟩ =
          ProbabilityTheory.multipleOlsEstimate (rowDesignMatrix S f a i)
            (rowResponse adot i) m := by
  have hunit : ∀ i : Fin n, IsUnit (ProbabilityTheory.gramMatrix (rowDesignMatrix S f a i)).det :=
    fun i ↦ (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective _).mpr (hfull i)
  have hpos : ∀ i : Fin n, 0 < (d i ^ 2)⁻¹ :=
    fun i ↦ inv_pos.mpr (sq_pos_of_ne_zero (hd i))
  let Θhat : ActiveTerm S → ℝ := fun p ↦
    ProbabilityTheory.multipleOlsEstimate (rowDesignMatrix S f a p.1.1)
      (rowResponse adot p.1.1) ⟨p.1.2, p.2⟩
  refine ⟨fun hmin i m ↦ ?_, fun hΘ Θ' _ ↦ ?_⟩
  · have hle_total : romDiagGaussianNLL S f a adot d Θ ≤ romDiagGaussianNLL S f a adot d Θhat :=
      hmin (Set.mem_univ Θhat)
    have hterm_le : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        (d j ^ 2)⁻¹ *
            ProbabilityTheory.olsObjective (rowDesignMatrix S f a j) (rowResponse adot j)
              (fun k ↦ Θhat ⟨(j, k.1), k.2⟩) ≤
          (d j ^ 2)⁻¹ *
            ProbabilityTheory.olsObjective (rowDesignMatrix S f a j) (rowResponse adot j)
              (fun k ↦ Θ ⟨(j, k.1), k.2⟩) := fun j _ ↦
      mul_le_mul_of_nonneg_left
        (ProbabilityTheory.olsObjective_multipleOlsEstimate_le (hunit j) (rowResponse adot j) _)
        (hpos j).le
    have hge_total : romDiagGaussianNLL S f a adot d Θhat ≤ romDiagGaussianNLL S f a adot d Θ := by
      rw [romDiagGaussianNLL_eq_sum_olsObjective, romDiagGaussianNLL_eq_sum_olsObjective]
      exact Finset.sum_le_sum hterm_le
    have heq_total : romDiagGaussianNLL S f a adot d Θhat = romDiagGaussianNLL S f a adot d Θ :=
      le_antisymm hge_total hle_total
    rw [romDiagGaussianNLL_eq_sum_olsObjective, romDiagGaussianNLL_eq_sum_olsObjective] at heq_total
    have heq_i := (Finset.sum_eq_sum_iff_of_le hterm_le).mp heq_total i (Finset.mem_univ i)
    have hols_eq :
        ProbabilityTheory.olsObjective (rowDesignMatrix S f a i) (rowResponse adot i)
            (fun k ↦ Θ ⟨(i, k.1), k.2⟩) =
          ProbabilityTheory.olsObjective (rowDesignMatrix S f a i) (rowResponse adot i)
            (ProbabilityTheory.multipleOlsEstimate
              (rowDesignMatrix S f a i) (rowResponse adot i)) :=
      (mul_left_cancel₀ (hpos i).ne' heq_i).symm
    have hmin_i : IsMinOn
        (ProbabilityTheory.olsObjective (rowDesignMatrix S f a i) (rowResponse adot i))
        Set.univ (fun k ↦ Θ ⟨(i, k.1), k.2⟩) := by
      intro β _
      change ProbabilityTheory.olsObjective (rowDesignMatrix S f a i) (rowResponse adot i)
          (fun k ↦ Θ ⟨(i, k.1), k.2⟩) ≤
        ProbabilityTheory.olsObjective (rowDesignMatrix S f a i) (rowResponse adot i) β
      rw [hols_eq]
      exact ProbabilityTheory.olsObjective_multipleOlsEstimate_le (hunit i) (rowResponse adot i) β
    have hfun_eq : (fun k : S i ↦ Θ ⟨(i, k.1), k.2⟩) =
        ProbabilityTheory.multipleOlsEstimate (rowDesignMatrix S f a i) (rowResponse adot i) :=
      (ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate (hunit i)
        (rowResponse adot i) _).mp hmin_i
    exact congrFun hfun_eq m
  · change romDiagGaussianNLL S f a adot d Θ ≤ romDiagGaussianNLL S f a adot d Θ'
    rw [romDiagGaussianNLL_eq_sum_olsObjective, romDiagGaussianNLL_eq_sum_olsObjective]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow : (fun m : S i ↦ Θ ⟨(i, m.1), m.2⟩) =
        ProbabilityTheory.multipleOlsEstimate (rowDesignMatrix S f a i) (rowResponse adot i) :=
      funext (hΘ i)
    rw [hrow]
    exact mul_le_mul_of_nonneg_left
      (ProbabilityTheory.olsObjective_multipleOlsEstimate_le (hunit i) (rowResponse adot i) _)
      (hpos i).le

/-- Independence of the diagonal-noise Gaussian MLE from the nonzero diagonal noise entries:
any two strictly nonzero diagonal noise vectors `d₁, d₂` yield the exact same global minimizer. -/
theorem isMinOn_romDiagGaussianNLL_iff_of_diag_noise {n M N_t : ℕ}
    (S : Fin n → Finset (Fin M)) (f : Fin M → (Fin n → ℝ) → ℝ)
    (a : Fin N_t → (Fin n → ℝ)) (adot : Fin N_t → (Fin n → ℝ))
    (d₁ d₂ : Fin n → ℝ) (hd₁ : ∀ i : Fin n, d₁ i ≠ 0) (hd₂ : ∀ i : Fin n, d₂ i ≠ 0)
    (hfull : ∀ i : Fin n, Function.Injective (rowDesignMatrix S f a i).mulVec)
    (Θ : ActiveTerm S → ℝ) :
    IsMinOn (romDiagGaussianNLL S f a adot d₁) Set.univ Θ ↔
      IsMinOn (romDiagGaussianNLL S f a adot d₂) Set.univ Θ := by
  rw [isMinOn_romDiagGaussianNLL_iff S f a adot d₁ hd₁ hfull,
    isMinOn_romDiagGaussianNLL_iff S f a adot d₂ hd₂ hfull]

end SparseROMParameterEstimation

/-! ### 2. POD-Galerkin Projection of the 1D Kuramoto--Sivashinsky Equation -/

section PODGalerkinKSE

/-- Spatial $L^2([0, L])$ inner product $\langle f, g \rangle = \int_0^L f(x)\,g(x)\,dx$. -/
noncomputable def l2Inner (L : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, f x * g x

lemma l2Inner_def (L : ℝ) (f g : ℝ → ℝ) :
    l2Inner L f g = ∫ x in (0 : ℝ)..L, f x * g x := rfl

/-- Symmetry of the $L^2([0, L])$ inner product. -/
theorem l2Inner_comm (L : ℝ) (f g : ℝ → ℝ) :
    l2Inner L f g = l2Inner L g f := by
  simp only [l2Inner_def, mul_comm]

/-- POD-Galerkin linear operator matrix $A_{nj} = \langle \mathcal{A}\varphi_j, \varphi_n \rangle$
for the 1D KSE operator $\mathcal{A} = -\nu \partial_{xxxx} - D \partial_{xx}$ on $[0, L]$. -/
noncomputable def podLinearMatrix {N : ℕ} (ν D L : ℝ) (φ : Fin N → (ℝ → ℝ)) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun n j ↦ ∫ x in (0 : ℝ)..L, (-ν * deriv^[4] (φ j) x - D * deriv^[2] (φ j) x) * φ n x

lemma podLinearMatrix_def {N : ℕ} (ν D L : ℝ) (φ : Fin N → (ℝ → ℝ)) :
    podLinearMatrix ν D L φ =
      fun n j ↦ ∫ x in (0 : ℝ)..L, (-ν * deriv^[4] (φ j) x - D * deriv^[2] (φ j) x) * φ n x :=
  rfl

@[simp, grind =]
lemma podLinearMatrix_apply {N : ℕ} (ν D L : ℝ) (φ : Fin N → (ℝ → ℝ)) (n j : Fin N) :
    podLinearMatrix ν D L φ n j =
      ∫ x in (0 : ℝ)..L, (-ν * deriv^[4] (φ j) x - D * deriv^[2] (φ j) x) * φ n x :=
  rfl

/-- POD-Galerkin quadratic interaction tensor
$B_{ij}^n = \langle -\gamma \varphi_i \varphi_j', \varphi_n \rangle$ on $[0, L]$. -/
noncomputable def podQuadTensor {N : ℕ} (γ L : ℝ) (φ : Fin N → (ℝ → ℝ)) (n i j : Fin N) : ℝ :=
  ∫ x in (0 : ℝ)..L, (-γ * φ i x * deriv (φ j) x) * φ n x

lemma podQuadTensor_def {N : ℕ} (γ L : ℝ) (φ : Fin N → (ℝ → ℝ)) (n i j : Fin N) :
    podQuadTensor γ L φ n i j = ∫ x in (0 : ℝ)..L, (-γ * φ i x * deriv (φ j) x) * φ n x := rfl

/-- Reconstructed POD-Galerkin spatial field
$u_G^{\mathrm{POD}}(x) = \sum_{n=1}^N a_n \varphi_n(x)$. -/
def podField {N : ℕ} (φ : Fin N → (ℝ → ℝ)) (a : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ n : Fin N, a n * φ n x

lemma podField_def {N : ℕ} (φ : Fin N → (ℝ → ℝ)) (a : Fin N → ℝ) :
    podField φ a = fun x ↦ ∑ n : Fin N, a n * φ n x := rfl

@[simp, grind =]
lemma podField_apply {N : ℕ} (φ : Fin N → (ℝ → ℝ)) (a : Fin N → ℝ) (x : ℝ) :
    podField φ a x = ∑ n : Fin N, a n * φ n x := rfl

/-- Right-hand side of the $N$-dimensional POD-Galerkin ODE system for the 1D KSE:
$\dot{a}_n = \sum_j A_{nj} a_j + \sum_{i,j} B_{ij}^n a_i a_j$. -/
noncomputable def podGalerkinRHS {N : ℕ} (ν D γ L : ℝ) (φ : Fin N → (ℝ → ℝ))
    (a : Fin N → ℝ) (n : Fin N) : ℝ :=
  ∑ j : Fin N, podLinearMatrix ν D L φ n j * a j +
    ∑ i : Fin N, ∑ j : Fin N, podQuadTensor γ L φ n i j * a i * a j

lemma podGalerkinRHS_def {N : ℕ} (ν D γ L : ℝ) (φ : Fin N → (ℝ → ℝ)) (a : Fin N → ℝ) :
    podGalerkinRHS ν D γ L φ a = fun n ↦
      ∑ j : Fin N, podLinearMatrix ν D L φ n j * a j +
        ∑ i : Fin N, ∑ j : Fin N, podQuadTensor γ L φ n i j * a i * a j := rfl

@[simp, grind =]
lemma podGalerkinRHS_apply {N : ℕ} (ν D γ L : ℝ) (φ : Fin N → (ℝ → ℝ))
    (a : Fin N → ℝ) (n : Fin N) :
    podGalerkinRHS ν D γ L φ a n =
      ∑ j : Fin N, podLinearMatrix ν D L φ n j * a j +
        ∑ i : Fin N, ∑ j : Fin N, podQuadTensor γ L φ n i j * a i * a j := rfl

/-- Parseval / kinetic energy identity for the POD-Galerkin field: if the POD basis functions
`φ i` are continuous and $L^2([0, L])$-orthonormal, then the spatial kinetic energy equals the
Euclidean squared norm of the modal amplitudes. -/
theorem podField_energy_eq_sum_sq {N : ℕ} (L : ℝ) (φ : Fin N → (ℝ → ℝ)) (a : Fin N → ℝ)
    (hcont : ∀ i : Fin N, Continuous (φ i))
    (horth : ∀ i j : Fin N, l2Inner L (φ i) (φ j) = if i = j then 1 else 0) :
    ∫ x in (0 : ℝ)..L, (podField φ a x) ^ 2 = ∑ n : Fin N, (a n) ^ 2 := by
  have hsq : ∀ x : ℝ, (podField φ a x) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, (a i * a j) * (φ i x * φ j x) := fun x ↦ by
    rw [podField_apply, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hsq]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · have hinner : ∀ j : Fin N,
          ∫ x in (0 : ℝ)..L, (a i * a j) * (φ i x * φ j x) =
            (a i * a j) * (if i = j then 1 else 0) := fun j ↦ by
        rw [intervalIntegral.integral_const_mul, ← l2Inner_def, horth i j]
      simp_rw [hinner]
      simp [sq]
    · intro j _
      exact ((continuous_const.mul ((hcont i).mul (hcont j))).intervalIntegrable 0 L)
  · intro i _
    have hc : Continuous (fun x ↦ ∑ j : Fin N, (a i * a j) * (φ i x * φ j x)) :=
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul ((hcont i).mul (hcont j))
    exact hc.intervalIntegrable 0 L

private lemma periodic_deriv {L : ℝ} {f : ℝ → ℝ} (hf : Function.Periodic f L) :
    Function.Periodic (deriv f) L := fun x ↦ by
  have hcomp : deriv (fun t ↦ f (t + L)) x = deriv f (x + L) := by
    simpa [Function.comp_def] using (deriv_comp_add_const f L x)
  rw [← hcomp]
  have hfun : (fun t ↦ f (t + L)) = f := funext hf
  rw [hfun]

private lemma periodic_iterate_deriv {L : ℝ} {f : ℝ → ℝ} (hf : Function.Periodic f L) :
    ∀ k : ℕ, Function.Periodic (deriv^[k] f) L
  | 0 => hf
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact periodic_deriv (periodic_iterate_deriv hf k)

private lemma contDiff_deriv_of_succ {k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (k + 1) f) :
    ContDiff ℝ k (deriv f) := by
  exact (contDiff_succ_iff_deriv.mp hf).2.2

private lemma integral_deriv_mul_periodic {L : ℝ} {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hu_per : Function.Periodic u L) (hv_per : Function.Periodic v L) :
    ∫ x in (0 : ℝ)..L, deriv u x * v x = -∫ x in (0 : ℝ)..L, u x * deriv v x := by
  have hu_diff : ∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt u (deriv u x) x :=
    fun x _ ↦ (hu.differentiable one_ne_zero x).hasDerivAt
  have hv_diff : ∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt v (deriv v x) x :=
    fun x _ ↦ (hv.differentiable one_ne_zero x).hasDerivAt
  have hu'_cont : Continuous (deriv u) := (contDiff_deriv_of_succ (k := 0) hu).continuous
  have hv'_cont : Continuous (deriv v) := (contDiff_deriv_of_succ (k := 0) hv).continuous
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_diff hv_diff
    (hu'_cont.intervalIntegrable 0 L) (hv'_cont.intervalIntegrable 0 L)
  have huL : u L = u 0 := by simpa using hu_per 0
  have hvL : v L = v 0 := by simpa using hv_per 0
  rw [huL, hvL, sub_self] at hibp
  linarith

private lemma integral_deriv2_mul_periodic {L : ℝ} {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu_per : Function.Periodic u L) (hv_per : Function.Periodic v L) :
    ∫ x in (0 : ℝ)..L, deriv^[2] u x * v x = ∫ x in (0 : ℝ)..L, deriv^[2] v x * u x := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hu'1 : ContDiff ℝ 1 (deriv u) := contDiff_deriv_of_succ (k := 1) hu
  have hv'1 : ContDiff ℝ 1 (deriv v) := contDiff_deriv_of_succ (k := 1) hv
  have hstep1 : ∫ x in (0 : ℝ)..L, deriv^[2] u x * v x =
      -∫ x in (0 : ℝ)..L, deriv u x * deriv v x := by
    simpa [Function.iterate_succ_apply'] using
      integral_deriv_mul_periodic hu'1 hv1 (periodic_deriv hu_per) hv_per
  have hstep2 : ∫ x in (0 : ℝ)..L, deriv u x * deriv v x =
      -∫ x in (0 : ℝ)..L, u x * deriv^[2] v x := by
    simpa [Function.iterate_succ_apply'] using
      integral_deriv_mul_periodic hu1 hv'1 hu_per (periodic_deriv hv_per)
  rw [hstep1, hstep2, neg_neg]
  simp only [mul_comm]

private lemma integral_deriv4_mul_periodic {L : ℝ} {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v)
    (hu_per : Function.Periodic u L) (hv_per : Function.Periodic v L) :
    ∫ x in (0 : ℝ)..L, deriv^[4] u x * v x = ∫ x in (0 : ℝ)..L, deriv^[4] v x * u x := by
  have hu3 : ContDiff ℝ 3 (deriv u) := contDiff_deriv_of_succ (k := 3) hu
  have hu2 : ContDiff ℝ 2 (deriv^[2] u) := by
    simpa [Function.iterate_succ_apply'] using contDiff_deriv_of_succ (k := 2) hu3
  have hv3 : ContDiff ℝ 3 (deriv v) := contDiff_deriv_of_succ (k := 3) hv
  have hv2 : ContDiff ℝ 2 (deriv^[2] v) := by
    simpa [Function.iterate_succ_apply'] using contDiff_deriv_of_succ (k := 2) hv3
  have hstep1 : ∫ x in (0 : ℝ)..L, deriv^[4] u x * v x =
      ∫ x in (0 : ℝ)..L, deriv^[2] v x * deriv^[2] u x := by
    have h4 : deriv^[4] u = deriv^[2] (deriv^[2] u) := rfl
    rw [h4]
    exact integral_deriv2_mul_periodic hu2 (hv.of_le (by norm_num))
      (periodic_iterate_deriv hu_per 2) hv_per
  have hstep2 : ∫ x in (0 : ℝ)..L, deriv^[2] v x * deriv^[2] u x =
      ∫ x in (0 : ℝ)..L, deriv^[4] v x * u x := by
    have h4 : deriv^[4] v = deriv^[2] (deriv^[2] v) := rfl
    rw [h4]
    simpa [mul_comm] using
      (integral_deriv2_mul_periodic hv2 (hu.of_le (by norm_num))
        (periodic_iterate_deriv hv_per 2) hu_per).symm
  exact hstep1.trans hstep2

/-- Symmetry of the POD-Galerkin linear operator matrix `A` for the 1D KSE: when every POD mode
`φ i` is $C^4$ and $L$-periodic, `A n j = A j n` by iterated integration by parts. -/
theorem podLinearMatrix_isSymm {N : ℕ} (ν D L : ℝ) (φ : Fin N → (ℝ → ℝ))
    (hdiff : ∀ i : Fin N, ContDiff ℝ 4 (φ i))
    (hper : ∀ i : Fin N, Function.Periodic (φ i) L) :
    (podLinearMatrix ν D L φ).IsSymm := by
  ext n j
  simp only [Matrix.transpose_apply, podLinearMatrix_apply]
  have hsplit : ∀ a b : Fin N,
      (∫ x in (0 : ℝ)..L, (-ν * deriv^[4] (φ a) x - D * deriv^[2] (φ a) x) * φ b x) =
        (-ν) * (∫ x in (0 : ℝ)..L, deriv^[4] (φ a) x * φ b x) -
          D * (∫ x in (0 : ℝ)..L, deriv^[2] (φ a) x * φ b x) := fun a b ↦ by
    have ha3 : ContDiff ℝ 3 (deriv (φ a)) := contDiff_deriv_of_succ (k := 3) (hdiff a)
    have ha2 : ContDiff ℝ 2 (deriv^[2] (φ a)) := by
      simpa [Function.iterate_succ_apply'] using contDiff_deriv_of_succ (k := 2) ha3
    have ha1 : ContDiff ℝ 1 (deriv^[3] (φ a)) := by
      simpa [Function.iterate_succ_apply'] using contDiff_deriv_of_succ (k := 1) ha2
    have ha0 : ContDiff ℝ 0 (deriv^[4] (φ a)) := by
      simpa [Function.iterate_succ_apply'] using contDiff_deriv_of_succ (k := 0) ha1
    have hc4 : Continuous (fun x ↦ (-ν) * (deriv^[4] (φ a) x * φ b x)) :=
      continuous_const.mul (ha0.continuous.mul (hdiff b).continuous)
    have hc2 : Continuous (fun x ↦ D * (deriv^[2] (φ a) x * φ b x)) :=
      continuous_const.mul (ha2.continuous.mul (hdiff b).continuous)
    have hrew : ∀ x : ℝ,
        (-ν * deriv^[4] (φ a) x - D * deriv^[2] (φ a) x) * φ b x =
          (-ν) * (deriv^[4] (φ a) x * φ b x) - D * (deriv^[2] (φ a) x * φ b x) := fun x ↦ by
      ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_sub (hc4.intervalIntegrable 0 L) (hc2.intervalIntegrable 0 L),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit n j, hsplit j n,
    integral_deriv4_mul_periodic (hdiff n) (hdiff j) (hper n) (hper j),
    integral_deriv2_mul_periodic ((hdiff n).of_le (by norm_num)) ((hdiff j).of_le (by norm_num))
      (hper n) (hper j)]

/-- Exact quadratic energy conservation of the POD-Galerkin advection nonlinearity: for $C^1$
$L$-periodic POD modes, the cubic contraction $\sum_{n,i,j} B_{ij}^n a_i a_j a_n$ vanishes
identically because $\int_0^L (-\gamma u_G u_G') u_G\,dx = -\frac{\gamma}{3}[u_G^3]_0^L = 0$. -/
theorem podQuadTensor_energy_conservation {N : ℕ} (γ L : ℝ) (φ : Fin N → (ℝ → ℝ))
    (a : Fin N → ℝ) (hdiff : ∀ i : Fin N, ContDiff ℝ 1 (φ i))
    (hper : ∀ i : Fin N, Function.Periodic (φ i) L) :
    ∑ n : Fin N, a n * (∑ i : Fin N, ∑ j : Fin N, podQuadTensor γ L φ n i j * a i * a j) = 0 := by
  let u : ℝ → ℝ := podField φ a
  have hφ_cont : ∀ i : Fin N, Continuous (φ i) := fun i ↦ (hdiff i).continuous
  have hφ'_cont : ∀ i : Fin N, Continuous (deriv (φ i)) :=
    fun i ↦ (contDiff_deriv_of_succ (k := 0) (hdiff i)).continuous
  have hu_diff : ∀ x : ℝ, HasDerivAt u (∑ j : Fin N, a j * deriv (φ j) x) x := fun x ↦ by
    have hsum : HasDerivAt (fun t ↦ ∑ j : Fin N, a j * φ j t)
        (∑ j : Fin N, a j * deriv (φ j) x) x := by
      simpa using HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        ((hdiff j).differentiable one_ne_zero x).hasDerivAt.const_mul (a j)
    exact hsum
  have hu_deriv : ∀ x : ℝ, deriv u x = ∑ j : Fin N, a j * deriv (φ j) x :=
    fun x ↦ (hu_diff x).deriv
  have hu_per : Function.Periodic u L := fun x ↦ by
    simp only [u, podField_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hper n x]
  have hint_eq :
      (∑ n : Fin N, a n * (∑ i : Fin N, ∑ j : Fin N, podQuadTensor γ L φ n i j * a i * a j)) =
        ∫ x in (0 : ℝ)..L, (-γ) * (u x ^ 2 * deriv u x) := by
    have hterm : ∀ n i j : Fin N,
        a n * (podQuadTensor γ L φ n i j * a i * a j) =
          ∫ x in (0 : ℝ)..L,
            (-γ) * ((a n * φ n x) * ((a i * φ i x) * (a j * deriv (φ j) x))) := fun n i j ↦ by
      rw [podQuadTensor_def,
        show a n * ((∫ x in (0 : ℝ)..L, (-γ * φ i x * deriv (φ j) x) * φ n x) * a i * a j) =
          (a n * a i * a j) * (∫ x in (0 : ℝ)..L, (-γ * φ i x * deriv (φ j) x) * φ n x) by ring,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring
    have hpush :
        (∑ n : Fin N, a n * (∑ i : Fin N, ∑ j : Fin N, podQuadTensor γ L φ n i j * a i * a j)) =
          ∑ n : Fin N, ∑ i : Fin N, ∑ j : Fin N,
            ∫ x in (0 : ℝ)..L,
              (-γ) * ((a n * φ n x) * ((a i * φ i x) * (a j * deriv (φ j) x))) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ hterm n i j
    rw [hpush]
    have hcont_term : ∀ n i j : Fin N,
        Continuous (fun x ↦ (-γ) * ((a n * φ n x) * ((a i * φ i x) * (a j * deriv (φ j) x)))) :=
      fun n i j ↦ continuous_const.mul
        ((continuous_const.mul (hφ_cont n)).mul
          ((continuous_const.mul (hφ_cont i)).mul (continuous_const.mul (hφ'_cont j))))
    have hsum3 : ∀ n i : Fin N,
        (∑ j : Fin N,
            ∫ x in (0 : ℝ)..L,
              (-γ) * ((a n * φ n x) * ((a i * φ i x) * (a j * deriv (φ j) x)))) =
          ∫ x in (0 : ℝ)..L,
            ∑ j : Fin N, (-γ) * ((a n * φ n x) * ((a i * φ i x) * (a j * deriv (φ j) x))) :=
      fun n i ↦ (intervalIntegral.integral_finsetSum fun j _ ↦
        (hcont_term n i j).intervalIntegrable 0 L).symm
    have hsum2 : ∀ n : Fin N,
        (∑ i : Fin N,
            ∫ x in (0 : ℝ)..L,
              ∑ j : Fin N, (-γ) * ((a n * φ n x) * ((a i * φ i x) * (a j * deriv (φ j) x)))) =
          ∫ x in (0 : ℝ)..L,
            ∑ i : Fin N, ∑ j : Fin N,
              (-γ) * ((a n * φ n x) * ((a i * φ i x) * (a j * deriv (φ j) x))) := fun n ↦
      (intervalIntegral.integral_finsetSum fun i _ ↦
        (continuous_finsetSum Finset.univ fun j _ ↦ hcont_term n i j).intervalIntegrable 0 L).symm
    have hsum1 :
        (∑ n : Fin N,
            ∫ x in (0 : ℝ)..L,
              ∑ i : Fin N, ∑ j : Fin N,
                (-γ) * ((a n * φ n x) * ((a i * φ i x) * (a j * deriv (φ j) x)))) =
          ∫ x in (0 : ℝ)..L,
            ∑ n : Fin N, ∑ i : Fin N, ∑ j : Fin N,
              (-γ) * ((a n * φ n x) * ((a i * φ i x) * (a j * deriv (φ j) x))) :=
      (intervalIntegral.integral_finsetSum fun n _ ↦
        (continuous_finsetSum Finset.univ fun i _ ↦
          continuous_finsetSum Finset.univ fun j _ ↦ hcont_term n i j).intervalIntegrable 0 L).symm
    simp_rw [hsum3, hsum2]
    rw [hsum1]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hfactor :
        (∑ n : Fin N, ∑ i : Fin N, ∑ j : Fin N,
            (-γ) * ((a n * φ n x) * ((a i * φ i x) * (a j * deriv (φ j) x)))) =
          (-γ) * ((∑ n : Fin N, a n * φ n x) *
            ((∑ i : Fin N, a i * φ i x) * (∑ j : Fin N, a j * deriv (φ j) x))) := by
      symm
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show (-γ) * (a n * φ n x * ((∑ i : Fin N, a i * φ i x) *
            ∑ j : Fin N, a j * deriv (φ j) x)) =
          (-γ) * ((a n * φ n x) * ((∑ i : Fin N, a i * φ i x) *
            ∑ j : Fin N, a j * deriv (φ j) x)) by ring]
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [hfactor, hu_deriv x]
    simp only [u, podField_apply, sq]
    ring
  rw [hint_eq]
  have hF_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun t ↦ (-γ / 3) * u t ^ 3) ((-γ) * (u x ^ 2 * deriv u x)) x := fun x _ ↦ by
    have hpow : HasDerivAt (fun t ↦ u t ^ 3) ((3 : ℕ) * u x ^ (3 - 1) * deriv u x) x := by
      have hux : HasDerivAt u (deriv u x) x := by
        rw [hu_deriv x]
        exact hu_diff x
      exact hux.pow 3
    have hmul := hpow.const_mul (-γ / 3)
    convert hmul using 1
    push_cast
    ring
  have hint_cont : Continuous (fun x ↦ (-γ) * (u x ^ 2 * deriv u x)) := by
    have hu_cont : Continuous u :=
      continuous_finsetSum Finset.univ fun n _ ↦ continuous_const.mul (hφ_cont n)
    have hu'_cont : Continuous (deriv u) := by
      have : deriv u = fun x ↦ ∑ j : Fin N, a j * deriv (φ j) x := funext hu_deriv
      rw [this]
      exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (hφ'_cont j)
    exact continuous_const.mul ((hu_cont.pow 2).mul hu'_cont)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint_cont.intervalIntegrable 0 L)]
  have huL : u L = u 0 := by simpa using hu_per 0
  rw [huL, sub_self]

/-- Energy balance of the POD-Galerkin KSE vector field: because the quadratic advection term
conserves energy identically, the modal energy inner product `∑ n, a n * podGalerkinRHS ... a n`
reduces purely to the linear quadratic form `a ⬝ᵥ (podLinearMatrix ν D L φ *ᵥ a)`. -/
theorem podGalerkinRHS_energy_balance {N : ℕ} (ν D γ L : ℝ) (φ : Fin N → (ℝ → ℝ))
    (a : Fin N → ℝ) (hdiff : ∀ i : Fin N, ContDiff ℝ 1 (φ i))
    (hper : ∀ i : Fin N, Function.Periodic (φ i) L) :
    ∑ n : Fin N, a n * podGalerkinRHS ν D γ L φ a n =
      a ⬝ᵥ (podLinearMatrix ν D L φ *ᵥ a) := by
  simp_rw [podGalerkinRHS_apply, mul_add, Finset.sum_add_distrib]
  rw [podQuadTensor_energy_conservation γ L φ a hdiff hper, add_zero]
  simp [dotProduct, Matrix.mulVec]

end PODGalerkinKSE

/-! ### 3. Ensemble Kalman--Bucy Filter (EnKBF) and Errata Disproof -/

section EnKBF

/-- Sample mean $\overline{Z} = \frac{1}{p} \sum_{\ell=1}^p z_\ell$ of a `p`-member ensemble
`Z : Fin p → (Fin m → ℝ)`. -/
noncomputable def ensembleMean {p m : ℕ} (Z : Fin p → (Fin m → ℝ)) : Fin m → ℝ :=
  (p : ℝ)⁻¹ • ∑ ℓ : Fin p, Z ℓ

lemma ensembleMean_def {p m : ℕ} (Z : Fin p → (Fin m → ℝ)) :
    ensembleMean Z = (p : ℝ)⁻¹ • ∑ ℓ : Fin p, Z ℓ := rfl

@[simp, grind =]
lemma ensembleMean_apply {p m : ℕ} (Z : Fin p → (Fin m → ℝ)) (j : Fin m) :
    ensembleMean Z j = (p : ℝ)⁻¹ * ∑ ℓ : Fin p, Z ℓ j := by
  simp [ensembleMean_def, Finset.sum_apply]

/-- Unbiased sample covariance matrix
`P_{zz} = (p - 1)⁻¹ ∑ (z_ℓ - Zbar)(z_ℓ - Zbar)ᵀ` of a `p`-member ensemble `Z`. -/
noncomputable def ensembleSampleCov {p m : ℕ} (Z : Fin p → (Fin m → ℝ)) :
    Matrix (Fin m) (Fin m) ℝ :=
  ((p : ℝ) - 1)⁻¹ •
    ∑ ℓ : Fin p, Matrix.vecMulVec (Z ℓ - ensembleMean Z) (Z ℓ - ensembleMean Z)

lemma ensembleSampleCov_def {p m : ℕ} (Z : Fin p → (Fin m → ℝ)) :
    ensembleSampleCov Z =
      ((p : ℝ) - 1)⁻¹ •
        ∑ ℓ : Fin p, Matrix.vecMulVec (Z ℓ - ensembleMean Z) (Z ℓ - ensembleMean Z) := rfl

@[simp, grind =]
lemma ensembleSampleCov_apply {p m : ℕ} (Z : Fin p → (Fin m → ℝ)) (i j : Fin m) :
    ensembleSampleCov Z i j =
      ((p : ℝ) - 1)⁻¹ *
        ∑ ℓ : Fin p, (Z ℓ i - ensembleMean Z i) * (Z ℓ j - ensembleMean Z j) := by
  simp [ensembleSampleCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Unbiased sample cross-covariance matrix
`P_{zF} = (p - 1)⁻¹ ∑ (z_ℓ - Zbar)(F_ℓ - Fbar)ᵀ` between `Z` and observation ensemble `F`. -/
noncomputable def ensembleCrossCov {p m r : ℕ} (Z : Fin p → (Fin m → ℝ))
    (F : Fin p → (Fin r → ℝ)) : Matrix (Fin m) (Fin r) ℝ :=
  ((p : ℝ) - 1)⁻¹ •
    ∑ ℓ : Fin p, Matrix.vecMulVec (Z ℓ - ensembleMean Z) (F ℓ - ensembleMean F)

lemma ensembleCrossCov_def {p m r : ℕ} (Z : Fin p → (Fin m → ℝ))
    (F : Fin p → (Fin r → ℝ)) :
    ensembleCrossCov Z F =
      ((p : ℝ) - 1)⁻¹ •
        ∑ ℓ : Fin p, Matrix.vecMulVec (Z ℓ - ensembleMean Z) (F ℓ - ensembleMean F) := rfl

@[simp, grind =]
lemma ensembleCrossCov_apply {p m r : ℕ} (Z : Fin p → (Fin m → ℝ))
    (F : Fin p → (Fin r → ℝ)) (i : Fin m) (j : Fin r) :
    ensembleCrossCov Z F i j =
      ((p : ℝ) - 1)⁻¹ *
        ∑ ℓ : Fin p, (Z ℓ i - ensembleMean Z i) * (F ℓ j - ensembleMean F j) := by
  simp [ensembleCrossCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- `ensembleSampleCov Z` is the self cross-covariance `ensembleCrossCov Z Z`. -/
lemma ensembleSampleCov_eq_ensembleCrossCov {p m : ℕ} (Z : Fin p → (Fin m → ℝ)) :
    ensembleSampleCov Z = ensembleCrossCov Z Z := rfl

/-- Ensemble Kalman--Bucy filter gain matrix
`N(y_obs, Z) = P_{z, g₁(y_obs, ·)} (σ₁₁ σ₁₁ᵀ)⁻¹ ∈ ℝ^{m × r}`,
mapping `r`-dimensional observation innovations into the `m`-dimensional unobserved state space. -/
noncomputable def enkbfGain {p m r : ℕ}
    (g₁ : (Fin r → ℝ) → (Fin m → ℝ) → (Fin r → ℝ))
    (σ₁₁ : Matrix (Fin r) (Fin r) ℝ)
    (yObs : Fin r → ℝ) (Z : Fin p → (Fin m → ℝ)) : Matrix (Fin m) (Fin r) ℝ :=
  ensembleCrossCov Z (fun ℓ ↦ g₁ yObs (Z ℓ)) * (σ₁₁ * σ₁₁ᵀ)⁻¹

lemma enkbfGain_def {p m r : ℕ}
    (g₁ : (Fin r → ℝ) → (Fin m → ℝ) → (Fin r → ℝ))
    (σ₁₁ : Matrix (Fin r) (Fin r) ℝ)
    (yObs : Fin r → ℝ) (Z : Fin p → (Fin m → ℝ)) :
    enkbfGain g₁ σ₁₁ yObs Z =
      ensembleCrossCov Z (fun ℓ ↦ g₁ yObs (Z ℓ)) * (σ₁₁ * σ₁₁ᵀ)⁻¹ := rfl

/-- Deterministic drift of the `i`-th Ensemble Kalman--Bucy filter ensemble member:
`g₂(y_obs, z_i) - N(y_obs, Z)(g₁(y_obs, z_i) - ydot_obs)`. -/
noncomputable def enkbfDrift {p m r : ℕ}
    (g₁ : (Fin r → ℝ) → (Fin m → ℝ) → (Fin r → ℝ))
    (g₂ : (Fin r → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (σ₁₁ : Matrix (Fin r) (Fin r) ℝ)
    (yObs yDotObs : Fin r → ℝ) (Z : Fin p → (Fin m → ℝ)) (i : Fin p) : Fin m → ℝ :=
  g₂ yObs (Z i) - enkbfGain g₁ σ₁₁ yObs Z *ᵥ (g₁ yObs (Z i) - yDotObs)

lemma enkbfDrift_def {p m r : ℕ}
    (g₁ : (Fin r → ℝ) → (Fin m → ℝ) → (Fin r → ℝ))
    (g₂ : (Fin r → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (σ₁₁ : Matrix (Fin r) (Fin r) ℝ)
    (yObs yDotObs : Fin r → ℝ) (Z : Fin p → (Fin m → ℝ)) (i : Fin p) :
    enkbfDrift g₁ g₂ σ₁₁ yObs yDotObs Z i =
      g₂ yObs (Z i) - enkbfGain g₁ σ₁₁ yObs Z *ᵥ (g₁ yObs (Z i) - yDotObs) := rfl

/-- The sample ensemble covariance matrix `ensembleSampleCov Z` is symmetric. -/
theorem ensembleSampleCov_isSymm {p m : ℕ} (Z : Fin p → (Fin m → ℝ)) :
    (ensembleSampleCov Z).IsSymm := by
  ext i j
  simp [mul_comm]

/-- For ensemble size `p ≥ 2`, the sample ensemble covariance matrix `ensembleSampleCov Z` is
positive semidefinite. -/
theorem ensembleSampleCov_posSemidef {p m : ℕ} (hp : 2 ≤ p) (Z : Fin p → (Fin m → ℝ)) :
    (ensembleSampleCov Z).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ensembleSampleCov_isSymm Z
  · have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
      linarith
    have hquad :
        star x ⬝ᵥ (ensembleSampleCov Z *ᵥ x) =
          ((p : ℝ) - 1)⁻¹ * ∑ ℓ : Fin p, ((Z ℓ - ensembleMean Z) ⬝ᵥ x) ^ 2 := by
      rw [ensembleSampleCov_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp only [star_trivial, Matrix.vecMulVec_mulVec, dotProduct_smul, sq,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      rw [dotProduct_comm]
    rw [hquad]
    refine mul_nonneg (inv_nonneg.mpr hp_pos.le) (Finset.sum_nonneg fun ℓ _ ↦ sq_nonneg _)

/-- Collapsed-ensemble mean: if all `p` ensemble members equal `z₀` and `p ≠ 0`, then
`ensembleMean Z = z₀`. -/
theorem ensembleMean_const {p m : ℕ} (hp : p ≠ 0) {Z : Fin p → (Fin m → ℝ)} {z₀ : Fin m → ℝ}
    (hZ : ∀ ℓ : Fin p, Z ℓ = z₀) :
    ensembleMean Z = z₀ := by
  ext j
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  simp [hZ, hpR]

/-- Collapsed-ensemble cross-covariance vanishes whenever all members of `Z` coincide and `p ≠ 0`.
-/
theorem ensembleCrossCov_const_left {p m r : ℕ} (hp : p ≠ 0)
    {Z : Fin p → (Fin m → ℝ)} {z₀ : Fin m → ℝ} (hZ : ∀ ℓ : Fin p, Z ℓ = z₀)
    (F : Fin p → (Fin r → ℝ)) :
    ensembleCrossCov Z F = 0 := by
  have hmean : ensembleMean Z = z₀ := ensembleMean_const hp hZ
  ext i j
  rw [ensembleCrossCov_apply, hmean]
  simp [hZ]

/-- Collapsed-ensemble covariance vanishes whenever all members of `Z` coincide and `p ≠ 0`. -/
theorem ensembleSampleCov_const {p m : ℕ} (hp : p ≠ 0)
    {Z : Fin p → (Fin m → ℝ)} {z₀ : Fin m → ℝ} (hZ : ∀ ℓ : Fin p, Z ℓ = z₀) :
    ensembleSampleCov Z = 0 :=
  ensembleCrossCov_const_left hp hZ Z

/-- Collapsed-ensemble Kalman gain vanishes whenever all members of `Z` coincide and `p ≠ 0`. -/
theorem enkbfGain_const {p m r : ℕ} (hp : p ≠ 0)
    (g₁ : (Fin r → ℝ) → (Fin m → ℝ) → (Fin r → ℝ))
    (σ₁₁ : Matrix (Fin r) (Fin r) ℝ) (yObs : Fin r → ℝ)
    {Z : Fin p → (Fin m → ℝ)} {z₀ : Fin m → ℝ} (hZ : ∀ ℓ : Fin p, Z ℓ = z₀) :
    enkbfGain g₁ σ₁₁ yObs Z = 0 := by
  rw [enkbfGain_def, ensembleCrossCov_const_left hp hZ, Matrix.zero_mul]

/-- Collapsed-ensemble drift reduces purely to the prior unobserved drift `g₂ yObs z₀` whenever
all ensemble members coincide at `z₀` and `p ≠ 0`. -/
theorem enkbfDrift_const {p m r : ℕ} (hp : p ≠ 0)
    (g₁ : (Fin r → ℝ) → (Fin m → ℝ) → (Fin r → ℝ))
    (g₂ : (Fin r → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (σ₁₁ : Matrix (Fin r) (Fin r) ℝ) (yObs yDotObs : Fin r → ℝ)
    {Z : Fin p → (Fin m → ℝ)} {z₀ : Fin m → ℝ} (hZ : ∀ ℓ : Fin p, Z ℓ = z₀) (i : Fin p) :
    enkbfDrift g₁ g₂ σ₁₁ yObs yDotObs Z i = g₂ yObs z₀ := by
  rw [enkbfDrift_def, enkbfGain_const hp g₁ σ₁₁ yObs hZ, Matrix.zero_mulVec, sub_zero, hZ i]

/-- Affine equivariance of the ensemble mean for `p ≠ 0`:
$\overline{H Z + c} = H \overline{Z} + c$. -/
theorem ensembleMean_affine {p m r : ℕ} (hp : p ≠ 0)
    (H : Matrix (Fin r) (Fin m) ℝ) (c : Fin r → ℝ) (Z : Fin p → (Fin m → ℝ)) :
    ensembleMean (fun ℓ ↦ H *ᵥ Z ℓ + c) = H *ᵥ ensembleMean Z + c := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  ext j
  simp only [ensembleMean_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_add, ← mul_assoc, inv_mul_cancel₀ hpR, one_mul]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrow : (∑ ℓ : Fin p, H j k * Z ℓ k) = H j k * ∑ ℓ : Fin p, Z ℓ k := by
    rw [← Finset.mul_sum]
  rw [hrow, show (∑ i : Fin p, Z i k) = ∑ ℓ : Fin p, Z ℓ k from rfl]
  ring

/-- Linear-Gaussian cross-covariance identity: if the observation drift is affine in `z`,
`F ℓ = H *ᵥ Z ℓ + c`, and `p ≠ 0`, then `ensembleCrossCov Z F = ensembleSampleCov Z * Hᵀ`. -/
theorem ensembleCrossCov_affine {p m r : ℕ} (hp : p ≠ 0)
    (H : Matrix (Fin r) (Fin m) ℝ) (c : Fin r → ℝ) (Z : Fin p → (Fin m → ℝ)) :
    ensembleCrossCov Z (fun ℓ ↦ H *ᵥ Z ℓ + c) = ensembleSampleCov Z * Hᵀ := by
  have hmean := ensembleMean_affine hp H c Z
  ext i j
  rw [ensembleCrossCov_apply, Matrix.mul_apply]
  simp only [hmean, Pi.add_apply, add_sub_add_right_eq_sub, ensembleSampleCov_apply,
    Matrix.transpose_apply]
  have hsub : ∀ ℓ : Fin p, (H *ᵥ Z ℓ) j - (H *ᵥ ensembleMean Z) j =
      ∑ k : Fin m, H j k * (Z ℓ k - ensembleMean Z k) := fun ℓ ↦ by
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub, Matrix.mulVec, dotProduct]
    rfl
  simp_rw [hsub, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

/-- Exact linear-Gaussian Kalman--Bucy reduction: when the observed drift is affine in `z`,
`g₁(y, z) = H z + c`, and `p ≠ 0`, the EnKBF gain reduces to the exact Kalman--Bucy gain
$P_{zz} H^{\mathsf{T}} (\sigma_{11}\sigma_{11}^{\mathsf{T}})^{-1}$. -/
theorem enkbfGain_affine {p m r : ℕ} (hp : p ≠ 0)
    (H : Matrix (Fin r) (Fin m) ℝ) (c : Fin r → ℝ)
    (σ₁₁ : Matrix (Fin r) (Fin r) ℝ) (yObs : Fin r → ℝ) (Z : Fin p → (Fin m → ℝ)) :
    enkbfGain (fun _ z ↦ H *ᵥ z + c) σ₁₁ yObs Z =
      ensembleSampleCov Z * Hᵀ * (σ₁₁ * σ₁₁ᵀ)⁻¹ := by
  rw [enkbfGain_def, ensembleCrossCov_affine hp H c Z]

/-- Unobserved-block matrix expression `P_{z, g₂(y_obs, ·)} (σ₂₂ σ₂₂ᵀ)⁻¹ ∈ ℝ^{m × m}` built from
the unobserved drift `g₂` and unobserved noise covariance `σ₂₂ * σ₂₂ᵀ` rather than `(g₁, σ₁₁)`. -/
noncomputable def enkbfGainPaperWritten {p m r : ℕ}
    (g₂ : (Fin r → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (σ₂₂ : Matrix (Fin m) (Fin m) ℝ)
    (yObs : Fin r → ℝ) (Z : Fin p → (Fin m → ℝ)) : Matrix (Fin m) (Fin m) ℝ :=
  ensembleCrossCov Z (fun ℓ ↦ g₂ yObs (Z ℓ)) * (σ₂₂ * σ₂₂ᵀ)⁻¹

lemma enkbfGainPaperWritten_def {p m r : ℕ}
    (g₂ : (Fin r → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (σ₂₂ : Matrix (Fin m) (Fin m) ℝ)
    (yObs : Fin r → ℝ) (Z : Fin p → (Fin m → ℝ)) :
    enkbfGainPaperWritten g₂ σ₂₂ yObs Z =
      ensembleCrossCov Z (fun ℓ ↦ g₂ yObs (Z ℓ)) * (σ₂₂ * σ₂₂ᵀ)⁻¹ := rfl

/-- Counterexample in the square case `r = m = 1`: on the non-degenerate 2-member linear-Gaussian
filter (`g₁(y, z) = z`, `g₂(y, z) = 0`, `σ₁₁ = σ₂₂ = 1`) with ensemble `Z = [0, 2]`, the
unobserved-block expression `enkbfGainPaperWritten` vanishes identically (performing zero
observation assimilation), whereas the Kalman--Bucy gain `enkbfGain` equals
`Matrix.of (fun _ _ ↦ 2)`. -/
theorem enkbfGainPaperWritten_fails_linear_gaussian (yObs : Fin 1 → ℝ) :
    let g₁ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ z ↦ z
    let g₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let σ₁₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let σ₂₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Z : Fin 2 → (Fin 1 → ℝ) := ![fun _ ↦ 0, fun _ ↦ 2]
    enkbfGainPaperWritten g₂ σ₂₂ yObs Z = 0 ∧
      enkbfGain g₁ σ₁₁ yObs Z = Matrix.of (fun _ _ ↦ (2 : ℝ)) ∧
      enkbfGainPaperWritten g₂ σ₂₂ yObs Z ≠ enkbfGain g₁ σ₁₁ yObs Z := by
  intro g₁ g₂ σ₁₁ σ₂₂ Z
  have hpaper : enkbfGainPaperWritten g₂ σ₂₂ yObs Z = 0 := by
    have hcross : ensembleCrossCov Z (fun ℓ ↦ g₂ yObs (Z ℓ)) = 0 := by
      ext i j
      simp [g₂]
    rw [enkbfGainPaperWritten_def, hcross, Matrix.zero_mul]
  have htrue : enkbfGain g₁ σ₁₁ yObs Z = Matrix.of (fun _ _ ↦ (2 : ℝ)) := by
    have hmean : ensembleMean Z = fun _ ↦ 1 := by
      ext j
      fin_cases j
      simp [Z, Fin.sum_univ_two]
    have hcov : ensembleSampleCov Z = Matrix.of (fun _ _ ↦ (2 : ℝ)) := by
      ext i j
      fin_cases i
      fin_cases j
      rw [ensembleSampleCov_apply, hmean]
      simp [Z, Fin.sum_univ_two]
      norm_num
    have hg₁ : g₁ = fun _ z ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ z + 0 := by
      ext _ z i
      simp [g₁]
    rw [hg₁, enkbfGain_affine (by decide : (2 : ℕ) ≠ 0), hcov]
    simp [σ₁₁]
  refine ⟨hpaper, htrue, ?_⟩
  rw [hpaper, htrue]
  intro h
  have h00 : (0 : ℝ) = 2 := by
    simpa using congrFun (congrFun h 0) 0
  norm_num at h00

end EnKBF

end Dynamics.ROM
