module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, Guy Bouchitté,
   "Kantorovich-Rubinstein duality theory for the Hessian", arXiv:2412.00516 (v3),
   https://arxiv.org/abs/2412.00516. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedDeformation.StrainMeasure
public import Papers.arxiv_2412_00516.MatrixNorms

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Symmetric-Matrix Radon Measures, Goffman–Serrin Functional, and PSD Trace Criterion

Symmetric and positive semidefinite matrix-valued Borel measures, Goffman–Serrin one-homogeneous
measure functionals, Beckmann nuclear-norm energy, and the positive-semidefinite trace equality
criterion for *Kantorovich-Rubinstein duality theory for the Hessian* (`arXiv:2412.00516v3`) by
Karol Bołbotowski and Guy Bouchitté, proved under standard Lean axioms:

1. **Symmetric and positive semidefinite matrix measures**: `IsSymmMatrixMeasure`,
   `IsPSDMatrixMeasure`, canonical finite control measure `matrixControlMeasure`, and symmetrized
   Radon–Nikodym density `matrixRNDeriv`.
2. **Goffman–Serrin functional and Beckmann energy**: `goffmanSerrinIntegral`, independence of the
   dominating finite measure (`goffmanSerrinIntegral_eq_of_dominating`), density formula
   (`goffmanSerrinIntegral_withDensityᵥ`), seminorm laws, and nuclear-norm specialization
   `beckmannEnergy`.
3. **Positive semidefinite trace equality characterization**: global trace bound
   `(σ Set.univ).trace ≤ beckmannEnergy σ` (`trace_apply_univ_le_beckmannEnergy`) and equality iff
   `IsPSDMatrixMeasure σ` (`trace_apply_univ_eq_beckmannEnergy_iff_isPSDMatrixMeasure`).

## Source correspondence (`grillage_arxivV3.tex`)

* Eq. (1.8) `\label{stress}` (lines 427–433) and Notations (lines 636–637, 700–707):
  `IsSymmMatrixMeasure`, `IsPSDMatrixMeasure`, `matrixControlMeasure`, `matrixRNDeriv`,
  `goffmanSerrinIntegral`, `goffmanSerrinIntegral_eq_of_dominating`, `beckmannEnergy`.
* Section 4, Proposition 4.1 `\label{positive}` proof ingredient (lines 1265–1285):
  `trace_apply_univ_le_beckmannEnergy`,
  `trace_apply_univ_eq_beckmannEnergy_iff_isPSDMatrixMeasure`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Matrix Matrix.Norms.Frobenius MatrixOrder NNReal

namespace Papers.arxiv_2412_00516

/-! ### 1. Symmetric and Positive Semidefinite Matrix-Valued Measures -/

section GoffmanSerrin

/-- A matrix-valued vector measure $\sigma$ on $\mathbb{R}^d$ takes values in symmetric matrices on
all Borel sets. -/
def IsSymmMatrixMeasure {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) : Prop :=
  ∀ s, MeasurableSet s → (σ s).IsSymm

/-- Definitional unfolding of `IsSymmMatrixMeasure`. -/
lemma isSymmMatrixMeasure_def {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    IsSymmMatrixMeasure σ = ∀ s, MeasurableSet s → (σ s).IsSymm := by rfl

/-- Entrywise characterization of `IsSymmMatrixMeasure`. -/
@[simp, grind =]
lemma isSymmMatrixMeasure_iff_matrixEntry {d : ℕ}
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)} :
    IsSymmMatrixMeasure σ ↔ ∀ i j : Fin d, σ.matrixEntry i j = σ.matrixEntry j i := by
  constructor
  · intro h i j
    ext s hs
    rw [VectorMeasure.matrixEntry_apply, VectorMeasure.matrixEntry_apply]
    exact congrFun (congrFun (h s hs).eq j) i
  · intro h s hs
    ext i j
    have hij := congrFun (congrArg DFunLike.coe (h j i)) s
    simpa only [VectorMeasure.matrixEntry_apply, Matrix.transpose_apply] using hij

/-- A matrix-valued vector measure $\sigma$ on $\mathbb{R}^d$ takes positive semidefinite values on
all Borel sets. -/
def IsPSDMatrixMeasure {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) : Prop :=
  ∀ s, MeasurableSet s → (σ s).PosSemidef

/-- Definitional unfolding of `IsPSDMatrixMeasure`. -/
lemma isPSDMatrixMeasure_def {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    IsPSDMatrixMeasure σ = ∀ s, MeasurableSet s → (σ s).PosSemidef := by rfl

/-- Logical characterization of `IsPSDMatrixMeasure`. -/
@[simp, grind =]
lemma isPSDMatrixMeasure_iff {d : ℕ}
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)} :
    IsPSDMatrixMeasure σ ↔ ∀ s, MeasurableSet s → (σ s).PosSemidef := by rfl

/-- Every positive semidefinite matrix measure is symmetric. -/
theorem IsPSDMatrixMeasure.isSymmMatrixMeasure {d : ℕ}
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (h : IsPSDMatrixMeasure σ) : IsSymmMatrixMeasure σ :=
  fun s hs ↦ Matrix.isHermitian_iff_isSymm.mp (h s hs).isHermitian

/-- The zero vector measure is a symmetric matrix measure. -/
lemma isSymmMatrixMeasure_zero (d : ℕ) :
    IsSymmMatrixMeasure
      (0 : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :=
  fun _ _ ↦ Matrix.isSymm_zero

/-- Closure of `IsSymmMatrixMeasure` under addition. -/
lemma IsSymmMatrixMeasure.add {d : ℕ}
    {σ₁ σ₂ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (h₁ : IsSymmMatrixMeasure σ₁) (h₂ : IsSymmMatrixMeasure σ₂) :
    IsSymmMatrixMeasure (σ₁ + σ₂) :=
  fun s hs ↦ (h₁ s hs).add (h₂ s hs)

/-- Closure of `IsSymmMatrixMeasure` under negation. -/
lemma IsSymmMatrixMeasure.neg {d : ℕ}
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (h : IsSymmMatrixMeasure σ) : IsSymmMatrixMeasure (-σ) :=
  fun s hs ↦ (h s hs).neg

/-- Closure of `IsSymmMatrixMeasure` under subtraction. -/
lemma IsSymmMatrixMeasure.sub {d : ℕ}
    {σ₁ σ₂ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (h₁ : IsSymmMatrixMeasure σ₁) (h₂ : IsSymmMatrixMeasure σ₂) :
    IsSymmMatrixMeasure (σ₁ - σ₂) :=
  fun s hs ↦ (h₁ s hs).sub (h₂ s hs)

/-- Closure of `IsSymmMatrixMeasure` under real scalar multiplication. -/
lemma IsSymmMatrixMeasure.smul {d : ℕ} (c : ℝ)
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (h : IsSymmMatrixMeasure σ) : IsSymmMatrixMeasure (c • σ) :=
  fun s hs ↦ (h s hs).smul c

/-- Canonical finite control measure dominating all coordinate signed measures of $\sigma$:
$\theta_\sigma = \sum_{i,j} |\sigma_{ij}|$. -/
noncomputable def matrixControlMeasure {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ i : Fin d, ∑ j : Fin d, (σ.matrixEntry i j).totalVariation

/-- Definitional unfolding of `matrixControlMeasure`. -/
lemma matrixControlMeasure_def {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    matrixControlMeasure σ =
      ∑ i : Fin d, ∑ j : Fin d, (σ.matrixEntry i j).totalVariation := by rfl

/-- `matrixControlMeasure σ` is always a finite Borel measure. -/
instance isFiniteMeasure_matrixControlMeasure {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    IsFiniteMeasure (matrixControlMeasure σ) := by
  rw [matrixControlMeasure_def]
  infer_instance

private lemma absolutelyContinuous_toENNRealVectorMeasure_iff {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) (μ : Measure α) :
    s ≪ᵥ μ.toENNRealVectorMeasure ↔ s.totalVariation ≪ μ := by
  rw [SignedMeasure.absolutelyContinuous_ennreal_iff,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]

/-- Each entry's total variation is dominated by `matrixControlMeasure σ`. -/
lemma totalVariation_matrixEntry_le_matrixControlMeasure {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) (i j : Fin d) :
    (σ.matrixEntry i j).totalVariation ≤ matrixControlMeasure σ := by
  rw [matrixControlMeasure_def]
  exact (Finset.single_le_sum (f := fun b : Fin d ↦ (σ.matrixEntry i b).totalVariation)
    (fun _ _ ↦ bot_le) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a : Fin d ↦ ∑ b : Fin d, (σ.matrixEntry a b).totalVariation)
      (fun _ _ ↦ bot_le) (Finset.mem_univ i))

/-- Every coordinate signed measure of $\sigma$ is absolutely continuous with respect to
`matrixControlMeasure σ`. -/
theorem matrixEntry_absolutelyContinuous_matrixControlMeasure {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) (i j : Fin d) :
    σ.matrixEntry i j ≪ᵥ (matrixControlMeasure σ).toENNRealVectorMeasure :=
  (absolutelyContinuous_toENNRealVectorMeasure_iff _ _).mpr
    (Measure.absolutelyContinuous_of_le (totalVariation_matrixEntry_le_matrixControlMeasure σ i j))

/-- Symmetrized entrywise Radon–Nikodym density of $\sigma$ with respect to a reference measure
$\theta$. -/
noncomputable def matrixRNDeriv {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ))
    (θ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ((σ.matrixEntry i j).rnDeriv θ x + (σ.matrixEntry j i).rnDeriv θ x) / 2

/-- Definitional unfolding of `matrixRNDeriv`. -/
lemma matrixRNDeriv_def {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ))
    (θ : Measure (EuclideanSpace ℝ (Fin d))) :
    matrixRNDeriv σ θ = fun x ↦ Matrix.of fun i j ↦
      ((σ.matrixEntry i j).rnDeriv θ x + (σ.matrixEntry j i).rnDeriv θ x) / 2 := by rfl

/-- Entrywise evaluation of `matrixRNDeriv`. -/
@[simp, grind =]
lemma matrixRNDeriv_apply {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ))
    (θ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    matrixRNDeriv σ θ x i j =
      ((σ.matrixEntry i j).rnDeriv θ x + (σ.matrixEntry j i).rnDeriv θ x) / 2 := by rfl

/-- Pointwise symmetry of `matrixRNDeriv σ θ x`. -/
theorem isSymm_matrixRNDeriv {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ))
    (θ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    (matrixRNDeriv σ θ x).IsSymm := by
  ext i j
  simp [matrixRNDeriv_apply, Matrix.transpose_apply, add_comm]

/-- For a symmetric matrix measure, `matrixRNDeriv` agrees entrywise with
`(σ.matrixEntry i j).rnDeriv`. -/
lemma IsSymmMatrixMeasure.matrixRNDeriv_apply_eq_rnDeriv {d : ℕ}
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (hσ : IsSymmMatrixMeasure σ) (θ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    matrixRNDeriv σ θ x i j = (σ.matrixEntry i j).rnDeriv θ x := by
  rw [matrixRNDeriv_apply, isSymmMatrixMeasure_iff_matrixEntry.mp hσ j i]
  ring

private lemma integrable_finset_sum_matrix {α ι : Type*} [MeasurableSpace α] {d : ℕ}
    (s : Finset ι) {f : ι → α → Matrix (Fin d) (Fin d) ℝ} {μ : Measure α}
    (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun x ↦ ∑ k ∈ s, f k x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Integrability of `matrixRNDeriv σ θ` with respect to any reference measure $\theta$. -/
theorem integrable_matrixRNDeriv {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ))
    (θ : Measure (EuclideanSpace ℝ (Fin d))) :
    Integrable (matrixRNDeriv σ θ) θ := by
  have heq : matrixRNDeriv σ θ = fun x ↦
      ∑ i : Fin d, ∑ j : Fin d, matrixRNDeriv σ θ x i j • Matrix.single i j (1 : ℝ) := by
    funext x; ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ q) h
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    · intro h; exact absurd (Finset.mem_univ p) h
  rw [heq]
  refine integrable_finset_sum_matrix Finset.univ fun i _ ↦
    integrable_finset_sum_matrix Finset.univ fun j _ ↦ ?_
  exact (((SignedMeasure.integrable_rnDeriv _ θ).add
    (SignedMeasure.integrable_rnDeriv _ θ)).div_const 2).smul_const _

/-- Entrywise integrability of `matrixRNDeriv σ θ`. -/
lemma integrable_matrixRNDeriv_apply {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ))
    (θ : Measure (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
    Integrable (fun x ↦ matrixRNDeriv σ θ x i j) θ := by
  simp_rw [matrixRNDeriv_apply]
  exact ((SignedMeasure.integrable_rnDeriv _ θ).add
    (SignedMeasure.integrable_rnDeriv _ θ)).div_const 2

/-- Reconstructing a symmetric matrix measure from `matrixRNDeriv` with respect to any dominating
$\sigma$-finite measure $\theta$. -/
theorem withDensityᵥ_matrixRNDeriv {d : ℕ}
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (hσ : IsSymmMatrixMeasure σ) {θ : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite θ]
    (hdom : ∀ i j : Fin d, σ.matrixEntry i j ≪ᵥ θ.toENNRealVectorMeasure) :
    (θ.withDensityᵥ (matrixRNDeriv σ θ) :
      VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) = σ := by
  refine VectorMeasure.ext_matrixEntry fun i j ↦ ?_
  rw [VectorMeasure.matrixEntry_withDensityᵥ (integrable_matrixRNDeriv σ θ) i j]
  simp_rw [hσ.matrixRNDeriv_apply_eq_rnDeriv θ _ i j]
  exact SignedMeasure.withDensityᵥ_rnDeriv_eq _ θ (hdom i j)

/-- Set-integral recovery of `σ s i j` from `matrixRNDeriv σ θ` for any dominating $\sigma$-finite
measure $\theta$. -/
theorem matrixEntry_eq_setIntegral_matrixRNDeriv {d : ℕ}
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (hσ : IsSymmMatrixMeasure σ) {θ : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite θ]
    (hdom : ∀ i j : Fin d, σ.matrixEntry i j ≪ᵥ θ.toENNRealVectorMeasure)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (i j : Fin d) :
    σ s i j = ∫ x in s, matrixRNDeriv σ θ x i j ∂θ := by
  have hentry : σ.matrixEntry i j = θ.withDensityᵥ (fun x ↦ matrixRNDeriv σ θ x i j) := by
    simp_rw [hσ.matrixRNDeriv_apply_eq_rnDeriv θ _ i j]
    exact (SignedMeasure.withDensityᵥ_rnDeriv_eq _ θ (hdom i j)).symm
  have happ := congrFun (congrArg DFunLike.coe hentry) s
  rw [VectorMeasure.matrixEntry_apply, withDensityᵥ_apply
    ((SignedMeasure.integrable_rnDeriv _ θ).congr
      (ae_of_all θ fun x ↦ (hσ.matrixRNDeriv_apply_eq_rnDeriv θ x i j).symm)) hs] at happ
  exact happ

/-! ### 2. Goffman–Serrin Functional and Beckmann Nuclear-Norm Energy -/

/-- Goffman–Serrin integral $\int \varrho_0(\sigma)$ of a symmetric-matrix functional $\varrho_0$
on a matrix-valued vector measure $\sigma$, evaluated via `matrixControlMeasure σ`. -/
noncomputable def goffmanSerrinIntegral {d : ℕ}
    (ϱ₀ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) : ℝ :=
  ∫ x, ϱ₀ (matrixRNDeriv σ (matrixControlMeasure σ) x) ∂(matrixControlMeasure σ)

/-- Definitional unfolding of `goffmanSerrinIntegral`. -/
lemma goffmanSerrinIntegral_def {d : ℕ}
    (ϱ₀ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    goffmanSerrinIntegral ϱ₀ σ =
      ∫ x, ϱ₀ (matrixRNDeriv σ (matrixControlMeasure σ) x) ∂(matrixControlMeasure σ) := by rfl

private lemma abs_le_mul_norm_of_posHom {d : ℕ} {ϱ₀ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hcont : ContinuousOn ϱ₀ { A | A.IsSymm })
    (hhom : ∀ (c : ℝ), 0 ≤ c → ∀ A, A.IsSymm → ϱ₀ (c • A) = c * ϱ₀ A) :
    ∃ C ≥ 0, ∀ A : Matrix (Fin d) (Fin d) ℝ, A.IsSymm → |ϱ₀ A| ≤ C * ‖A‖ := by
  let K : Set (Matrix (Fin d) (Fin d) ℝ) := { A | A.IsSymm } ∩ Metric.closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℝ) 1).inter_left
    (isClosed_isSymm d)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont.mono inter_subset_left)
  refine ⟨max C 0, le_max_right _ _, fun A hA ↦ ?_⟩
  by_cases hAz : A = 0
  · subst hAz
    have h0 : ϱ₀ 0 = 0 := by simpa using hhom 0 le_rfl 0 Matrix.isSymm_zero
    simp [h0]
  · have hAn : 0 < ‖A‖ := norm_pos_iff.mpr hAz
    have hmem : ‖A‖⁻¹ • A ∈ K := ⟨hA.smul _, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hAn.le),
        inv_mul_cancel₀ hAn.ne']⟩
    have hle : |ϱ₀ (‖A‖⁻¹ • A)| ≤ max C 0 :=
      (Real.norm_eq_abs _ ▸ hC _ hmem).trans (le_max_left _ _)
    have heq : ϱ₀ A = ‖A‖ * ϱ₀ (‖A‖⁻¹ • A) := by
      conv_lhs => rw [show A = ‖A‖ • (‖A‖⁻¹ • A) by rw [smul_smul, mul_inv_cancel₀ hAn.ne',
        one_smul]]
      exact hhom ‖A‖ hAn.le _ (hA.smul _)
    rw [heq, abs_mul, abs_of_pos hAn, mul_comm]
    exact mul_le_mul_of_nonneg_right hle hAn.le

/-- Integrability of `x ↦ ϱ₀ (matrixRNDeriv σ θ x)` for any continuous positively `1`-homogeneous
functional `ϱ₀` on symmetric matrices. -/
theorem integrable_comp_matrixRNDeriv {d : ℕ} {ϱ₀ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hcont : ContinuousOn ϱ₀ { A | A.IsSymm })
    (hhom : ∀ (c : ℝ), 0 ≤ c → ∀ A, A.IsSymm → ϱ₀ (c • A) = c * ϱ₀ A)
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ))
    (θ : Measure (EuclideanSpace ℝ (Fin d))) :
    Integrable (fun x ↦ ϱ₀ (matrixRNDeriv σ θ x)) θ := by
  obtain ⟨C, _, hC⟩ := abs_le_mul_norm_of_posHom hcont hhom
  have hcont_ext : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ ϱ₀ (symmProj A)) :=
    hcont.comp_continuous (continuous_symmProj d) fun A ↦ isSymm_symmProj A
  have haesm : AEStronglyMeasurable (fun x ↦ ϱ₀ (matrixRNDeriv σ θ x)) θ := by
    have heq : (fun x ↦ ϱ₀ (matrixRNDeriv σ θ x)) =
        fun x ↦ ϱ₀ (symmProj (matrixRNDeriv σ θ x)) := by
      funext x
      rw [symmProj_of_isSymm (isSymm_matrixRNDeriv σ θ x)]
    rw [heq]
    exact hcont_ext.comp_aestronglyMeasurable (integrable_matrixRNDeriv σ θ).aestronglyMeasurable
  refine ((integrable_matrixRNDeriv σ θ).norm.const_mul C).mono' haesm (ae_of_all θ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hC _ (isSymm_matrixRNDeriv σ θ x)

private lemma rnDeriv_dominating_step {d : ℕ} {ϱ₀ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hhom : ∀ (c : ℝ), 0 ≤ c → ∀ A, A.IsSymm → ϱ₀ (c • A) = c * ϱ₀ A)
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ))
    {θ ν : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite θ] [SigmaFinite ν]
    (hdom : ∀ i j : Fin d, σ.matrixEntry i j ≪ᵥ θ.toENNRealVectorMeasure) (hθν : θ ≪ ν) :
    ∫ x, ϱ₀ (matrixRNDeriv σ θ x) ∂θ = ∫ x, ϱ₀ (matrixRNDeriv σ ν x) ∂ν := by
  have hentry : ∀ i j : Fin d,
      (σ.matrixEntry i j).rnDeriv ν =ᵐ[ν]
        fun x ↦ (θ.rnDeriv ν x).toReal * (σ.matrixEntry i j).rnDeriv θ x := fun i j ↦ by
    have h1 := SignedMeasure.withDensityᵥ_rnDeriv_eq (σ.matrixEntry i j) θ (hdom i j)
    have h2 : ν.withDensityᵥ (fun x ↦ (θ.rnDeriv ν x).toReal • (σ.matrixEntry i j).rnDeriv θ x) =
        σ.matrixEntry i j :=
      (withDensityᵥ_rnDeriv_smul hθν (SignedMeasure.integrable_rnDeriv _ θ)).trans h1
    have hdomν : σ.matrixEntry i j ≪ᵥ ν.toENNRealVectorMeasure :=
      (absolutelyContinuous_toENNRealVectorMeasure_iff _ _).mpr
        (((absolutelyContinuous_toENNRealVectorMeasure_iff _ _).mp (hdom i j)).trans hθν)
    have h3 := SignedMeasure.withDensityᵥ_rnDeriv_eq (σ.matrixEntry i j) ν hdomν
    exact Integrable.ae_eq_of_withDensityᵥ_eq (SignedMeasure.integrable_rnDeriv _ ν)
      ((integrable_rnDeriv_smul_iff hθν).mpr (SignedMeasure.integrable_rnDeriv _ θ))
      (h3.trans h2.symm)
  have hall : ∀ᵐ x ∂ν, matrixRNDeriv σ ν x = (θ.rnDeriv ν x).toReal • matrixRNDeriv σ θ x := by
    have hae := ae_all_iff.mpr fun i : Fin d ↦ ae_all_iff.mpr fun j : Fin d ↦ hentry i j
    filter_upwards [hae] with x hx
    ext i j
    simp only [matrixRNDeriv_apply, Matrix.smul_apply, smul_eq_mul, hx i j, hx j i]
    ring
  have hae_val : (fun x ↦ ϱ₀ (matrixRNDeriv σ ν x)) =ᵐ[ν]
      fun x ↦ (θ.rnDeriv ν x).toReal • ϱ₀ (matrixRNDeriv σ θ x) := by
    filter_upwards [hall] with x hx
    rw [hx, smul_eq_mul]
    exact hhom (θ.rnDeriv ν x).toReal ENNReal.toReal_nonneg _ (isSymm_matrixRNDeriv σ θ x)
  rw [integral_congr_ae hae_val, integral_rnDeriv_smul hθν]

/-- **Goffman–Serrin independence of the dominating measure**: for any finite measure $\theta$
dominating all entries of $\sigma$ and any positively $1$-homogeneous function $\varrho_0$ on
$\mathcal{S}^{d \times d}$, `goffmanSerrinIntegral ϱ₀ σ` coincides with
$\int \varrho_0(\mathrm{d}\sigma/\mathrm{d}\theta)\,\mathrm{d}\theta$. -/
theorem goffmanSerrinIntegral_eq_of_dominating {d : ℕ} {ϱ₀ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hhom : ∀ (c : ℝ), 0 ≤ c → ∀ A, A.IsSymm → ϱ₀ (c • A) = c * ϱ₀ A)
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ))
    {θ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure θ]
    (hdom : ∀ i j : Fin d, σ.matrixEntry i j ≪ᵥ θ.toENNRealVectorMeasure) :
    goffmanSerrinIntegral ϱ₀ σ = ∫ x, ϱ₀ (matrixRNDeriv σ θ x) ∂θ := by
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := matrixControlMeasure σ + θ
  have h1 := rnDeriv_dominating_step (ν := ν) hhom σ
    (matrixEntry_absolutelyContinuous_matrixControlMeasure σ)
    (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  have h2 := rnDeriv_dominating_step (ν := ν) hhom σ hdom
    (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
  exact h1.trans h2.symm

/-- Explicit Goffman–Serrin formula on vector measures with symmetric density `θ.withDensityᵥ M`
with respect to a finite measure $\theta$. -/
theorem goffmanSerrinIntegral_withDensityᵥ {d : ℕ} {ϱ₀ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hhom : ∀ (c : ℝ), 0 ≤ c → ∀ A, A.IsSymm → ϱ₀ (c • A) = c * ϱ₀ A)
    {θ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure θ]
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hM_int : Integrable M θ) (hM_symm : ∀ᵐ x ∂θ, (M x).IsSymm) :
    goffmanSerrinIntegral ϱ₀ (θ.withDensityᵥ M) = ∫ x, ϱ₀ (M x) ∂θ := by
  let σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ) :=
    θ.withDensityᵥ M
  have hdom : ∀ i j : Fin d, σ.matrixEntry i j ≪ᵥ θ.toENNRealVectorMeasure := fun i j ↦ by
    change (θ.withDensityᵥ M).matrixEntry i j ≪ᵥ θ.toENNRealVectorMeasure
    rw [VectorMeasure.matrixEntry_withDensityᵥ hM_int i j]
    exact Measure.withDensityᵥ_absolutelyContinuous θ _
  change goffmanSerrinIntegral ϱ₀ σ = ∫ x, ϱ₀ (M x) ∂θ
  rw [goffmanSerrinIntegral_eq_of_dominating hhom σ hdom]
  have hentry : ∀ i j : Fin d, (σ.matrixEntry i j).rnDeriv θ =ᵐ[θ] fun x ↦ M x i j := fun i j ↦ by
    let clm : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        1 fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A i j
    have hInt_ij : Integrable (fun x ↦ M x i j) θ := clm.integrable_comp hM_int
    have heq : θ.withDensityᵥ (fun x ↦ M x i j) = σ.matrixEntry i j :=
      (VectorMeasure.matrixEntry_withDensityᵥ hM_int i j).symm
    exact (SignedMeasure.eq_rnDeriv 0 (fun x ↦ M x i j) hInt_ij
      VectorMeasure.MutuallySingular.zero_left (by rw [zero_add, heq])).symm
  have hae : matrixRNDeriv σ θ =ᵐ[θ] M := by
    have hall := ae_all_iff.mpr fun i : Fin d ↦ ae_all_iff.mpr fun j : Fin d ↦ hentry i j
    filter_upwards [hall, hM_symm] with x hx hxs
    ext i j
    have hji : M x j i = M x i j := congrFun (congrFun hxs.eq i) j
    rw [matrixRNDeriv_apply, hx i j, hx j i, hji]
    ring
  exact integral_congr_ae (hae.mono fun x hx ↦ congrArg ϱ₀ hx)

/-- `goffmanSerrinIntegral` of the zero vector measure vanishes. -/
@[simp]
theorem goffmanSerrinIntegral_zero {d : ℕ} (ϱ₀ : Matrix (Fin d) (Fin d) ℝ → ℝ) :
    goffmanSerrinIntegral ϱ₀
      (0 : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) = 0 := by
  have hctrl : matrixControlMeasure
      (0 : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) = 0 := by
    simp [matrixControlMeasure_def, SignedMeasure.totalVariation_zero]
  simp [goffmanSerrinIntegral_def, hctrl]

/-- Nonnegativity of `goffmanSerrinIntegral` for symmetric matrix norms. -/
theorem IsSymmMatrixNorm.goffmanSerrinIntegral_nonneg {d : ℕ}
    {ϱ₀ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hϱ₀ : IsSymmMatrixNorm d ϱ₀)
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    0 ≤ goffmanSerrinIntegral ϱ₀ σ :=
  integral_nonneg fun x ↦ hϱ₀.nonneg (isSymm_matrixRNDeriv σ _ x)

/-- Absolute scalar homogeneity of `goffmanSerrinIntegral` for symmetric matrix norms. -/
theorem IsSymmMatrixNorm.goffmanSerrinIntegral_smul {d : ℕ}
    {ϱ₀ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hϱ₀ : IsSymmMatrixNorm d ϱ₀) (c : ℝ)
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    goffmanSerrinIntegral ϱ₀ (c • σ) = |c| * goffmanSerrinIntegral ϱ₀ σ := by
  have hhom : ∀ (t : ℝ), 0 ≤ t → ∀ A, A.IsSymm → ϱ₀ (t • A) = t * ϱ₀ A := fun t ht A hA ↦ by
    rw [hϱ₀.map_smul t hA, abs_of_nonneg ht]
  let θ : Measure (EuclideanSpace ℝ (Fin d)) :=
    matrixControlMeasure σ + matrixControlMeasure (c • σ)
  have hdom1 : ∀ i j : Fin d, σ.matrixEntry i j ≪ᵥ θ.toENNRealVectorMeasure := fun i j ↦
    (absolutelyContinuous_toENNRealVectorMeasure_iff _ _).mpr
      (((absolutelyContinuous_toENNRealVectorMeasure_iff _ _).mp
        (matrixEntry_absolutelyContinuous_matrixControlMeasure σ i j)).trans
        (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)))
  have hdom2 : ∀ i j : Fin d, (c • σ).matrixEntry i j ≪ᵥ θ.toENNRealVectorMeasure := fun i j ↦
    (absolutelyContinuous_toENNRealVectorMeasure_iff _ _).mpr
      (((absolutelyContinuous_toENNRealVectorMeasure_iff _ _).mp
        (matrixEntry_absolutelyContinuous_matrixControlMeasure (c • σ) i j)).trans
        (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)))
  rw [goffmanSerrinIntegral_eq_of_dominating hhom (c • σ) hdom2,
    goffmanSerrinIntegral_eq_of_dominating hhom σ hdom1, ← integral_const_mul]
  have hentry : ∀ i j : Fin d,
      ((c • σ).matrixEntry i j).rnDeriv θ =ᵐ[θ] c • (σ.matrixEntry i j).rnDeriv θ := fun i j ↦ by
    rw [VectorMeasure.matrixEntry_smul]
    exact SignedMeasure.rnDeriv_smul (σ.matrixEntry i j) θ c
  have hae : matrixRNDeriv (c • σ) θ =ᵐ[θ] fun x ↦ c • matrixRNDeriv σ θ x := by
    have hall := ae_all_iff.mpr fun i : Fin d ↦ ae_all_iff.mpr fun j : Fin d ↦ hentry i j
    filter_upwards [hall] with x hx
    ext i j
    simp only [matrixRNDeriv_apply, Matrix.smul_apply, hx i j, hx j i, Pi.smul_apply, smul_eq_mul]
    ring
  refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, hϱ₀.map_smul c (isSymm_matrixRNDeriv σ θ x)]

/-- Negation invariance of `goffmanSerrinIntegral` for symmetric matrix norms. -/
theorem IsSymmMatrixNorm.goffmanSerrinIntegral_neg {d : ℕ}
    {ϱ₀ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hϱ₀ : IsSymmMatrixNorm d ϱ₀)
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    goffmanSerrinIntegral ϱ₀ (-σ) = goffmanSerrinIntegral ϱ₀ σ := by
  simpa using hϱ₀.goffmanSerrinIntegral_smul (-1) σ

/-- Subadditivity (triangle inequality) of `goffmanSerrinIntegral` for symmetric matrix norms. -/
theorem IsSymmMatrixNorm.goffmanSerrinIntegral_add_le {d : ℕ}
    {ϱ₀ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hϱ₀ : IsSymmMatrixNorm d ϱ₀)
    (σ₁ σ₂ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    goffmanSerrinIntegral ϱ₀ (σ₁ + σ₂) ≤
      goffmanSerrinIntegral ϱ₀ σ₁ + goffmanSerrinIntegral ϱ₀ σ₂ := by
  have hhom : ∀ (t : ℝ), 0 ≤ t → ∀ A, A.IsSymm → ϱ₀ (t • A) = t * ϱ₀ A := fun t ht A hA ↦ by
    rw [hϱ₀.map_smul t hA, abs_of_nonneg ht]
  let θ : Measure (EuclideanSpace ℝ (Fin d)) :=
    matrixControlMeasure σ₁ + matrixControlMeasure σ₂ + matrixControlMeasure (σ₁ + σ₂)
  have hdom1 : ∀ i j : Fin d, σ₁.matrixEntry i j ≪ᵥ θ.toENNRealVectorMeasure := fun i j ↦
    (absolutelyContinuous_toENNRealVectorMeasure_iff _ _).mpr
      (((absolutelyContinuous_toENNRealVectorMeasure_iff _ _).mp
        (matrixEntry_absolutelyContinuous_matrixControlMeasure σ₁ i j)).trans
        (Measure.absolutelyContinuous_of_le
          ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl))))
  have hdom2 : ∀ i j : Fin d, σ₂.matrixEntry i j ≪ᵥ θ.toENNRealVectorMeasure := fun i j ↦
    (absolutelyContinuous_toENNRealVectorMeasure_iff _ _).mpr
      (((absolutelyContinuous_toENNRealVectorMeasure_iff _ _).mp
        (matrixEntry_absolutelyContinuous_matrixControlMeasure σ₂ i j)).trans
        (Measure.absolutelyContinuous_of_le
          ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl))))
  have hdom12 : ∀ i j : Fin d, (σ₁ + σ₂).matrixEntry i j ≪ᵥ θ.toENNRealVectorMeasure :=
    fun i j ↦
      (absolutelyContinuous_toENNRealVectorMeasure_iff _ _).mpr
        (((absolutelyContinuous_toENNRealVectorMeasure_iff _ _).mp
          (matrixEntry_absolutelyContinuous_matrixControlMeasure (σ₁ + σ₂) i j)).trans
          (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)))
  rw [goffmanSerrinIntegral_eq_of_dominating hhom (σ₁ + σ₂) hdom12,
    goffmanSerrinIntegral_eq_of_dominating hhom σ₁ hdom1,
    goffmanSerrinIntegral_eq_of_dominating hhom σ₂ hdom2,
    ← integral_add (integrable_comp_matrixRNDeriv hϱ₀.continuousOn hhom σ₁ θ)
      (integrable_comp_matrixRNDeriv hϱ₀.continuousOn hhom σ₂ θ)]
  have hentry : ∀ i j : Fin d,
      ((σ₁ + σ₂).matrixEntry i j).rnDeriv θ =ᵐ[θ]
        (σ₁.matrixEntry i j).rnDeriv θ + (σ₂.matrixEntry i j).rnDeriv θ := fun i j ↦ by
    rw [VectorMeasure.matrixEntry_add]
    exact SignedMeasure.rnDeriv_add (σ₁.matrixEntry i j) (σ₂.matrixEntry i j) θ
  have hae : matrixRNDeriv (σ₁ + σ₂) θ =ᵐ[θ] matrixRNDeriv σ₁ θ + matrixRNDeriv σ₂ θ := by
    have hall := ae_all_iff.mpr fun i : Fin d ↦ ae_all_iff.mpr fun j : Fin d ↦ hentry i j
    filter_upwards [hall] with x hx
    ext i j
    simp only [matrixRNDeriv_apply, Pi.add_apply, Matrix.add_apply, hx i j, hx j i]
    ring
  refine integral_mono_ae
    (integrable_comp_matrixRNDeriv hϱ₀.continuousOn hhom (σ₁ + σ₂) θ)
    ((integrable_comp_matrixRNDeriv hϱ₀.continuousOn hhom σ₁ θ).add
      (integrable_comp_matrixRNDeriv hϱ₀.continuousOn hhom σ₂ θ))
    (hae.mono fun x hx ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [hx]
  exact hϱ₀.add_le (isSymm_matrixRNDeriv σ₁ θ x) (isSymm_matrixRNDeriv σ₂ θ x)

/-- Second-order Beckmann total nuclear-norm energy $\int \varrho^0(\sigma) =
\int \| \mathrm{d}\sigma / \mathrm{d}\theta \|_* \,\mathrm{d}\theta$. -/
noncomputable def beckmannEnergy {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) : ℝ :=
  goffmanSerrinIntegral Matrix.nuclearNorm σ

/-- Definitional unfolding of `beckmannEnergy`. -/
lemma beckmannEnergy_def {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    beckmannEnergy σ = goffmanSerrinIntegral Matrix.nuclearNorm σ := by rfl

/-- `beckmannEnergy` vanishes on the zero measure. -/
@[simp]
lemma beckmannEnergy_zero (d : ℕ) :
    beckmannEnergy
      (0 : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) = 0 :=
  goffmanSerrinIntegral_zero Matrix.nuclearNorm

/-- Nonnegativity of `beckmannEnergy`. -/
lemma beckmannEnergy_nonneg {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    0 ≤ beckmannEnergy σ :=
  (isSymmMatrixNorm_nuclearNorm d).goffmanSerrinIntegral_nonneg σ

/-- Absolute scalar homogeneity of `beckmannEnergy`. -/
lemma beckmannEnergy_smul {d : ℕ} (c : ℝ)
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    beckmannEnergy (c • σ) = |c| * beckmannEnergy σ :=
  (isSymmMatrixNorm_nuclearNorm d).goffmanSerrinIntegral_smul c σ

/-- Negation invariance of `beckmannEnergy`. -/
lemma beckmannEnergy_neg {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    beckmannEnergy (-σ) = beckmannEnergy σ :=
  (isSymmMatrixNorm_nuclearNorm d).goffmanSerrinIntegral_neg σ

/-- Subadditivity of `beckmannEnergy`. -/
lemma beckmannEnergy_add_le {d : ℕ}
    (σ₁ σ₂ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    beckmannEnergy (σ₁ + σ₂) ≤ beckmannEnergy σ₁ + beckmannEnergy σ₂ :=
  (isSymmMatrixNorm_nuclearNorm d).goffmanSerrinIntegral_add_le σ₁ σ₂

/-- Explicit integral formula for `beckmannEnergy (θ.withDensityᵥ M)`. -/
theorem beckmannEnergy_withDensityᵥ {d : ℕ}
    {θ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure θ]
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hM_int : Integrable M θ) (hM_symm : ∀ᵐ x ∂θ, (M x).IsSymm) :
    beckmannEnergy (θ.withDensityᵥ M) = ∫ x, Matrix.nuclearNorm (M x) ∂θ :=
  goffmanSerrinIntegral_withDensityᵥ
    (fun c hc A _ ↦ by rw [Matrix.nuclearNorm_smul, abs_of_nonneg hc]) hM_int hM_symm

/-! ### 3. Positive-Semidefinite Trace Equality Characterization -/

private lemma trace_apply_eq_setIntegral_trace_matrixRNDeriv {d : ℕ}
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (hσ : IsSymmMatrixMeasure σ) {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    (σ s).trace =
      ∫ x in s, (matrixRNDeriv σ (matrixControlMeasure σ) x).trace ∂(matrixControlMeasure σ) := by
  let θ := matrixControlMeasure σ
  have hdom := matrixEntry_absolutelyContinuous_matrixControlMeasure σ
  simp only [Matrix.trace, Matrix.diag_apply]
  have hentry : ∀ i : Fin d, σ s i i = ∫ x in s, matrixRNDeriv σ θ x i i ∂θ := fun i ↦
    matrixEntry_eq_setIntegral_matrixRNDeriv hσ hdom hs i i
  simp_rw [hentry]
  exact (integral_finsetSum Finset.univ fun i _ ↦
    (integrable_matrixRNDeriv_apply σ θ i i).integrableOn).symm

private lemma quadForm_apply_eq_setIntegral_matrixRNDeriv {d : ℕ}
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (hσ : IsSymmMatrixMeasure σ) {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
    (v : Fin d → ℝ) :
    star v ⬝ᵥ (σ s *ᵥ v) =
      ∫ x in s, star v ⬝ᵥ (matrixRNDeriv σ (matrixControlMeasure σ) x *ᵥ v)
        ∂(matrixControlMeasure σ) := by
  let θ := matrixControlMeasure σ
  have hdom := matrixEntry_absolutelyContinuous_matrixControlMeasure σ
  have hexp : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      star v ⬝ᵥ (A *ᵥ v) = ∑ i : Fin d, ∑ j : Fin d, (v i * v j) * A i j := fun A ↦ by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hlhs : star v ⬝ᵥ (σ s *ᵥ v) =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x in s, (v i * v j) * matrixRNDeriv σ θ x i j ∂θ := by
    rw [hexp]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [matrixEntry_eq_setIntegral_matrixRNDeriv hσ hdom hs, ← integral_const_mul]
  rw [hlhs]
  simp_rw [hexp]
  have hrow : ∀ i : Fin d,
      (∑ j : Fin d, ∫ x in s, v i * v j * matrixRNDeriv σ θ x i j ∂θ) =
        ∫ x in s, ∑ j : Fin d, v i * v j * matrixRNDeriv σ θ x i j ∂θ := fun i ↦
    (integral_finsetSum Finset.univ fun j _ ↦
      ((integrable_matrixRNDeriv_apply σ θ i j).const_mul (v i * v j)).integrableOn).symm
  simp_rw [hrow]
  exact (integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      ((integrable_matrixRNDeriv_apply σ θ i j).const_mul (v i * v j)).integrableOn).symm

/-- Global trace inequality $\mathrm{tr}(\sigma(\mathbb{R}^d)) \le \int \varrho^0(\sigma)$ for
symmetric matrix measures. -/
theorem trace_apply_univ_le_beckmannEnergy {d : ℕ}
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (hσ : IsSymmMatrixMeasure σ) :
    (σ Set.univ).trace ≤ beckmannEnergy σ := by
  let θ := matrixControlMeasure σ
  have htr_eq := trace_apply_eq_setIntegral_trace_matrixRNDeriv hσ MeasurableSet.univ
  rw [Measure.restrict_univ] at htr_eq
  rw [htr_eq, beckmannEnergy_def, goffmanSerrinIntegral_def]
  have hInt_tr : Integrable (fun x ↦ (matrixRNDeriv σ θ x).trace) θ :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_matrixRNDeriv_apply σ θ i i
  have hInt_nuc : Integrable (fun x ↦ Matrix.nuclearNorm (matrixRNDeriv σ θ x)) θ :=
    integrable_comp_matrixRNDeriv (isSymmMatrixNorm_nuclearNorm d).continuousOn
      (fun c hc A _ ↦ by rw [Matrix.nuclearNorm_smul, abs_of_nonneg hc]) σ θ
  exact integral_mono hInt_tr hInt_nuc fun x ↦ Matrix.trace_le_nuclearNorm _

/-- **Positive-semidefinite trace equality characterization**: a symmetric matrix measure $\sigma$
satisfies $\mathrm{tr}(\sigma(\mathbb{R}^d)) = \int \varrho^0(\sigma)$ if and only if $\sigma$
takes positive semidefinite values on all Borel sets (`IsPSDMatrixMeasure σ`). -/
theorem trace_apply_univ_eq_beckmannEnergy_iff_isPSDMatrixMeasure {d : ℕ}
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (hσ : IsSymmMatrixMeasure σ) :
    (σ Set.univ).trace = beckmannEnergy σ ↔ IsPSDMatrixMeasure σ := by
  let θ := matrixControlMeasure σ
  have htr_eq := trace_apply_eq_setIntegral_trace_matrixRNDeriv hσ MeasurableSet.univ
  rw [Measure.restrict_univ] at htr_eq
  have hInt_tr : Integrable (fun x ↦ (matrixRNDeriv σ θ x).trace) θ :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_matrixRNDeriv_apply σ θ i i
  have hInt_nuc : Integrable (fun x ↦ Matrix.nuclearNorm (matrixRNDeriv σ θ x)) θ :=
    integrable_comp_matrixRNDeriv (isSymmMatrixNorm_nuclearNorm d).continuousOn
      (fun c hc A _ ↦ by rw [Matrix.nuclearNorm_smul, abs_of_nonneg hc]) σ θ
  have hdiff_nn : 0 ≤ fun x ↦ Matrix.nuclearNorm (matrixRNDeriv σ θ x) -
      (matrixRNDeriv σ θ x).trace :=
    fun x ↦ sub_nonneg.mpr (Matrix.trace_le_nuclearNorm _)
  have hae_iff : (σ Set.univ).trace = beckmannEnergy σ ↔
      ∀ᵐ x ∂θ, (matrixRNDeriv σ θ x).PosSemidef := by
    rw [htr_eq, beckmannEnergy_def, goffmanSerrinIntegral_def,
      show (∫ x, (matrixRNDeriv σ θ x).trace ∂θ =
        ∫ x, Matrix.nuclearNorm (matrixRNDeriv σ θ x) ∂θ) ↔
        ∫ x, (Matrix.nuclearNorm (matrixRNDeriv σ θ x) -
          (matrixRNDeriv σ θ x).trace) ∂θ = 0 by
        rw [integral_sub hInt_nuc hInt_tr, sub_eq_zero, eq_comm],
      integral_eq_zero_iff_of_nonneg hdiff_nn (hInt_nuc.sub hInt_tr)]
    refine ⟨fun hae ↦ hae.mono fun x hx ↦ ?_, fun hae ↦ hae.mono fun x hx ↦ ?_⟩
    · exact (Matrix.trace_eq_nuclearNorm_iff _).mp (sub_eq_zero.mp hx).symm
    · exact sub_eq_zero.mpr ((Matrix.trace_eq_nuclearNorm_iff _).mpr hx).symm
  rw [hae_iff]
  constructor
  · intro hae s hs
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (hσ s hs)) fun v ↦ ?_
    rw [quadForm_apply_eq_setIntegral_matrixRNDeriv hσ hs v]
    exact setIntegral_nonneg_of_ae_restrict
      (ae_restrict_of_ae (hae.mono fun x hx ↦ hx.dotProduct_mulVec_nonneg v))
  · intro hpsd
    have hrat : ∀ q : Fin d → ℚ,
        0 ≤ᵐ[θ] fun x ↦ star (fun i ↦ (q i : ℝ)) ⬝ᵥ
          (matrixRNDeriv σ θ x *ᵥ fun i ↦ (q i : ℝ)) := fun q ↦ by
      let v : Fin d → ℝ := fun i ↦ (q i : ℝ)
      have hInt_q : Integrable (fun x ↦ star v ⬝ᵥ (matrixRNDeriv σ θ x *ᵥ v)) θ := by
        have hexp : (fun x ↦ star v ⬝ᵥ (matrixRNDeriv σ θ x *ᵥ v)) =
            fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (v i * v j) * matrixRNDeriv σ θ x i j := by
          funext x
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hexp]
        exact integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            (integrable_matrixRNDeriv_apply σ θ i j).const_mul (v i * v j)
      refine ae_nonneg_of_forall_setIntegral_nonneg hInt_q fun s hs _ ↦ ?_
      rw [← quadForm_apply_eq_setIntegral_matrixRNDeriv hσ hs v]
      exact (hpsd s hs).dotProduct_mulVec_nonneg v
    have hall := ae_all_iff.mpr hrat
    have hdense : DenseRange (fun (q : Fin d → ℚ) (i : Fin d) ↦ (q i : ℝ)) :=
      DenseRange.piMap fun _ ↦ Rat.denseRange_cast
    filter_upwards [hall] with x hx
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_matrixRNDeriv σ θ x)) fun v ↦ ?_
    have hcont : Continuous (fun w : Fin d → ℝ ↦ star w ⬝ᵥ (matrixRNDeriv σ θ x *ᵥ w)) := by
      have hexp : (fun w : Fin d → ℝ ↦ star w ⬝ᵥ (matrixRNDeriv σ θ x *ᵥ w)) =
          fun w ↦ ∑ i : Fin d, ∑ j : Fin d, w i * w j * matrixRNDeriv σ θ x i j := by
        funext w
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp]
      fun_prop
    exact DenseRange.induction_on hdense v (isClosed_le continuous_const hcont) hx

end GoffmanSerrin

end Papers.arxiv_2412_00516
