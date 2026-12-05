module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Lei, Kehui Chen, Haeun Moon, "Least
   Squares Inference for Data with Network Dependency", arXiv:2404.01977 (v1),
   https://arxiv.org/abs/2404.01977v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01977.Assumptions
public import Papers.arxiv_2404_01977.ContrastVariance
public import Papers.arxiv_2404_01977.OlsEstimationRate
public import Papers.arxiv_2404_01977.PopulationCLT
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2404_01977.MatrixSquareRootSlutsky
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Linear-Contrast Central Limit Theorems

Formalization of the population and empirical studentized linear-contrast central limit theorems
from Section 3 of Jing Lei, Kehui Chen, and Haeun Moon, "Least Squares
Inference for Data with Network Dependency" (`arXiv:2404.01977v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2404_01977.popContrastPivot`,
  `Papers.arxiv_2404_01977.empContrastPivot`: population and empirical studentized linear-contrast
  pivots $\sqrt{n} a^{\mathsf{T}} (\hat{\beta}_n - \beta) / \sigma_{a,n}$ and
  $\sqrt{n} a^{\mathsf{T}} (\hat{\beta}_n - \beta) / \hat{\sigma}_{a,n}(m)$.
- `Papers.arxiv_2404_01977.tendstoInDistribution_popContrastPivot`,
  `Papers.arxiv_2404_01977.tendstoInDistribution_empContrastPivot`,
  `Papers.arxiv_2404_01977.tendstoInDistribution_contrast_gaussianReal`,
  `Papers.arxiv_2404_01977.tendstoInDistribution_empContrastPivot_of_tendsto`: linear-contrast
  central limit theorems.

## Source correspondence

From `OLSnetwork.tex` (`arXiv:2404.01977v1`), Section 3
(`\label{eq:var_a}`, lines 359--366):

- `popContrastPivot`, `empContrastPivot`, `tendstoInDistribution_popContrastPivot`,
  `tendstoInDistribution_empContrastPivot`, `tendstoInDistribution_contrast_gaussianReal`,
  `tendstoInDistribution_empContrastPivot_of_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2404_01977

section ContrastCLT

/-- Population studentized contrast pivot
$\sqrt{n} a^{\mathsf{T}} (\hat{\beta}_n - \beta) / \sigma_{a,n}$. -/
noncomputable def popContrastPivot {p n : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (ε Y : ∀ k, Ω k → Fin k → ℝ) (β : Fin p → ℝ) (a : Fin p → ℝ) (ω : Ω n) : ℝ :=
  Real.sqrt n * (a ⬝ᵥ (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)) /
    Real.sqrt (popContrastVar P X ε n a)

/-- Empirical studentized contrast pivot
$\sqrt{n} a^{\mathsf{T}} (\hat{\beta}_n - \beta) / \hat{\sigma}_{a,n}(m)$. -/
noncomputable def empContrastPivot {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (m : ℝ≥0∞) (β : Fin p → ℝ) (a : Fin p → ℝ) (ω : Ω n) : ℝ :=
  Real.sqrt n * (a ⬝ᵥ (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)) /
    Real.sqrt (empContrastVar d X Y m a ω)

lemma popContrastPivot_def {p n : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (ε Y : ∀ k, Ω k → Fin k → ℝ) (β : Fin p → ℝ) (a : Fin p → ℝ) (ω : Ω n) :
    popContrastPivot P X ε Y β a ω =
      Real.sqrt n * (a ⬝ᵥ (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)) /
        Real.sqrt (popContrastVar P X ε n a) := rfl

lemma empContrastPivot_def {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (m : ℝ≥0∞) (β : Fin p → ℝ) (a : Fin p → ℝ) (ω : Ω n) :
    empContrastPivot d X Y m β a ω =
      Real.sqrt n * (a ⬝ᵥ (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)) /
        Real.sqrt (empContrastVar d X Y m a ω) := rfl

private lemma gramMatrix_transpose_eq {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    (ProbabilityTheory.gramMatrix X)ᵀ = ProbabilityTheory.gramMatrix X := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eq]

private lemma mulVec_dotProduct {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin k → ℝ) (y : Fin m → ℝ) :
    (A *ᵥ u) ⬝ᵥ y = u ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma measurable_contrast_numer {p : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (X : ∀ k, Matrix (Fin k) (Fin p) ℝ) {Y : ∀ k, Ω k → Fin k → ℝ} (n : ℕ)
    (hY : ∀ i, Measurable (fun ω ↦ Y n ω i)) (β a : Fin p → ℝ) :
    Measurable (fun ω ↦ Real.sqrt n *
      (a ⬝ᵥ (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β))) := by
  have hEstCont : Continuous (fun y : Fin n → ℝ ↦
      Real.sqrt n *
        (a ⬝ᵥ (((ProbabilityTheory.gramMatrix (X n))⁻¹ *ᵥ ((X n)ᵀ *ᵥ y)) - β))) := by
    refine continuous_const.mul (continuous_const.dotProduct
      (Continuous.sub (continuous_pi fun j ↦ ?_) continuous_const))
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul ?_
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have hEq : (fun ω ↦ Real.sqrt n *
      (a ⬝ᵥ (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β))) =
      (fun y : Fin n → ℝ ↦ Real.sqrt n *
        (a ⬝ᵥ (((ProbabilityTheory.gramMatrix (X n))⁻¹ *ᵥ ((X n)ᵀ *ᵥ y)) - β))) ∘ Y n := by
    ext ω; simp [ProbabilityTheory.multipleOlsEstimate_def]
  rw [hEq]
  exact hEstCont.measurable.comp (measurable_pi_iff.mpr hY)

private lemma contrast_numer_eq_inner_popOlsPivot {p n : ℕ} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {X : ∀ k, Matrix (Fin k) (Fin p) ℝ} {ε Y : ∀ k, Ω k → Fin k → ℝ}
    {β : Fin p → ℝ} {c : ℝ} (hn : 0 < n) (hc : 0 < c)
    (hB : IsBoundedDesignAndMoment P X ε c) (a : Fin p → ℝ) :
    let M : Matrix (Fin p) (Fin p) ℝ := (X n)ᵀ * covMatrix P ε n * X n
    let S : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • M
    let G : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X n)
    let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (CFC.sqrt S *ᵥ (G⁻¹ *ᵥ a))
    ‖u‖ ^ 2 = popContrastVar P X ε n a ∧
      ∀ ω : Ω n,
        Real.sqrt n * (a ⬝ᵥ (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)) =
          ⟪popOlsPivot (n := n) P X ε Y β ω, u⟫ := by
  intro M S G u
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hS_pd : S.PosDef := scaledCovGram_posDef hn hc hB
  have hM_pd : M.PosDef := by
    have hEq : M = (n : ℝ) • S := (smul_inv_smul₀ hnPos.ne' M).symm
    rw [hEq]; exact hS_pd.smul hnPos
  have hGram_pd : (ProbabilityTheory.gramMatrix (X n)).PosDef :=
    gramMatrix_posDef_of_isBoundedDesignAndMoment hn hc hB
  have hGramUnit : IsUnit (ProbabilityTheory.gramMatrix (X n)).det :=
    isUnit_iff_ne_zero.mpr hGram_pd.det_pos.ne'
  have hG_pd : G.PosDef := hGram_pd.smul (inv_pos.mpr hnPos)
  have hGUnit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'
  have hSqrtS_symm : (CFC.sqrt S)ᵀ = CFC.sqrt S :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
  have hSqrtM_symm : (CFC.sqrt M)ᵀ = CFC.sqrt M :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian.eq
  have hInvSqrtM_symm : ((CFC.sqrt M)⁻¹)ᵀ = (CFC.sqrt M)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSqrtM_symm]
  have hGInv_symm : (G⁻¹)ᵀ = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hG_pd.isHermitian.eq]
  have hGramInv : (ProbabilityTheory.gramMatrix (X n))⁻¹ = (n : ℝ)⁻¹ • G⁻¹ := by
    have hEq : (n : ℝ) • G = ProbabilityTheory.gramMatrix (X n) := smul_inv_smul₀ hnPos.ne' _
    have hProd : ((n : ℝ)⁻¹ • G⁻¹) * ProbabilityTheory.gramMatrix (X n) = 1 := by
      rw [← hEq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hnPos.ne',
        one_smul, Matrix.nonsing_inv_mul _ hGUnit]
    calc (ProbabilityTheory.gramMatrix (X n))⁻¹
        = 1 * (ProbabilityTheory.gramMatrix (X n))⁻¹ := (Matrix.one_mul _).symm
      _ = (((n : ℝ)⁻¹ • G⁻¹) * ProbabilityTheory.gramMatrix (X n)) *
            (ProbabilityTheory.gramMatrix (X n))⁻¹ := by rw [hProd]
      _ = (n : ℝ)⁻¹ • G⁻¹ := Matrix.mul_nonsing_inv_cancel_right _ _ hGramUnit
  have hNormSq : ‖u‖ ^ 2 = popContrastVar P X ε n a := by
    have h1 : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have h2 : u.ofLp ⬝ᵥ u.ofLp = (G⁻¹ *ᵥ a) ⬝ᵥ (S *ᵥ (G⁻¹ *ᵥ a)) := by
      dsimp [u]
      calc (CFC.sqrt S *ᵥ (G⁻¹ *ᵥ a)) ⬝ᵥ (CFC.sqrt S *ᵥ (G⁻¹ *ᵥ a))
          = Matrix.vecMul (G⁻¹ *ᵥ a) (CFC.sqrt S) ⬝ᵥ (CFC.sqrt S *ᵥ (G⁻¹ *ᵥ a)) := by
            rw [← Matrix.mulVec_transpose, hSqrtS_symm]
        _ = (G⁻¹ *ᵥ a) ⬝ᵥ ((CFC.sqrt S * CFC.sqrt S) *ᵥ (G⁻¹ *ᵥ a)) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = (G⁻¹ *ᵥ a) ⬝ᵥ (S *ᵥ (G⁻¹ *ᵥ a)) := by
            rw [CFC.sqrt_mul_sqrt_self S hS_pd.posSemidef.nonneg]
    have hMEq : (X n)ᵀ * covMatrix P ε n * X n = (n : ℝ) • S :=
      (smul_inv_smul₀ hnPos.ne' _).symm
    have hMatEq : (ProbabilityTheory.gramMatrix (X n))⁻¹ *
        ((X n)ᵀ * covMatrix P ε n * X n) *
        (ProbabilityTheory.gramMatrix (X n))⁻¹ = (n : ℝ)⁻¹ • (G⁻¹ * S * G⁻¹) := by
      rw [hGramInv, hMEq]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      field_simp [hnPos.ne']
    rw [h1, h2, popContrastVar_def, hMatEq]
    calc (G⁻¹ *ᵥ a) ⬝ᵥ (S *ᵥ (G⁻¹ *ᵥ a))
        = (Matrix.vecMul a G⁻¹) ⬝ᵥ (S *ᵥ (G⁻¹ *ᵥ a)) := by
          rw [← Matrix.mulVec_transpose, hGInv_symm]
      _ = a ⬝ᵥ (G⁻¹ *ᵥ (S *ᵥ (G⁻¹ *ᵥ a))) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = a ⬝ᵥ ((G⁻¹ * S * G⁻¹) *ᵥ a) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (n : ℝ) * (a ⬝ᵥ (((n : ℝ)⁻¹ • (G⁻¹ * S * G⁻¹)) *ᵥ a)) := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hnPos.ne', one_mul]
  refine ⟨hNormSq, fun ω ↦ ?_⟩
  let dβ : Fin p → ℝ := ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β
  have hInvSqrtM : (CFC.sqrt M)⁻¹ = (Real.sqrt n)⁻¹ • (CFC.sqrt S)⁻¹ := by
    have hEq : M = (n : ℝ) • S := (smul_inv_smul₀ hnPos.ne' M).symm
    conv_lhs => rw [hEq]
    exact inv_cfc_sqrt_smul_pos hnPos hS_pd.posSemidef
  have hSqrtS_inv_mul : (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 := hS_pd.inv_cfc_sqrt_mul_cfc_sqrt
  have hGram_mul_GInv :
      ProbabilityTheory.gramMatrix (X n) * G⁻¹ = (n : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    have hEq : ProbabilityTheory.gramMatrix (X n) = (n : ℝ) • G := (smul_inv_smul₀ hnPos.ne' _).symm
    rw [hEq, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hGUnit]
  have hMatId : ProbabilityTheory.gramMatrix (X n) * (CFC.sqrt M)⁻¹ * CFC.sqrt S * G⁻¹ =
      Real.sqrt n • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    calc ProbabilityTheory.gramMatrix (X n) * (CFC.sqrt M)⁻¹ * CFC.sqrt S * G⁻¹
        = ProbabilityTheory.gramMatrix (X n) *
            ((Real.sqrt n)⁻¹ • ((CFC.sqrt S)⁻¹ * CFC.sqrt S)) * G⁻¹ := by
          rw [hInvSqrtM]
          simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
      _ = (Real.sqrt n)⁻¹ • (ProbabilityTheory.gramMatrix (X n) * G⁻¹) := by
          rw [hSqrtS_inv_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = ((Real.sqrt n)⁻¹ * (n : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
          rw [hGram_mul_GInv, smul_smul]
      _ = Real.sqrt n • (1 : Matrix (Fin p) (Fin p) ℝ) := by
          rw [show (Real.sqrt n)⁻¹ * (n : ℝ) = Real.sqrt n by
            calc (Real.sqrt n)⁻¹ * (n : ℝ)
                = (Real.sqrt n)⁻¹ * (Real.sqrt n * Real.sqrt n) := by
                  rw [Real.mul_self_sqrt hnPos.le]
              _ = Real.sqrt n := by field_simp [(Real.sqrt_pos.mpr hnPos).ne']]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, popOlsPivot_def]
  conv_rhs => rw [dotProduct_comm]
  dsimp only [u]
  have hRHS : (((CFC.sqrt M)⁻¹ * ProbabilityTheory.gramMatrix (X n)) *ᵥ dβ) ⬝ᵥ
      (CFC.sqrt S *ᵥ (G⁻¹ *ᵥ a)) =
      dβ ⬝ᵥ ((ProbabilityTheory.gramMatrix (X n) * (CFC.sqrt M)⁻¹ * CFC.sqrt S * G⁻¹) *ᵥ a) := by
    calc (((CFC.sqrt M)⁻¹ * ProbabilityTheory.gramMatrix (X n)) *ᵥ dβ) ⬝ᵥ
          (CFC.sqrt S *ᵥ (G⁻¹ *ᵥ a))
        = dβ ⬝ᵥ ((((CFC.sqrt M)⁻¹ * ProbabilityTheory.gramMatrix (X n))ᵀ * CFC.sqrt S * G⁻¹) *ᵥ
            a) := by
          rw [mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dβ ⬝ᵥ ((ProbabilityTheory.gramMatrix (X n) * (CFC.sqrt M)⁻¹ * CFC.sqrt S * G⁻¹) *ᵥ
            a) := by
          rw [Matrix.transpose_mul, gramMatrix_transpose_eq (X n), hInvSqrtM_symm]
  change Real.sqrt n * (a ⬝ᵥ dβ) =
    (((CFC.sqrt M)⁻¹ * ProbabilityTheory.gramMatrix (X n)) *ᵥ dβ) ⬝ᵥ
      (CFC.sqrt S *ᵥ (G⁻¹ *ᵥ a))
  rw [hRHS, hMatId, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_comm]

/-- Population studentized contrast central limit theorem: for any nonzero contrast vector
$a \ne 0$, under bounded design and error moments, exponential correlation decay, sub-exponential
neighborhood growth, and $2 c_1 < \log(\rho^{-1})$,
$\sqrt{n} a^{\mathsf{T}} (\hat{\beta}_n - \beta) / \sigma_{a,n} \rightsquigarrow
\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_popContrastPivot
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε Y : ∀ n, Ω n → Fin n → ℝ} {β : Fin p → ℝ} {ρ c c₁ : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hd : ∀ n, IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω) {a : Fin p → ℝ} (ha : a ≠ 0) :
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) (ω : Ω n) ↦ popContrastPivot (n := n) P X ε Y β a ω)
      Filter.atTop (id : ℝ → ℝ) P (ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨r₀, _⟩ := Function.ne_iff.mp ha
  obtain ⟨σLo, _, hσLo_pos, _, hBd⟩ :=
    popContrastVar_pos_bounds hc hc₁ hρ hRate hd hB hD hN ha
  let u : ℕ → EuclideanSpace ℝ (Fin p) := fun n ↦
    if hn : 0 < n then
      WithLp.toLp 2 (CFC.sqrt ((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n)) *ᵥ
        (((n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X n))⁻¹ *ᵥ a))
    else PiLp.single 2 r₀ (1 : ℝ)
  let α : ℕ → EuclideanSpace ℝ (Fin p) := fun n ↦ (‖u n‖)⁻¹ • u n
  have hu_eq : ∀ n, 0 < n → u n =
      WithLp.toLp 2 (CFC.sqrt ((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n)) *ᵥ
        (((n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X n))⁻¹ *ᵥ a)) := fun n hn ↦ by
    simp only [u, hn, ↓reduceDIte]
  have hu_pos : ∀ n : ℕ, 0 < ‖u n‖ := fun n ↦ by
    by_cases hn : 0 < n
    · have hNormSq :=
        (contrast_numer_eq_inner_popOlsPivot (Y := Y) (β := β) hn hc hB a).1
      have hSqPos : 0 < ‖u n‖ ^ 2 := by
        rw [hu_eq n hn, hNormSq]
        exact hσLo_pos.trans_le (hBd n hn).1
      exact lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by nlinarith [h.symm])
    · have hu0 : u n = PiLp.single 2 r₀ (1 : ℝ) := by simp only [u, hn, ↓reduceDIte]
      rw [hu0, PiLp.norm_single]
      norm_num
  have hα : ∀ n : ℕ, ‖α n‖ = 1 := fun n ↦ by
    simp only [α, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hu_pos n).ne'
  have hInner := tendstoInDistribution_inner_popOlsPivot hc hc₁ hρ hRate hd hB hD hN hY α hα
  have hPivotMeas : ∀ n, AEMeasurable (popContrastPivot (n := n) P X ε Y β a) (P n) := fun n ↦
    ((measurable_contrast_numer X n (measurable_linearModelY X β hB.measurable hY n)
      β a).div_const _).aemeasurable
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hInner hPivotMeas
    fun δ hδ ↦ ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hRep := contrast_numer_eq_inner_popOlsPivot (Y := Y) (β := β) hn hc hB a
  have hNormEq : ‖u n‖ = Real.sqrt (popContrastVar P X ε n a) := by
    rw [← Real.sqrt_sq (norm_nonneg (u n)), hu_eq n hn, hRep.1]
  have hEq : ∀ ω : Ω n,
      popContrastPivot (n := n) P X ε Y β a ω = ⟪popOlsPivot (n := n) P X ε Y β ω, α n⟫ := by
    intro ω
    rw [popContrastPivot_def, hRep.2 ω, ← hu_eq n hn, ← hNormEq]
    simp [α, inner_smul_right, div_eq_inv_mul]
  simp_rw [hEq, dist_self]
  have hEmpty : {ω : Ω n | δ ≤ 0} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ not_le_of_gt hδ h
  simp [hEmpty]

/-- Empirical studentized contrast central limit theorem: for any nonzero contrast vector
$a \ne 0$, under bounded design and error moments, exponential correlation decay, sub-exponential
neighborhood growth, and $2 c_1 < \log(\rho^{-1})$ with $m_n = C \log n$,
$\sqrt{n} a^{\mathsf{T}} (\hat{\beta}_n - \beta) / \hat{\sigma}_{a,n}(m_n) \rightsquigarrow
\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_empContrastPivot
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε Y : ∀ n, Ω n → Fin n → ℝ} {β : Fin p → ℝ} {ρ c c₁ : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hd : ∀ n, IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω) {a : Fin p → ℝ} (ha : a ≠ 0) :
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) (ω : Ω n) ↦
        empContrastPivot (n := n) d X Y (truncRadius ρ c₁ n : ℝ≥0∞) β a ω)
      Filter.atTop (id : ℝ → ℝ) P (ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨σLo, _, hσLo_pos, _, hBd⟩ :=
    popContrastVar_pos_bounds hc hc₁ hρ hRate hd hB hD hN ha
  have hPopPivot := tendstoInDistribution_popContrastPivot hc hc₁ hρ hRate hd hB hD hN hY ha
  let s : ∀ n, Ω n → ℝ := fun n ω ↦
    Real.sqrt (empContrastVar (n := n) d X Y (truncRadius ρ c₁ n : ℝ≥0∞) a ω) /
      Real.sqrt (popContrastVar P X ε n a)
  have hs_meas : ∀ n, AEMeasurable (s n) (P n) := fun n ↦
    (((measurable_empContrastVar d X n (measurable_linearModelY X β hB.measurable hY n)
      (truncRadius ρ c₁ n : ℝ≥0∞) a).sqrt).div_const _).aemeasurable
  have hs_prob : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ |s n ω - 1|}) atTop (𝓝 0) := by
    intro δ hδ
    have hVarLim := tendstoInMeasure_empContrastVar_sub_popContrastVar
      hc hc₁ hρ hRate hd hB hD hN hY a (δ * σLo) (mul_pos hδ hσLo_pos)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hVarLim
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    set x : ℝ := empContrastVar (n := n) d X Y (truncRadius ρ c₁ n : ℝ≥0∞) a ω
    set y : ℝ := popContrastVar P X ε n a
    have hyLo : σLo ≤ y := (hBd n hn).1
    have hyPos : 0 < y := hσLo_pos.trans_le hyLo
    have hSqrtYPos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hyPos
    have hAbsLe : |Real.sqrt x / Real.sqrt y - 1| ≤ |x - y| / σLo := by
      by_cases hx : 0 ≤ x
      · have hEq1 :
            |Real.sqrt x / Real.sqrt y - 1| = |Real.sqrt x - Real.sqrt y| / Real.sqrt y := by
          rw [show Real.sqrt x / Real.sqrt y - 1 = (Real.sqrt x - Real.sqrt y) / Real.sqrt y by
            field_simp [hSqrtYPos.ne'], abs_div, abs_of_pos hSqrtYPos]
        have hEq2 : |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) = |x - y| := by
          rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg x) hSqrtYPos.le), ← abs_mul]
          congr 1
          calc (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y)
              = Real.sqrt x ^ 2 - Real.sqrt y ^ 2 := by ring
            _ = x - y := by rw [Real.sq_sqrt hx, Real.sq_sqrt hyPos.le]
        have hStep : Real.sqrt y * |Real.sqrt x - Real.sqrt y| ≤ |x - y| := by
          calc Real.sqrt y * |Real.sqrt x - Real.sqrt y|
              ≤ (Real.sqrt x + Real.sqrt y) * |Real.sqrt x - Real.sqrt y| :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg x))
                  (abs_nonneg _)
            _ = |x - y| := by rw [mul_comm, hEq2]
        have hYdiv : |Real.sqrt x - Real.sqrt y| / Real.sqrt y ≤ |x - y| / y := by
          rw [div_le_div_iff₀ hSqrtYPos hyPos]
          calc |Real.sqrt x - Real.sqrt y| * y
              = (Real.sqrt y * |Real.sqrt x - Real.sqrt y|) * Real.sqrt y := by
                conv_lhs => rhs; rw [← Real.mul_self_sqrt hyPos.le]
                ring
            _ ≤ |x - y| * Real.sqrt y := mul_le_mul_of_nonneg_right hStep hSqrtYPos.le
        rw [hEq1]
        exact hYdiv.trans (div_le_div_of_nonneg_left (abs_nonneg _) hσLo_pos hyLo)
      · have hxLt : x < 0 := lt_of_not_ge hx
        have hSqrtX0 : Real.sqrt x = 0 := Real.sqrt_eq_zero_of_nonpos hxLt.le
        have hDiffGt : σLo < |x - y| := by
          rw [abs_of_neg (sub_neg.mpr (hxLt.trans hyPos))]
          linarith
        have hVal : |Real.sqrt x / Real.sqrt y - 1| = 1 := by simp [hSqrtX0]
        rw [hVal]
        exact (one_le_div hσLo_pos).mpr hDiffGt.le
    have hMul : δ * σLo ≤ |s n ω - 1| * σLo := mul_le_mul_of_nonneg_right hω hσLo_pos.le
    exact hMul.trans ((le_div_iff₀ hσLo_pos).mp hAbsLe)
  have hDiv := MeasureTheory.TendstoInDistribution.div_of_tendsto_measure_abs_sub_ge
    one_ne_zero hPopPivot hs_meas hs_prob
  have hDivId : MeasureTheory.TendstoInDistribution (fun (n : ℕ) (ω : Ω n) ↦
      popContrastPivot P X ε Y β a ω / s n ω) Filter.atTop (id : ℝ → ℝ) P
      (ProbabilityTheory.gaussianReal 0 1) := by
    simpa only [div_one] using hDiv
  have hEmpMeas : ∀ n, AEMeasurable
      (empContrastPivot (n := n) d X Y (truncRadius ρ c₁ n : ℝ≥0∞) β a) (P n) := fun n ↦
    ((measurable_contrast_numer X n (measurable_linearModelY X β hB.measurable hY n) β a).div
      ((measurable_empContrastVar d X n (measurable_linearModelY X β hB.measurable hY n)
        (truncRadius ρ c₁ n : ℝ≥0∞) a).sqrt)).aemeasurable
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hDivId hEmpMeas
    fun δ hδ ↦ ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hyPos : 0 < popContrastVar P X ε n a := hσLo_pos.trans_le (hBd n hn).1
  have hSqrtYNe : Real.sqrt (popContrastVar P X ε n a) ≠ 0 := (Real.sqrt_pos.mpr hyPos).ne'
  have hEq : ∀ ω : Ω n,
      empContrastPivot (n := n) d X Y (truncRadius ρ c₁ n : ℝ≥0∞) β a ω =
        popContrastPivot (n := n) P X ε Y β a ω / s n ω := fun ω ↦ by
    simp only [empContrastPivot_def, popContrastPivot_def, s]
    rw [div_div_div_cancel_right₀ hSqrtYNe]
  simp_rw [hEq, dist_self]
  have hEmpty : {ω : Ω n | δ ≤ 0} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ not_le_of_gt hδ h
  simp [hEmpty]

/-- Limiting-variance linear-contrast central limit theorem: when the contrast variance
$\sigma_{a,n}^2 = \text{popContrastVar } P X \varepsilon n a$ converges to $\sigma_a^2$ as
$n \to \infty$, $\sqrt{n} a^{\mathsf{T}} (\hat{\beta}_n - \beta) \rightsquigarrow
\mathcal{N}(0, \sigma_a^2)$. -/
theorem tendstoInDistribution_contrast_gaussianReal
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε Y : ∀ n, Ω n → Fin n → ℝ} {β : Fin p → ℝ} {ρ c c₁ σSq : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hd : ∀ n, IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω) {a : Fin p → ℝ} (ha : a ≠ 0)
    (hVarLim : Tendsto (fun n ↦ popContrastVar P X ε n a) atTop (𝓝 σSq)) :
    0 < σSq ∧ MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) (ω : Ω n) ↦
        Real.sqrt n * (a ⬝ᵥ (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)))
      Filter.atTop (id : ℝ → ℝ) P (ProbabilityTheory.gaussianReal 0 (Real.toNNReal σSq)) := by
  obtain ⟨σLo, _, hσLo_pos, _, hBd⟩ :=
    popContrastVar_pos_bounds hc hc₁ hρ hRate hd hB hD hN ha
  have hσSq_ge : σLo ≤ σSq :=
    ge_of_tendsto hVarLim (eventually_atTop.mpr ⟨1, fun n hn ↦ (hBd n hn).1⟩)
  have hσSq_pos : 0 < σSq := hσLo_pos.trans_le hσSq_ge
  refine ⟨hσSq_pos, ?_⟩
  let σ : ℝ := Real.sqrt σSq
  have hPopPivot := tendstoInDistribution_popContrastPivot hc hc₁ hρ hRate hd hB hD hN hY ha
  let s : ∀ n, Ω n → ℝ := fun n _ ↦ Real.sqrt (popContrastVar P X ε n a)
  have hs_lim : Tendsto (fun n ↦ Real.sqrt (popContrastVar P X ε n a)) atTop (𝓝 σ) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp hVarLim
  have hs_prob : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (s n ω) σ}) atTop (𝓝 0) := by
    intro δ hδ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs_lim.eventually (Metric.ball_mem_nhds σ hδ)] with n hn
    have hEmpty : {ω : Ω n | δ ≤ dist (s n ω) σ} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hω ↦ not_le_of_gt (Metric.mem_ball.mp hn) hω
    simp [hEmpty]
  have hMul := hPopPivot.continuous_comp_prodMk_of_tendsto_measure_dist_ge (c := σ)
    (g := fun q : ℝ × ℝ ↦ q.2 * q.1) (continuous_snd.mul continuous_fst)
    (fun _ ↦ aemeasurable_const) hs_prob
  have hLaw : ProbabilityTheory.HasLaw (fun z : ℝ ↦ σ * z)
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal σSq))
      (ProbabilityTheory.gaussianReal 0 1) := by
    have h := ProbabilityTheory.gaussianReal_const_mul
      (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.gaussianReal 0 1)) σ
    have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1 = Real.toNNReal σSq := by
      ext
      simp only [mul_one, NNReal.coe_mk, Real.coe_toNNReal σSq hσSq_pos.le, σ]
      exact Real.sq_sqrt hσSq_pos.le
    rwa [mul_zero, hv] at h
  have hMulLaw : MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) (ω : Ω n) ↦ s n ω * popContrastPivot P X ε Y β a ω) Filter.atTop (id : ℝ → ℝ) P
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal σSq)) := by
    refine ⟨hMul.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hMapEq : (ProbabilityTheory.gaussianReal 0 1).map (fun z : ℝ ↦ σ * z) =
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal σSq)).map id :=
      hLaw.map_eq.trans Measure.map_id.symm
    have hPmEq : (⟨(ProbabilityTheory.gaussianReal 0 1).map (fun z : ℝ ↦ σ * z),
          inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(ProbabilityTheory.gaussianReal 0 (Real.toNNReal σSq)).map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective hMapEq
    exact hPmEq ▸ hMul.tendsto
  have hNumerMeas : ∀ n : ℕ, AEMeasurable (fun ω ↦ Real.sqrt n *
      (a ⬝ᵥ (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β))) (P n) := fun n ↦
    (measurable_contrast_numer X n (measurable_linearModelY X β hB.measurable hY n)
      β a).aemeasurable
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hMulLaw hNumerMeas
    fun δ hδ ↦ ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hyPos : 0 < popContrastVar P X ε n a := hσLo_pos.trans_le (hBd n hn).1
  have hSqrtYNe : Real.sqrt (popContrastVar P X ε n a) ≠ 0 := (Real.sqrt_pos.mpr hyPos).ne'
  have hEq : ∀ ω : Ω n,
      Real.sqrt n * (a ⬝ᵥ (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)) =
        s n ω * popContrastPivot P X ε Y β a ω := fun ω ↦ by
    simp only [s, popContrastPivot_def]
    exact (mul_div_cancel₀ _ hSqrtYNe).symm
  simp_rw [hEq, dist_self]
  have hEmpty : {ω : Ω n | δ ≤ 0} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ not_le_of_gt hδ h
  simp [hEmpty]

/-- Studentized contrast CLT via `ProbabilityTheory.tendstoInDistribution_div_gaussianReal_std`
when `popContrastVar P X ε n a → σSq`. -/
theorem tendstoInDistribution_empContrastPivot_of_tendsto
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε Y : ∀ n, Ω n → Fin n → ℝ} {β : Fin p → ℝ} {ρ c c₁ σSq : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hd : ∀ n, IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω) {a : Fin p → ℝ} (ha : a ≠ 0)
    (hVarLim : Tendsto (fun n ↦ popContrastVar P X ε n a) atTop (𝓝 σSq)) :
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) (ω : Ω n) ↦
        empContrastPivot (n := n) d X Y (truncRadius ρ c₁ n : ℝ≥0∞) β a ω)
      Filter.atTop (id : ℝ → ℝ) P (ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨hσSq_pos, hNumer⟩ :=
    tendstoInDistribution_contrast_gaussianReal hc hc₁ hρ hRate hd hB hD hN hY ha hVarLim
  let vSqrt : ℝ≥0 := ⟨Real.sqrt σSq ^ 2, sq_nonneg (Real.sqrt σSq)⟩
  have hEqSqrt : vSqrt = Real.toNNReal σSq := by
    apply NNReal.eq
    change Real.sqrt σSq ^ 2 = (Real.toNNReal σSq : ℝ)
    rw [Real.coe_toNNReal σSq hσSq_pos.le]
    exact Real.sq_sqrt hσSq_pos.le
  have hNumer' : MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) (ω : Ω n) ↦
        Real.sqrt n * (a ⬝ᵥ (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)))
      Filter.atTop (id : ℝ → ℝ) P (ProbabilityTheory.gaussianReal 0 vSqrt) := by
    simpa only [hEqSqrt] using hNumer
  have hSMeas : ∀ n, AEMeasurable (fun ω ↦
      Real.sqrt (empContrastVar (n := n) d X Y (truncRadius ρ c₁ n : ℝ≥0∞) a ω)) (P n) := fun n ↦
    ((measurable_empContrastVar d X n (measurable_linearModelY X β hB.measurable hY n)
      (truncRadius ρ c₁ n : ℝ≥0∞) a).sqrt).aemeasurable
  have hSProb : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω |
      δ ≤ |Real.sqrt (empContrastVar (n := n) d X Y (truncRadius ρ c₁ n : ℝ≥0∞) a ω) -
        Real.sqrt σSq|}) atTop (𝓝 0) := by
    intro δ hδ
    have hSqrtSigmaPos : 0 < Real.sqrt σSq := Real.sqrt_pos.mpr hσSq_pos
    have hVarLim' := tendstoInMeasure_empContrastVar_sub_popContrastVar
      hc hc₁ hρ hRate hd hB hD hN hY a (δ * Real.sqrt σSq / 2) (by positivity)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hVarLim'
    filter_upwards [eventually_ge_atTop 1,
      Metric.tendsto_nhds.mp hVarLim (δ * Real.sqrt σSq / 2) (by positivity)] with n _ hDetY
    rw [Real.dist_eq] at hDetY
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    set x : ℝ := empContrastVar (n := n) d X Y (truncRadius ρ c₁ n : ℝ≥0∞) a ω
    set y : ℝ := popContrastVar P X ε n a
    have hAbsSq : |Real.sqrt x - Real.sqrt σSq| * Real.sqrt σSq ≤ |x - σSq| := by
      by_cases hx : 0 ≤ x
      · have hId : |Real.sqrt x - Real.sqrt σSq| * (Real.sqrt x + Real.sqrt σSq) = |x - σSq| := by
          rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg x) hSqrtSigmaPos.le), ← abs_mul]
          congr 1
          calc (Real.sqrt x - Real.sqrt σSq) * (Real.sqrt x + Real.sqrt σSq)
              = Real.sqrt x ^ 2 - Real.sqrt σSq ^ 2 := by ring
            _ = x - σSq := by rw [Real.sq_sqrt hx, Real.sq_sqrt hσSq_pos.le]
        calc |Real.sqrt x - Real.sqrt σSq| * Real.sqrt σSq
            ≤ |Real.sqrt x - Real.sqrt σSq| * (Real.sqrt x + Real.sqrt σSq) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg x)) (abs_nonneg _)
          _ = |x - σSq| := hId
      · have hxLt : x < 0 := lt_of_not_ge hx
        have hSqrtX0 : Real.sqrt x = 0 := Real.sqrt_eq_zero_of_nonpos hxLt.le
        rw [hSqrtX0, zero_sub, abs_neg, abs_of_pos hSqrtSigmaPos,
          Real.mul_self_sqrt hσSq_pos.le, abs_of_neg (sub_neg.mpr (hxLt.trans hσSq_pos))]
        linarith
    have hYDiff : |Real.sqrt x - Real.sqrt σSq| * Real.sqrt σSq ≤ |x - y| + |y - σSq| :=
      hAbsSq.trans (by simpa [sub_add_sub_cancel] using abs_add_le (x - y) (y - σSq))
    have hMul : δ * Real.sqrt σSq ≤ |Real.sqrt x - Real.sqrt σSq| * Real.sqrt σSq :=
      mul_le_mul_of_nonneg_right hω hSqrtSigmaPos.le
    linarith
  exact ProbabilityTheory.tendstoInDistribution_div_gaussianReal_std (Real.sqrt_pos.mpr hσSq_pos)
    hNumer' ProbabilityTheory.HasLaw.id ProbabilityTheory.HasLaw.id hSMeas hSProb

end ContrastCLT

end Papers.arxiv_2404_01977
