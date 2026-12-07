module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man-Chung Yue, Yves Rychener, Daniel Kuhn,
   Viet Anh Nguyen, "A Geometric Unification of Distributionally Robust Covariance Estimators:
   Shrinking the Spectrum by Inflating the Ambiguity Set", arXiv:2405.20124 (v3),
   https://arxiv.org/abs/2405.20124. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2405_20124.Divergences
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Moments.Covariance

/-!
# Distributionally Robust Equivalence, Gaussian KL Divergence, and Gaussian Wasserstein Distance

This module formalizes:
1. The exact equivalence between the distributionally robust covariance optimization problem over
   centered finite-second-moment probability measures (`MeasureAmbiguitySet`, `droObj`, `IsDroOpt`)
   and the covariance matrix minimax problem (`primalObj`, `IsPrimalOpt`), together with the
   nominal covariance estimation problem and the singleton collapse at radius $\varepsilon = 0$;
2. Lemma `\label{lem:KL-Gauss}` identifying `InformationTheory.klDiv` between zero-mean
   non-degenerate multivariate Gaussians with `matrixDiv .kl`, plus the asymmetry calculation for
   $(\Sigma, 2\Sigma)$ vs $(2\Sigma, \Sigma)$ and counterexamples for the errata in
   `\label{def:KL}` (`main.tex:452`) and `main.tex:461`;
3. Lemma `\label{lem:WS-Gauss}` identifying the squared 2-Wasserstein distance
   `TauCeti.wassersteinEDist 2` between zero-mean multivariate Gaussians with
   `matrixDiv .wasserstein` for all positive semidefinite covariance matrices.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_20124.MeasureAmbiguitySet`, `Papers.arxiv_2405_20124.droLoss`,
  `Papers.arxiv_2405_20124.droObj`, `Papers.arxiv_2405_20124.IsDroOpt`,
  `Papers.arxiv_2405_20124.nominal_cse_unique_opt`,
  `Papers.arxiv_2405_20124.droObj_eq_primalObj`,
  `Papers.arxiv_2405_20124.isDroOpt_iff_isPrimalOpt`,
  `Papers.arxiv_2405_20124.covMatrix_eq_of_mem_measureAmbiguitySet_zero`:
  measure-theoretic DRO formulation and exact equivalence with `\eqref{eq:CSE}`.
- `Papers.arxiv_2405_20124.lem_KL_Gauss`, `Papers.arxiv_2405_20124.kl_asymmetry_example`,
  `Papers.arxiv_2405_20124.erratum_def_KL_integral_measure_counterexample`:
  Gaussian KL divergence formula, asymmetry identities, and errata counterexamples.
- `Papers.arxiv_2405_20124.lem_WS_Gauss`:
  Gaussian squared 2-Wasserstein divergence formula on positive semidefinite matrices.

## Source correspondence

- `main.tex`: Section 1 (`\eqref{eq:nominal}`,
  `\eqref{eq:uncertainty-set}`, `\eqref{eq:dro}`), Section 2 (`\eqref{eq:CSE}`), Section 4.1
  (`\label{def:KL}`, lines 451–464), and Section 4.2
  (`\label{lem:WS-Gauss}`, lines 496–510).

## Formalization Notes

- In Definition `\label{def:KL}` (`main.tex:452`), the KL divergence $\mathrm{KL}(\mathbb{P}_1 \|
  \mathbb{P}_2)$ is written as $\int \log(\mathrm{d}\mathbb{P}_1/\mathrm{d}\mathbb{P}_2) \,
  \mathrm{d}\mathbb{P}_2$ instead of integrating against $\mathrm{d}\mathbb{P}_1$. Using
  $\mathrm{d}\mathbb{P}_2$ evaluates to $-\mathrm{KL}(\mathbb{P}_2 \| \mathbb{P}_1) < 0$ on
  $\mathcal{N}(0, 1)$ vs $\mathcal{N}(0, 2)$ (`erratum_def_KL_integral_measure_counterexample`).
- On `main.tex:461`, the explicit evaluations of $D_{\mathrm{KL}}(\Sigma, 2\Sigma)$ and
  $D_{\mathrm{KL}}(2\Sigma, \Sigma)$ are swapped: the definition from Table 1 evaluates to
  $D_{\mathrm{KL}}(\Sigma, 2\Sigma) = \frac{p}{2}(\log 2 - \frac{1}{2}) \approx 0.1p$ and
  $D_{\mathrm{KL}}(2\Sigma, \Sigma) = \frac{p}{2}(1 - \log 2) \approx 0.15p$
  (`kl_asymmetry_example`, `erratum_def_KL_integral_measure_counterexample`).
-/

public section

namespace Papers.arxiv_2405_20124

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix RealInnerProductSpace

noncomputable section

/-! ### 1. Measure-Theoretic DRO Equivalence (`eq:nominal`, `eq:dro` ↔ `eq:CSE`) -/

section DROEquivalence

variable {p : ℕ}

/-- Measure-theoretic distributional ambiguity set
$\mathbb{U}_\varepsilon(\widehat{\Sigma}) = \{ \mathbb{Q} : \mathbb{Q} \sim (0, \Sigma),\;
D(\Sigma, \widehat{\Sigma}) \le \varepsilon \}$ of centered probability measures on
$\mathbb{R}^p$ with finite second moment whose covariance matrix lies in the divergence ball. -/
def MeasureAmbiguitySet (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin p))) :=
  {Q | IsProbabilityMeasure Q ∧ MemLp id 2 Q ∧ (∫ x, x ∂Q = 0) ∧
    D (TauCeti.covMatrix Q) Shat ≤ (ε : WithTop ℝ)}

theorem measureAmbiguitySet_def (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) :
    MeasureAmbiguitySet D Shat ε =
      {Q | IsProbabilityMeasure Q ∧ MemLp id 2 Q ∧ (∫ x, x ∂Q = 0) ∧
        D (TauCeti.covMatrix Q) Shat ≤ (ε : WithTop ℝ)} := by rfl

theorem mem_measureAmbiguitySet_iff {D : MatrixDiv p} {Shat : Matrix (Fin p) (Fin p) ℝ}
    {ε : ℝ} {Q : Measure (EuclideanSpace ℝ (Fin p))} :
    Q ∈ MeasureAmbiguitySet D Shat ε ↔
      IsProbabilityMeasure Q ∧ MemLp id 2 Q ∧ (∫ x, x ∂Q = 0) ∧
        D (TauCeti.covMatrix Q) Shat ≤ (ε : WithTop ℝ) := Iff.rfl

/-- Expected quadratic prediction loss $\mathrm{Tr}(X^2) - 2\,\mathbb{E}_{\mathbb{Q}}[\xi^\top
X \xi]$ under a distribution $\mathbb{Q}$ on $\mathbb{R}^p$. -/
def droLoss (X : Matrix (Fin p) (Fin p) ℝ) (Q : Measure (EuclideanSpace ℝ (Fin p))) : ℝ :=
  (X * X).trace - 2 * ∫ x : EuclideanSpace ℝ (Fin p), ⟪x, X.toEuclideanLin x⟫ ∂Q

theorem droLoss_def (X : Matrix (Fin p) (Fin p) ℝ) (Q : Measure (EuclideanSpace ℝ (Fin p))) :
    droLoss X Q =
      (X * X).trace - 2 * ∫ x : EuclideanSpace ℝ (Fin p), ⟪x, X.toEuclideanLin x⟫ ∂Q := by rfl

/-- Worst-case DRO objective $\sup_{\mathbb{Q} \in \mathbb{U}_\varepsilon(\widehat{\Sigma})}
\big(\mathrm{Tr}(X^2) - 2\,\mathbb{E}_{\mathbb{Q}}[\xi^\top X \xi]\big)$. -/
def droObj (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ)
    (X : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  sSup (droLoss X '' MeasureAmbiguitySet D Shat ε)

theorem droObj_def (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ)
    (X : Matrix (Fin p) (Fin p) ℝ) :
    droObj D Shat ε X = sSup (droLoss X '' MeasureAmbiguitySet D Shat ε) := by rfl

/-- Optimality predicate for the measure-theoretic DRO problem `\eqref{eq:dro}`. -/
def IsDroOpt (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ)
    (X : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  X.PosSemidef ∧ IsMinOn (droObj D Shat ε) {X | X.PosSemidef} X

theorem isDroOpt_def (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ)
    (X : Matrix (Fin p) (Fin p) ℝ) :
    IsDroOpt D Shat ε X ↔ X.PosSemidef ∧ IsMinOn (droObj D Shat ε) {X | X.PosSemidef} X := Iff.rfl

/-- For any centered probability measure `Q` with finite second moment, `droLoss X Q` depends on
`Q` solely through `TauCeti.covMatrix Q` and coincides with `cseLoss (TauCeti.covMatrix Q) X`. -/
theorem droLoss_eq_cseLoss {Q : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure Q]
    (hMem : MemLp id 2 Q) (hMean : ∫ x, x ∂Q = 0) (X : Matrix (Fin p) (Fin p) ℝ) :
    droLoss X Q = cseLoss (TauCeti.covMatrix Q) X := by
  have htr := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix Q hMem X
  rw [hMean] at htr
  simp only [sub_zero] at htr
  have hcomm : ∫ x : EuclideanSpace ℝ (Fin p), ⟪x, X.toEuclideanLin x⟫ ∂Q =
      ∫ x : EuclideanSpace ℝ (Fin p), ⟪X.toEuclideanLin x, x⟫ ∂Q :=
    integral_congr_ae (ae_of_all Q fun x ↦ by dsimp only; exact real_inner_comm _ x)
  rw [droLoss_def, cseLoss_def, hcomm, htr, Matrix.trace_mul_comm X (TauCeti.covMatrix Q)]

/-- Nominal covariance estimation problem `\eqref{eq:nominal}`: for any centered probability
measure `Qhat` with finite second moment, `TauCeti.covMatrix Qhat` is the unique positive
semidefinite minimizer of `X ↦ droLoss X Qhat`. -/
theorem nominal_cse_unique_opt {Qhat : Measure (EuclideanSpace ℝ (Fin p))}
    [IsProbabilityMeasure Qhat] (hMem : MemLp id 2 Qhat) (hMean : ∫ x, x ∂Qhat = 0)
    (X : Matrix (Fin p) (Fin p) ℝ) :
    (X.PosSemidef ∧ IsMinOn (fun Y ↦ droLoss Y Qhat) {Y | Y.PosSemidef} X) ↔
      X = TauCeti.covMatrix Qhat := by
  have hShat : (TauCeti.covMatrix Qhat).PosSemidef := TauCeti.posSemidef_covMatrix Qhat hMem
  constructor
  · rintro ⟨hX, hmin⟩
    have hle : droLoss X Qhat ≤ droLoss (TauCeti.covMatrix Qhat) Qhat := hmin hShat
    rw [droLoss_eq_cseLoss hMem hMean, droLoss_eq_cseLoss hMem hMean] at hle
    exact (cseLoss_eq_self_iff hShat hX).mp (le_antisymm hle (cseLoss_self_le hShat hX))
  · rintro rfl
    refine ⟨hShat, fun Y hY ↦ ?_⟩
    change droLoss (TauCeti.covMatrix Qhat) Qhat ≤ droLoss Y Qhat
    rw [droLoss_eq_cseLoss hMem hMean, droLoss_eq_cseLoss hMem hMean]
    exact cseLoss_self_le hShat hY

/-- Exact equality between the set of DRO losses over `MeasureAmbiguitySet D Shat ε` and the set
of matrix losses over `UncertaintySet D Shat ε`. -/
theorem droLoss_image_eq_cseLoss_image (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ)
    (ε : ℝ) (X : Matrix (Fin p) (Fin p) ℝ) :
    droLoss X '' MeasureAmbiguitySet D Shat ε =
      (fun S ↦ cseLoss S X) '' UncertaintySet D Shat ε := by
  ext r
  constructor
  · rintro ⟨Q, ⟨hProb, hMem, hMean, hDiv⟩, rfl⟩
    refine ⟨TauCeti.covMatrix Q, ⟨TauCeti.posSemidef_covMatrix Q hMem, hDiv⟩, ?_⟩
    exact (droLoss_eq_cseLoss hMem hMean X).symm
  · rintro ⟨S, ⟨hS, hDiv⟩, rfl⟩
    let Q := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S
    have hMean : ∫ x, x ∂Q = 0 := integral_id_multivariateGaussian
    have hCov : TauCeti.covMatrix Q = S := TauCeti.Probability.covMatrix_multivariateGaussian 0 hS
    refine ⟨Q, ⟨inferInstance, IsGaussian.memLp_two_id, hMean, hCov ▸ hDiv⟩, ?_⟩
    rw [droLoss_eq_cseLoss IsGaussian.memLp_two_id hMean X, hCov]

/-- Equivalence of the worst-case objectives of `\eqref{eq:dro}` and `\eqref{eq:CSE}`. -/
theorem droObj_eq_primalObj (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ)
    (X : Matrix (Fin p) (Fin p) ℝ) :
    droObj D Shat ε X = primalObj D Shat ε X := by
  rw [droObj_def, primalObj_def, droLoss_image_eq_cseLoss_image]

/-- Equivalence between optimal solutions of the measure-theoretic DRO problem `\eqref{eq:dro}`
and the matrix covariance estimation problem `\eqref{eq:CSE}`. -/
theorem isDroOpt_iff_isPrimalOpt (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ)
    (X : Matrix (Fin p) (Fin p) ℝ) :
    IsDroOpt D Shat ε X ↔ IsPrimalOpt D Shat ε X := by
  refine ⟨fun ⟨hX, hmin⟩ ↦ ⟨hX, fun Y hY ↦ ?_⟩, fun ⟨hX, hmin⟩ ↦ ⟨hX, fun Y hY ↦ ?_⟩⟩
  · have h : droObj D Shat ε X ≤ droObj D Shat ε Y := hmin hY
    rwa [droObj_eq_primalObj, droObj_eq_primalObj] at h
  · have h : primalObj D Shat ε X ≤ primalObj D Shat ε Y := hmin hY
    change droObj D Shat ε X ≤ droObj D Shat ε Y
    rwa [droObj_eq_primalObj, droObj_eq_primalObj]

/-- At radius $\varepsilon = 0$, every centered finite-second-moment probability measure in the
ambiguity set has covariance matrix equal to $\widehat{\Sigma}$. -/
theorem covMatrix_eq_of_mem_measureAmbiguitySet_zero {D : MatrixDiv p} {d : GenDiv}
    (hSpec : SpectralDivergence D d) {Shat : Matrix (Fin p) (Fin p) ℝ}
    (hShat : Shat.PosSemidef) {Q : Measure (EuclideanSpace ℝ (Fin p))}
    (hQ : Q ∈ MeasureAmbiguitySet D Shat 0) :
    TauCeti.covMatrix Q = Shat := by
  rcases hQ with ⟨hProb, hMem, _, hDiv⟩
  have hS : (TauCeti.covMatrix Q).PosSemidef := TauCeti.posSemidef_covMatrix Q hMem
  have hnn : (0 : WithTop ℝ) ≤ D (TauCeti.covMatrix Q) Shat := hSpec.nonneg _ _ hS hShat
  have hle : D (TauCeti.covMatrix Q) Shat ≤ (0 : WithTop ℝ) := by simpa using hDiv
  have h0 : D (TauCeti.covMatrix Q) Shat = 0 := le_antisymm hle hnn
  have hne : D (TauCeti.covMatrix Q) Shat ≠ ⊤ := by rw [h0]; exact WithTop.coe_ne_top
  exact (hSpec.eq_zero_iff _ _ hS hShat hne).mp h0

end DROEquivalence

/-! ### 2. Gaussian KL Divergence (`lem:KL-Gauss`) and `def:KL` / Asymmetry Errata -/

section GaussianKL

private lemma multivariateGaussian_ac_volume {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S ≪ volume := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0]
  exact withDensity_absolutelyContinuous _ _

private lemma volume_ac_multivariateGaussian {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) :
    volume ≪ multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0]
  simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]
  exact absolutelyContinuous_withDensity_ofReal
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S).aemeasurable
    (ae_of_all _ fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos 0 x)

private lemma log_multivariateGaussianPDFReal_eq {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin p)) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 S x) =
      Real.log ((2 * Real.pi) ^ (-(p : ℝ) / 2)) - (1 / 2 : ℝ) * Real.log S.det -
        (1 / 2 : ℝ) * ⟪x, S⁻¹.toEuclideanLin x⟫ := by
  have hc_pos : (0 : ℝ) < (2 * Real.pi) ^ (-(p : ℝ) / 2) := by positivity
  have hdet_rpow : (0 : ℝ) < S.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hS.det_pos _
  have hexp_pos : (0 : ℝ) < Real.exp (-⟪x - 0, S⁻¹.toEuclideanLin (x - 0)⟫ / 2) := Real.exp_pos _
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin]
  rw [Real.log_mul (mul_pos hc_pos hdet_rpow).ne' hexp_pos.ne',
    Real.log_mul hc_pos.ne' hdet_rpow.ne', Real.log_rpow hS.det_pos, Real.log_exp, sub_zero]
  ring

private lemma integrable_quadForm_multivariateGaussian {p : ℕ}
    (S A : Matrix (Fin p) (Fin p) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪x, A.toEuclideanLin x⟫)
      (multivariateGaussian 0 S) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪x, A.toEuclideanLin x⟫) =
      fun x ↦ ∑ i : Fin p, ∑ j : Fin p, A i j * (x i * x j) := by
    funext x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  have hcoord (k : Fin p) :
      MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ x k) 2 (multivariateGaussian 0 S) := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      (IsGaussian.memLp_two_id
        (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S)).continuousLinearMap_comp
        (𝕜 := ℝ) (EuclideanSpace.proj k)
  exact ((hcoord i).integrable_mul (hcoord j)).const_mul _

private lemma integral_quadForm_multivariateGaussian {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (A : Matrix (Fin p) (Fin p) ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin p), ⟪x, A.toEuclideanLin x⟫ ∂(multivariateGaussian 0 S) =
      (A * S).trace := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S
  have htr := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
    μ IsGaussian.memLp_two_id A
  rw [integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hS.posSemidef] at htr
  simp only [sub_zero] at htr
  rw [← htr]
  exact integral_congr_ae (ae_of_all μ fun x ↦ by dsimp only; exact real_inner_comm _ x)

private lemma llr_multivariateGaussian_ae_left {p : ℕ} {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    llr (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) =ᵐ[multivariateGaussian 0 S₁]
      fun x : EuclideanSpace ℝ (Fin p) ↦
        (1 / 2 : ℝ) * (Real.log S₂.det - Real.log S₁.det) +
          (1 / 2 : ℝ) * (⟪x, S₂⁻¹.toEuclideanLin x⟫ - ⟪x, S₁⁻¹.toEuclideanLin x⟫) := by
  let μ₁ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S₁
  let μ₂ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S₂
  have hμ₁_vol : μ₁ ≪ volume := multivariateGaussian_ac_volume hS₁
  have hvol_μ₂ : volume ≪ μ₂ := volume_ac_multivariateGaussian hS₂
  have hμ₁₂ : μ₁ ≪ μ₂ := hμ₁_vol.trans hvol_μ₂
  have hchain := TauCeti.llr_add_llr hμ₁₂ hμ₁_vol
  have hrn₁ := hμ₁_vol.ae_le (TauCeti.Probability.rnDeriv_multivariateGaussian hS₁ 0)
  have hrn₂ := hμ₁_vol.ae_le (TauCeti.Probability.rnDeriv_multivariateGaussian hS₂ 0)
  filter_upwards [hchain, hrn₁, hrn₂] with x hch hx₁ hx₂
  have h1 : llr μ₁ volume x =
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 S₁ x) := by
    dsimp only [μ₁]
    rw [llr_def]
    dsimp only
    rw [hx₁, TauCeti.Probability.toReal_multivariateGaussianPDF]
  have h2 : llr μ₂ volume x =
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 S₂ x) := by
    dsimp only [μ₂]
    rw [llr_def]
    dsimp only
    rw [hx₂, TauCeti.Probability.toReal_multivariateGaussianPDF]
  have hsub : llr μ₁ μ₂ x = llr μ₁ volume x - llr μ₂ volume x := by
    have hch' : llr μ₁ μ₂ x + llr μ₂ volume x = llr μ₁ volume x := hch
    linarith
  rw [hsub, h1, h2, log_multivariateGaussianPDFReal_eq hS₁ x,
    log_multivariateGaussianPDFReal_eq hS₂ x]
  ring

/-- **Lemma**: for positive definite `S₁, S₂ : Matrix (Fin p) (Fin p) ℝ`,
the KL divergence `InformationTheory.klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂)`
equals `ENNReal.ofReal ((matrixDiv .kl S₁ S₂).untopD 0)`, and its `.toReal` value equals
`(matrixDiv .kl S₁ S₂).untopD 0`. -/
theorem lem_KL_Gauss {p : ℕ} {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    InformationTheory.klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) =
      ENNReal.ofReal ((matrixDiv .kl S₁ S₂).untopD 0) ∧
    (InformationTheory.klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂)).toReal =
      (matrixDiv .kl S₁ S₂).untopD 0 := by
  let μ₁ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S₁
  let μ₂ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S₂
  let g : EuclideanSpace ℝ (Fin p) → ℝ := fun x ↦
    (1 / 2 : ℝ) * (Real.log S₂.det - Real.log S₁.det) +
      (1 / 2 : ℝ) * (⟪x, S₂⁻¹.toEuclideanLin x⟫ - ⟪x, S₁⁻¹.toEuclideanLin x⟫)
  have hμ₁₂ : μ₁ ≪ μ₂ :=
    (multivariateGaussian_ac_volume hS₁).trans (volume_ac_multivariateGaussian hS₂)
  have hae := llr_multivariateGaussian_ae_left hS₁ hS₂
  have hq₂ : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪x, S₂⁻¹.toEuclideanLin x⟫) μ₁ :=
    integrable_quadForm_multivariateGaussian S₁ S₂⁻¹
  have hq₁ : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪x, S₁⁻¹.toEuclideanLin x⟫) μ₁ :=
    integrable_quadForm_multivariateGaussian S₁ S₁⁻¹
  have hg_int : Integrable g μ₁ :=
    (integrable_const _).add ((hq₂.sub hq₁).const_mul (1 / 2 : ℝ))
  have hllr_int : Integrable (llr μ₁ μ₂) μ₁ := (integrable_congr hae).mpr hg_int
  have hint_g : ∫ x, g x ∂μ₁ =
      (1 / 2 : ℝ) * ((S₂⁻¹ * S₁).trace - (p : ℝ) + (Real.log S₂.det - Real.log S₁.det)) := by
    have hadd : ∫ x, g x ∂μ₁ =
        (∫ x, ((1 / 2 : ℝ) * (Real.log S₂.det - Real.log S₁.det)) ∂μ₁) +
          ∫ x, ((1 / 2 : ℝ) * (⟪x, S₂⁻¹.toEuclideanLin x⟫ - ⟪x, S₁⁻¹.toEuclideanLin x⟫)) ∂μ₁ :=
      integral_add (integrable_const _) ((hq₂.sub hq₁).const_mul _)
    have htr₁ : (S₁⁻¹ * S₁).trace = (p : ℝ) := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS₁.det_pos.ne'), Matrix.trace_one,
        Fintype.card_fin]
    rw [hadd, integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_sub hq₂ hq₁, integral_quadForm_multivariateGaussian hS₁ S₂⁻¹,
      integral_quadForm_multivariateGaussian hS₁ S₁⁻¹, htr₁]
    ring
  have hint_llr : ∫ x, llr μ₁ μ₂ x ∂μ₁ = (matrixDiv .kl S₁ S₂).untopD 0 := by
    rw [integral_congr_ae hae, hint_g, matrixDiv_kl hS₁ hS₂, WithTop.untopD_coe]
  have hkl : InformationTheory.klDiv μ₁ μ₂ = ENNReal.ofReal ((matrixDiv .kl S₁ S₂).untopD 0) := by
    rw [InformationTheory.klDiv_of_ac_of_integrable hμ₁₂ hllr_int, hint_llr,
      Measure.real_def, Measure.real_def, measure_univ, measure_univ]
    ring_nf
  have hnn : (0 : ℝ) ≤ (matrixDiv .kl S₁ S₂).untopD 0 := by
    have hdiv := matrixDiv_nonneg .kl hS₁.posSemidef hS₂.posSemidef
    rw [matrixDiv_kl hS₁ hS₂, ← WithTop.coe_zero, WithTop.coe_le_coe] at hdiv
    rw [matrixDiv_kl hS₁ hS₂, WithTop.untopD_coe]
    exact hdiv
  refine ⟨hkl, ?_⟩
  rw [hkl, ENNReal.toReal_ofReal hnn]

/-- Explicit KL divergence asymmetry example (`main.tex:461`, with the swapped directional formulas
repaired): for $p > 0$ and $\Sigma \in \mathbb{S}_{++}^p$,
$D_{\mathrm{KL}}(\Sigma, 2\Sigma) = \frac{p}{2}(\log 2 - \frac{1}{2}) <
\frac{p}{2}(1 - \log 2) = D_{\mathrm{KL}}(2\Sigma, \Sigma)$. -/
theorem kl_asymmetry_example {p : ℕ} (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) :
    matrixDiv .kl S ((2 : ℝ) • S) = (((p : ℝ) / 2 * (Real.log 2 - 1 / 2) : ℝ) : WithTop ℝ) ∧
    matrixDiv .kl ((2 : ℝ) • S) S = (((p : ℝ) / 2 * (1 - Real.log 2) : ℝ) : WithTop ℝ) ∧
    matrixDiv .kl S ((2 : ℝ) • S) < matrixDiv .kl ((2 : ℝ) • S) S := by
  have h2S : ((2 : ℝ) • S).PosDef := hS.smul (by norm_num)
  have hS_invS : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have h2S_inv : ((2 : ℝ) • S)⁻¹ = (1 / 2 : ℝ) • S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]
    norm_num
  have hdet2S : ((2 : ℝ) • S).det = (2 : ℝ) ^ p * S.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have hlog2S : Real.log ((2 : ℝ) • S).det = (p : ℝ) * Real.log 2 + Real.log S.det := by
    rw [hdet2S, Real.log_mul (pow_ne_zero _ (by norm_num)) hS.det_pos.ne', Real.log_pow]
  have h1 : matrixDiv .kl S ((2 : ℝ) • S) =
      (((p : ℝ) / 2 * (Real.log 2 - 1 / 2) : ℝ) : WithTop ℝ) := by
    rw [matrixDiv_kl hS h2S, h2S_inv, Matrix.smul_mul, hS_invS, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, hlog2S, WithTop.coe_eq_coe]
    ring
  have h2 : matrixDiv .kl ((2 : ℝ) • S) S =
      (((p : ℝ) / 2 * (1 - Real.log 2) : ℝ) : WithTop ℝ) := by
    rw [matrixDiv_kl h2S hS, Matrix.mul_smul, hS_invS, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, hlog2S, WithTop.coe_eq_coe]
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, WithTop.coe_lt_coe]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hlog2_lt : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  nlinarith

/-- **Errata witness for `def:KL` (`main.tex:452`) and `main.tex:461`**:
1. Integrating $\log(\mathrm{d}\mathbb{P}_1/\mathrm{d}\mathbb{P}_2)$ against $\mathbb{P}_2$ instead
   of $\mathbb{P}_1$ yields $-\mathrm{KL}(\mathbb{P}_2 \| \mathbb{P}_1) < 0$ on $\mathbb{P}_1 =
   \mathcal{N}(0, 1)$, $\mathbb{P}_2 = \mathcal{N}(0, 2)$ whereas the true KL divergence is
   strictly positive;
2. The values of $D_{\mathrm{KL}}(\Sigma, 2\Sigma)$ and $D_{\mathrm{KL}}(2\Sigma, \Sigma)$
   printed in `main.tex:461` are swapped on $p = 1$, $\Sigma = 1$. -/
theorem erratum_def_KL_integral_measure_counterexample :
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S₂ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let P₁ : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 S₁
    let P₂ : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 S₂
    P₁ ≪ P₂ ∧
      Integrable (llr P₁ P₂) P₂ ∧
      ∫ x, Real.log ((P₁.rnDeriv P₂ x).toReal) ∂P₂ = -(InformationTheory.klDiv P₂ P₁).toReal ∧
      ∫ x, Real.log ((P₁.rnDeriv P₂ x).toReal) ∂P₂ < 0 ∧
      0 < (InformationTheory.klDiv P₁ P₂).toReal ∧
      matrixDiv .kl S₁ S₂ ≠ (((1 : ℝ) / 2 * (1 - Real.log 2) : ℝ) : WithTop ℝ) ∧
      matrixDiv .kl S₂ S₁ ≠ (((1 : ℝ) / 2 * (Real.log 2 - 1 / 2) : ℝ) : WithTop ℝ) := by
  intro S₁ S₂ P₁ P₂
  have hS₁ : S₁.PosDef := Matrix.PosDef.one
  have hS₂ : S₂.PosDef := hS₁.smul (by norm_num)
  have hP₁₂ : P₁ ≪ P₂ :=
    (multivariateGaussian_ac_volume hS₁).trans (volume_ac_multivariateGaussian hS₂)
  have hP₂₁ : P₂ ≪ P₁ :=
    (multivariateGaussian_ac_volume hS₂).trans (volume_ac_multivariateGaussian hS₁)
  have hneg : llr P₁ P₂ =ᵐ[P₂] -llr P₂ P₁ := by
    filter_upwards [neg_llr hP₂₁] with x hx
    exact hx.symm
  have h21_int : Integrable (llr P₂ P₁) P₂ := by
    refine (integrable_congr (llr_multivariateGaussian_ae_left hS₂ hS₁)).mpr ?_
    exact (integrable_const _).add
      (((integrable_quadForm_multivariateGaussian S₂ S₁⁻¹).sub
        (integrable_quadForm_multivariateGaussian S₂ S₂⁻¹)).const_mul (1 / 2 : ℝ))
  have h12_int : Integrable (llr P₁ P₂) P₂ := (integrable_congr hneg).mpr h21_int.neg
  have hint_eq : ∫ x, Real.log ((P₁.rnDeriv P₂ x).toReal) ∂P₂ =
      -(InformationTheory.klDiv P₂ P₁).toReal := by
    have hl : (fun x ↦ Real.log ((P₁.rnDeriv P₂ x).toReal)) = llr P₁ P₂ := rfl
    rw [hl, integral_congr_ae hneg, Pi.neg_def, integral_neg,
      InformationTheory.toReal_klDiv hP₂₁ h21_int, Measure.real_def, Measure.real_def,
      measure_univ, measure_univ]
    ring
  have hasym := kl_asymmetry_example Nat.one_pos hS₁
  have hlog2_gt : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hne : (1 / 2 : ℝ) * (Real.log 2 - 1 / 2) ≠ (1 / 2 : ℝ) * (1 - Real.log 2) := by
    linarith [Real.log_two_lt_d9]
  refine ⟨hP₁₂, h12_int, hint_eq, ?_, ?_, ?_, ?_⟩
  · rw [hint_eq, (lem_KL_Gauss hS₂ hS₁).2, hasym.2.1, WithTop.untopD_coe]
    norm_num
    linarith
  · rw [(lem_KL_Gauss hS₁ hS₂).2, hasym.1, WithTop.untopD_coe]
    norm_num
    linarith
  · rw [hasym.1, ne_eq, WithTop.coe_eq_coe]
    simpa using hne
  · rw [hasym.2.1, ne_eq, WithTop.coe_eq_coe]
    simpa using hne.symm

end GaussianKL

/-! ### 3. Gaussian 2-Wasserstein Distance (`lem:WS-Gauss`) -/

section GaussianWasserstein

/-- **Lemma**: for positive semidefinite
`S₁, S₂ : Matrix (Fin p) (Fin p) ℝ`, the squared 2-Wasserstein distance between
`multivariateGaussian 0 S₁` and `multivariateGaussian 0 S₂` coincides with
`matrixDiv .wasserstein S₁ S₂`. -/
theorem lem_WS_Gauss {p : ℕ} {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (TauCeti.wassersteinEDist 2
        (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂)).toReal ^ 2 =
        (matrixDiv .wasserstein S₁ S₂).untopD 0 ∧
      TauCeti.wassersteinEDist 2 (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) ^
          (2 : ℝ) =
        ENNReal.ofReal ((matrixDiv .wasserstein S₁ S₂).untopD 0) := by
  have heq : TauCeti.gaussianWassersteinSq (0 : EuclideanSpace ℝ (Fin p)) 0 S₁ S₂ =
      (matrixDiv .wasserstein S₁ S₂).untopD 0 := by
    rw [gaussianWassersteinSq_comm hS₁ hS₂ 0 0, TauCeti.gaussianWassersteinSq_def,
      matrixDiv_wasserstein hS₁ hS₂, WithTop.untopD_coe, sub_self, norm_zero, sq, mul_zero,
      zero_add, add_comm S₂.trace S₁.trace]
  rw [← heq]
  exact ⟨wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef hS₁ hS₂ 0 0,
    wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef hS₁ hS₂ 0 0⟩

end GaussianWasserstein

end

end Papers.arxiv_2405_20124
