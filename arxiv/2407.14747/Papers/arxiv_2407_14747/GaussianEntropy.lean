module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Nakano, Shigeyasu Uno, "Quadratic
   Formulation of Mutual Information for Sensor Placement Optimization using Ising and Quantum
   Annealing Machines", arXiv:2407.14747, https://arxiv.org/abs/2407.14747. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2407_14747.MaskingIsing
public import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Multivariate Normal PDF, Differential Entropy, and Mutual Information

Formalizes Sections 2 and 3 (Equations (1)–(6)) of Yuta Nakano and Shigeyasu Uno,
*Quadratic Formulation of Mutual Information for Sensor Placement Optimization using Ising and
Quantum Annealing Machines* (`arXiv:2407.14747`), grounded in Mathlib's
`ProbabilityTheory.multivariateGaussian`, `InformationTheory.klDiv`, and TauCeti's
`TauCeti.Probability.multivariateGaussianPDFReal`.

## Main definitions

- `Papers.arxiv_2407_14747.restrictMean`: marginal mean vector `μ_S` restricted to `S : Finset ι`.
- `Papers.arxiv_2407_14747.partitionEuclideanEquiv`: continuous linear equivalence splitting
  `EuclideanSpace ℝ ι` into `EuclideanSpace ℝ S × EuclideanSpace ℝ Sᶜ`.
- `Papers.arxiv_2407_14747.diffEntropy`: differential entropy
  `H(X) = -∫ log(p(x)) dP(x) = -∫ p(x) log(p(x)) dx` of a multivariate normal distribution.
- `Papers.arxiv_2407_14747.gaussianMutualInfo`: mutual information `I(S, T) = H(S) + H(T) - H(X)`
  between sensor subsets `S` and `T = Sᶜ`.

## Main results

- `Papers.arxiv_2407_14747.multivariateGaussianPDFReal_eq_paper`: exact match of TauCeti's
  density with Equation (2) (`paper.md:37`).
- `Papers.arxiv_2407_14747.diffEntropy_eq_integral_volume` and
  `Papers.arxiv_2407_14747.diffEntropy_eq`: proof of Equation (5) (`paper.md:66`) directly from
  the Gaussian integral.
- `Papers.arxiv_2407_14747.gaussianMutualInfo_eq`: repaired Equation (6) identity
  `I(S, T) = (1/2) log((det(Σ_{SS}) det(Σ_{TT})) / det(Σ_{XX}))`.
- `Papers.arxiv_2407_14747.klDiv_joint_prodMarginals_eq_gaussianMutualInfo`: identification of
  `gaussianMutualInfo` with Mathlib's measure-theoretic Kullback–Leibler divergence between the
  joint Gaussian law and the product of its `S` and `T` marginals.
- `Papers.arxiv_2407_14747.gaussianMutualInfo_le_iff_objectiveFun_le`: equivalence of
  maximizing mutual information with maximizing `f(S, T)` and minimizing `-f(S, T)`
  (`paper.md:75, 161`).
- `Papers.arxiv_2407_14747.paperEq6_counterexample`: counterexample to the literal printed
  RHS of Equation (6) (`paper.md:72`, which prints `det(Σ_{SS}) det(Σ_{SS})` in place of
  `det(Σ_{SS}) det(Σ_{TT})`).
-/

public section

namespace Papers.arxiv_2407_14747

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal RealInnerProductSpace

section GaussianModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Marginal mean vector `μ_S` obtained by restricting `μ : EuclideanSpace ℝ ι` to `S : Finset ι`.
-/
def restrictMean (μ : EuclideanSpace ℝ ι) (S : Finset ι) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun i : S ↦ μ i.1

omit [Fintype ι] [DecidableEq ι] in
/-- Coordinate evaluation of `restrictMean`. -/
@[simp]
theorem restrictMean_apply (μ : EuclideanSpace ℝ ι) (S : Finset ι) (i : S) :
    restrictMean μ S i = μ i.1 := by rfl

/-- The linear equivalence splitting `EuclideanSpace ℝ ι` into `S`-coordinates and
`Sᶜ`-coordinates. -/
private def partitionEuclideanLinearEquiv (S : Finset ι) :
    EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ S × EuclideanSpace ℝ (Sᶜ : Finset ι) where
  toFun x := (restrictMean x S, restrictMean x Sᶜ)
  map_add' x y := by ext i <;> rfl
  map_smul' c x := by ext i <;> rfl
  invFun p := WithLp.toLp 2 fun i ↦
    if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, Finset.mem_compl.mpr hi⟩
  left_inv x := by
    ext i
    by_cases hi : i ∈ S <;> simp [hi]
  right_inv p := by
    ext i
    · simp [i.2]
    · have hi : i.1 ∉ S := Finset.mem_compl.mp i.2
      simp [hi]

/-- Continuous linear equivalence splitting `EuclideanSpace ℝ ι` into the `S`-block and
`Sᶜ`-block. -/
noncomputable def partitionEuclideanEquiv (S : Finset ι) :
    EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ S × EuclideanSpace ℝ (Sᶜ : Finset ι) :=
  (partitionEuclideanLinearEquiv S).toContinuousLinearEquiv

/-- First coordinate of `partitionEuclideanEquiv S`. -/
@[simp]
theorem partitionEuclideanEquiv_apply_fst (S : Finset ι) (x : EuclideanSpace ℝ ι) :
    (partitionEuclideanEquiv S x).1 = restrictMean x S := by rfl

/-- Second coordinate of `partitionEuclideanEquiv S`. -/
@[simp]
theorem partitionEuclideanEquiv_apply_snd (S : Finset ι) (x : EuclideanSpace ℝ ι) :
    (partitionEuclideanEquiv S x).2 = restrictMean x Sᶜ := by rfl

/-- Equation (2) (`paper.md:37`): TauCeti's `multivariateGaussianPDFReal` coincides identically
with the paper's multivariate normal density formula
`1 / sqrt ((2π)^n det(M)) * exp (-1/2 (x - μ)ᵀ M⁻¹ (x - μ))`. -/
theorem multivariateGaussianPDFReal_eq_paper (μ : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal μ M x =
      (1 / Real.sqrt ((2 * Real.pi) ^ Fintype.card ι * M.det)) *
        Real.exp (-(1 / 2 : ℝ) * ((x - μ).ofLp ⬝ᵥ (M⁻¹ *ᵥ (x - μ).ofLp))) := by
  have hdet : 0 < M.det := hM.det_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hinner : ⟪x - μ, M⁻¹.toEuclideanLin (x - μ)⟫ =
      (x - μ).ofLp ⬝ᵥ (M⁻¹ *ᵥ (x - μ).ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    have hmul : (M⁻¹.toEuclideanLin (x - μ)).ofLp = M⁻¹ *ᵥ (x - μ).ofLp := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec_sub]
    rw [hmul, dotProduct_comm]
  have hpref : (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * M.det ^ (-(1 : ℝ) / 2) =
      1 / Real.sqrt ((2 * Real.pi) ^ Fintype.card ι * M.det) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hdet.le,
      ← Real.rpow_natCast (2 * Real.pi), ← Real.rpow_mul h2pi.le, one_div, mul_inv,
      ← Real.rpow_neg h2pi.le, ← Real.rpow_neg hdet.le]
    congr 2 <;> ring
  rw [hpref, hinner]
  congr 2
  ring

/-- The marginal distribution of `multivariateGaussian μ M` on sensor subset `S` is
`multivariateGaussian (restrictMean μ S) (principalSubmatrix M S)`. -/
theorem map_restrictMean_multivariateGaussian (μ : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (S : Finset ι) :
    (multivariateGaussian μ M).map (fun x ↦ restrictMean x S) =
      multivariateGaussian (restrictMean μ S) (principalSubmatrix M S) := by
  rw [principalSubmatrix_eq_submatrix]
  exact TauCeti.Probability.map_comp_multivariateGaussian μ hM (Subtype.val : S → ι)

end GaussianModel

section DifferentialEntropy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Differential entropy `H(X) = -∫ log(p(x)) dP(x)` of the multivariate normal distribution
`multivariateGaussian μ M` (`paper.md:66`). -/
noncomputable def diffEntropy (μ : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ) : ℝ :=
  -∫ x, Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ M x)
    ∂(multivariateGaussian μ M)

/-- Differential entropy equals the classical Lebesgue integral `-∫ p(x) log(p(x)) dx`
when `M` is positive definite. -/
theorem diffEntropy_eq_integral_volume (μ : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) :
    diffEntropy μ M =
      -∫ x, TauCeti.Probability.multivariateGaussianPDFReal μ M x *
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ M x) ∂volume := by
  rw [diffEntropy, TauCeti.Probability.multivariateGaussian_eq_withDensity hM μ,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF μ M)
      (Filter.Eventually.of_forall fun x ↦
        TauCeti.Probability.multivariateGaussianPDF_lt_top μ M x)]
  simp [TauCeti.Probability.toReal_multivariateGaussianPDF]

/-- Pointwise logarithm of `multivariateGaussianPDFReal`. -/
private theorem log_multivariateGaussianPDFReal (μ : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (x : EuclideanSpace ℝ ι) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ M x) =
      (-(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log M.det) -
        (1 / 2 : ℝ) * ⟪M⁻¹.toEuclideanLin (x - μ), x - μ⟫ := by
  have hdet : 0 < M.det := hM.det_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow h2pi, Real.log_rpow hdet, Real.log_exp, real_inner_comm]
  ring

/-- Integrability of any quadratic form `⟪B (x - μ), x - μ⟫` under a multivariate Gaussian. -/
private theorem integrable_quadForm_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    (M B : Matrix ι ι ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪B.toEuclideanLin (x - μ), x - μ⟫)
      (multivariateGaussian μ M) := by
  have hsub : MemLp (fun x : EuclideanSpace ℝ ι ↦ x - μ) 2 (multivariateGaussian μ M) :=
    (IsGaussian.memLp_two_id (μ := multivariateGaussian μ M)).sub (memLp_const μ)
  exact hsub.integrable_inner_toEuclideanLin B

/-- Expected value of `⟪B (x - μ), x - μ⟫` under `multivariateGaussian μ M` equals
`trace (B * M)`. -/
private theorem integral_quadForm_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (B : Matrix ι ι ℝ) :
    ∫ x, ⟪B.toEuclideanLin (x - μ), x - μ⟫ ∂(multivariateGaussian μ M) = (B * M).trace := by
  have hmean : ∫ y, y ∂(multivariateGaussian μ M) = μ := integral_id_multivariateGaussian
  have htr := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
    (multivariateGaussian μ M) (IsGaussian.memLp_two_id (μ := multivariateGaussian μ M)) B
  rw [hmean, TauCeti.Probability.covMatrix_multivariateGaussian μ hM] at htr
  exact htr

/-- Equation (5) (`paper.md:66`): exact closed form of the differential entropy of a
non-degenerate multivariate normal distribution,
`H(X) = (1/2) log(det Σ) + (n/2) (1 + log(2π))`. -/
theorem diffEntropy_eq (μ : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    diffEntropy μ M =
      (1 / 2 : ℝ) * Real.log M.det +
        (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) := by
  rw [diffEntropy]
  have hlog :
      (fun x ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ M x)) =
        fun x ↦ (-(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) -
          (1 / 2 : ℝ) * Real.log M.det) -
          (1 / 2 : ℝ) * ⟪M⁻¹.toEuclideanLin (x - μ), x - μ⟫ := by
    ext x
    exact log_multivariateGaussianPDFReal μ hM x
  rw [hlog, integral_sub (integrable_const _)
    ((integrable_quadForm_multivariateGaussian μ M M⁻¹).const_mul _),
    integral_const, integral_const_mul,
    integral_quadForm_multivariateGaussian μ hM.posSemidef M⁻¹]
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have huniv : (multivariateGaussian μ M).real Set.univ = 1 := by simp [Measure.real]
  rw [hinv, Matrix.trace_one, huniv, one_smul]
  ring

end DifferentialEntropy

section MutualInformation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mutual information `I(S, T) = H(S) + H(T) - H(X)` between the selected sensors `S` and
unselected sensors `T = Sᶜ` (Equation (6), `paper.md:72`). -/
noncomputable def gaussianMutualInfo (μ : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ)
    (S : Finset ι) : ℝ :=
  diffEntropy (restrictMean μ S) (principalSubmatrix M S) +
    diffEntropy (restrictMean μ Sᶜ) (principalSubmatrix M Sᶜ) -
    diffEntropy μ M

/-- Equation (6) (repaired, `paper.md:72–75`):
`I(S, T) = (1/2) log((det(Σ_{SS}) det(Σ_{TT})) / det(Σ_{XX})) = (1/2) log(f(S, T) / det(Σ))`. -/
theorem gaussianMutualInfo_eq (μ : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (S : Finset ι) :
    gaussianMutualInfo μ M S = (1 / 2 : ℝ) * Real.log (objectiveFun M S / M.det) := by
  have hS : (principalSubmatrix M S).PosDef := principalSubmatrix_posDef hM S
  have hT : (principalSubmatrix M Sᶜ).PosDef := principalSubmatrix_posDef hM Sᶜ
  have hcard : (Fintype.card S : ℝ) + (Fintype.card (Sᶜ : Finset ι) : ℝ) = Fintype.card ι := by
    have hnat : Fintype.card S + Fintype.card (Sᶜ : Finset ι) = Fintype.card ι := by
      simpa only [Fintype.card_coe] using Finset.card_add_card_compl S
    exact_mod_cast hnat
  rw [gaussianMutualInfo, diffEntropy_eq _ hS, diffEntropy_eq _ hT, diffEntropy_eq _ hM,
    objectiveFun_eq_det_mul_det,
    Real.log_div (mul_pos hS.det_pos hT.det_pos).ne' hM.det_pos.ne',
    Real.log_mul hS.det_pos.ne' hT.det_pos.ne']
  linear_combination (1 + Real.log (2 * Real.pi)) / 2 * hcard

/-- Mutual information is independent of the mean vector `μ`. -/
theorem gaussianMutualInfo_mean_indep (μ₁ μ₂ : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (S : Finset ι) :
    gaussianMutualInfo μ₁ M S = gaussianMutualInfo μ₂ M S := by
  rw [gaussianMutualInfo_eq μ₁ hM S, gaussianMutualInfo_eq μ₂ hM S]

/-- Complement symmetry of mutual information: `I(Sᶜ, S) = I(S, Sᶜ)`. -/
theorem gaussianMutualInfo_compl (μ : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (S : Finset ι) :
    gaussianMutualInfo μ M Sᶜ = gaussianMutualInfo μ M S := by
  rw [gaussianMutualInfo_eq μ hM Sᶜ, gaussianMutualInfo_eq μ hM S, objectiveFun_compl]

/-- Mutual information vanishes on the trivial subset `∅`. -/
theorem gaussianMutualInfo_empty (μ : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) : gaussianMutualInfo μ M ∅ = 0 := by
  rw [gaussianMutualInfo_eq μ hM ∅, objectiveFun_empty, div_self hM.det_pos.ne', Real.log_one,
    mul_zero]

/-- Mutual information vanishes when all sensors are selected (`S = Finset.univ`). -/
theorem gaussianMutualInfo_univ (μ : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) : gaussianMutualInfo μ M Finset.univ = 0 := by
  rw [← Finset.compl_empty, gaussianMutualInfo_compl μ hM ∅, gaussianMutualInfo_empty μ hM]

/-- Nonnegativity of Gaussian mutual information, following from Fischer's inequality
`det(Σ) ≤ det(Σ_{SS}) det(Σ_{TT})`. -/
theorem gaussianMutualInfo_nonneg (μ : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (S : Finset ι) : 0 ≤ gaussianMutualInfo μ M S := by
  rw [gaussianMutualInfo_eq μ hM S]
  have hle : 1 ≤ objectiveFun M S / M.det :=
    (one_le_div hM.det_pos).mpr (det_le_objectiveFun hM.posSemidef S)
  exact mul_nonneg (by positivity) (Real.log_nonneg hle)

/-- Objective-function monotonicity (`paper.md:75`): because `det(Σ)` is constant in `S`,
maximizing mutual information `I(S, Sᶜ)` is equivalent to maximizing `f(S, Sᶜ)`. -/
theorem gaussianMutualInfo_le_iff_objectiveFun_le (μ : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (S₁ S₂ : Finset ι) :
    gaussianMutualInfo μ M S₁ ≤ gaussianMutualInfo μ M S₂ ↔
      objectiveFun M S₁ ≤ objectiveFun M S₂ := by
  rw [gaussianMutualInfo_eq μ hM S₁, gaussianMutualInfo_eq μ hM S₂]
  have h1 : 0 < objectiveFun M S₁ / M.det := div_pos (objectiveFun_pos hM S₁) hM.det_pos
  have h2 : 0 < objectiveFun M S₂ / M.det := div_pos (objectiveFun_pos hM S₂) hM.det_pos
  constructor
  · intro h
    have hlog : Real.log (objectiveFun M S₁ / M.det) ≤ Real.log (objectiveFun M S₂ / M.det) := by
      linarith
    exact (div_le_div_iff_of_pos_right hM.det_pos).mp ((Real.log_le_log_iff h1 h2).mp hlog)
  · intro h
    have hdiv : objectiveFun M S₁ / M.det ≤ objectiveFun M S₂ / M.det :=
      (div_le_div_iff_of_pos_right hM.det_pos).mpr h
    have hlog := (Real.log_le_log_iff h1 h2).mpr hdiv
    linarith

/-- Strict objective-function monotonicity (`paper.md:75`). -/
theorem gaussianMutualInfo_lt_iff_objectiveFun_lt (μ : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (S₁ S₂ : Finset ι) :
    gaussianMutualInfo μ M S₁ < gaussianMutualInfo μ M S₂ ↔
      objectiveFun M S₁ < objectiveFun M S₂ := by
  rw [← not_le, ← not_le, gaussianMutualInfo_le_iff_objectiveFun_le μ hM S₂ S₁]

/-- Equivalence with minimizing `-f(S, Sᶜ)` (`paper.md:161`). -/
theorem gaussianMutualInfo_le_iff_neg_objectiveFun_ge (μ : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (S₁ S₂ : Finset ι) :
    gaussianMutualInfo μ M S₁ ≤ gaussianMutualInfo μ M S₂ ↔
      -objectiveFun M S₂ ≤ -objectiveFun M S₁ := by
  rw [gaussianMutualInfo_le_iff_objectiveFun_le μ hM S₁ S₂, neg_le_neg_iff]

/-- Helper: reindexing a matrix inverse by a bijection equals the inverse of the reindexed matrix.
-/
private theorem submatrix_inv_eq_inv_submatrix {m : Type*} [Fintype m] [DecidableEq m]
    (e : m ≃ ι) {A : Matrix ι ι ℝ} (hA : IsUnit A.det) :
    A⁻¹.submatrix e e = (A.submatrix e e)⁻¹ := by
  have hmul : A⁻¹.submatrix e e * A.submatrix e e = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp e (fun k ↦ A⁻¹ (e i) k * A k (e j))]
    have h1 := congr_fun (congr_fun (Matrix.nonsing_inv_mul A hA) (e i)) (e j)
    simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h1
  exact (Matrix.inv_eq_left_inv hmul).symm

/-- Trace identity `trace (A⁻¹ * M) = Fintype.card ι` for the masked matrix `A = M ⊙ K`. -/
private theorem trace_maskedMatrix_inv_mul_eq_card {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (S : Finset ι) :
    ((maskedMatrix M S)⁻¹ * M).trace = Fintype.card ι := by
  set A := maskedMatrix M S
  set e := partitionEquiv S
  have hA : A.PosDef := maskedMatrix_posDef hM S
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hSunit : IsUnit (principalSubmatrix M S) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (det_principalSubmatrix_pos hM S).ne')
  have hTunit : IsUnit (principalSubmatrix M Sᶜ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (det_principalSubmatrix_pos hM Sᶜ).ne')
  have hAsub : A.submatrix e e =
      Matrix.fromBlocks (principalSubmatrix M S) 0 0 (principalSubmatrix M Sᶜ) := by
    rw [maskedMatrix_submatrix_partitionEquiv M S, blockDiagMatrix_eq_fromBlocks]
  have hAinv_sub : A⁻¹.submatrix e e =
      Matrix.fromBlocks (principalSubmatrix M S)⁻¹ 0 0 (principalSubmatrix M Sᶜ)⁻¹ := by
    rw [submatrix_inv_eq_inv_submatrix e hAunit, hAsub,
      Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true hSunit hTunit)]
    simp
  have htr : (A⁻¹ * M).trace = ((A⁻¹ * M).submatrix e e).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact (Equiv.sum_comp e fun i ↦ (A⁻¹ * M) i i).symm
  have hsub_mul : (A⁻¹ * M).submatrix e e = A⁻¹.submatrix e e * M.submatrix e e := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e fun k ↦ A⁻¹ (e i) k * M k (e j)).symm
  have hMsub : M.submatrix e e = Matrix.fromBlocks (principalSubmatrix M S)
      (M.submatrix Subtype.val Subtype.val) (M.submatrix Subtype.val Subtype.val)
      (principalSubmatrix M Sᶜ) := by
    ext (i | i) (j | j) <;> simp [e]
  rw [htr, hsub_mul, hAinv_sub, hMsub, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, add_zero, zero_add]
  have hSS : (principalSubmatrix M S)⁻¹ * principalSubmatrix M S = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_principalSubmatrix_pos hM S).ne')
  have hTT : (principalSubmatrix M Sᶜ)⁻¹ * principalSubmatrix M Sᶜ = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_principalSubmatrix_pos hM Sᶜ).ne')
  rw [hSS, hTT]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have hnat : Fintype.card S + Fintype.card (Sᶜ : Finset ι) = Fintype.card ι := by
    simpa only [Fintype.card_coe] using Finset.card_add_card_compl S
  exact_mod_cast hnat

/-- Measure-theoretic KL divergence between `multivariateGaussian μ M` and the block-masked
Gaussian `multivariateGaussian μ (maskedMatrix M S)` equals `gaussianMutualInfo μ M S`. -/
theorem klDiv_multivariateGaussian_maskedMatrix_eq (μ : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (S : Finset ι) :
    (InformationTheory.klDiv (multivariateGaussian μ M)
      (multivariateGaussian μ (maskedMatrix M S))).toReal =
      gaussianMutualInfo μ M S := by
  set A := maskedMatrix M S
  set P := multivariateGaussian μ M
  set Q := multivariateGaussian μ A
  have hA : A.PosDef := maskedMatrix_posDef hM S
  have hP_dens : P = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF μ M) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hM μ
  have hQ_dens : Q = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF μ A) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hA μ
  have hPv : P ≪ volume := by
    rw [hP_dens]
    exact withDensity_absolutelyContinuous volume _
  have hvQ : (volume : Measure (EuclideanSpace ℝ ι)) ≪ Q := by
    rw [hQ_dens]
    exact withDensity_absolutelyContinuous'
      (TauCeti.Probability.measurable_multivariateGaussianPDF μ A).aemeasurable
      (Filter.Eventually.of_forall fun x ↦
        (TauCeti.Probability.multivariateGaussianPDF_pos hA.det_pos μ x).ne')
  have hPQ : P ≪ Q := hPv.trans hvQ
  have hrn_vol : P.rnDeriv Q =ᵐ[volume] fun x ↦
      (TauCeti.Probability.multivariateGaussianPDF μ A x)⁻¹ *
        TauCeti.Probability.multivariateGaussianPDF μ M x := by
    have h1 : P.rnDeriv Q =ᵐ[volume] fun x ↦
        (TauCeti.Probability.multivariateGaussianPDF μ A x)⁻¹ * P.rnDeriv volume x := by
      rw [hQ_dens]
      exact Measure.rnDeriv_withDensity_right P volume
        (TauCeti.Probability.measurable_multivariateGaussianPDF μ A).aemeasurable
        (Filter.Eventually.of_forall fun x ↦
          (TauCeti.Probability.multivariateGaussianPDF_pos hA.det_pos μ x).ne')
        (Filter.Eventually.of_forall fun x ↦
          TauCeti.Probability.multivariateGaussianPDF_ne_top μ A x)
    have h2 : P.rnDeriv volume =ᵐ[volume] TauCeti.Probability.multivariateGaussianPDF μ M :=
      TauCeti.Probability.rnDeriv_multivariateGaussian hM μ
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]
  have hllr : llr P Q =ᵐ[P] fun x ↦
      ((1 / 2 : ℝ) * Real.log (A.det / M.det) +
        (1 / 2 : ℝ) * ⟪A⁻¹.toEuclideanLin (x - μ), x - μ⟫) -
        (1 / 2 : ℝ) * ⟪M⁻¹.toEuclideanLin (x - μ), x - μ⟫ := by
    filter_upwards [hPv hrn_vol] with x hx
    rw [llr_def]
    dsimp only
    rw [hx]
    have hp : 0 < TauCeti.Probability.multivariateGaussianPDFReal μ M x :=
      TauCeti.Probability.multivariateGaussianPDFReal_pos hM.det_pos μ x
    have hq : 0 < TauCeti.Probability.multivariateGaussianPDFReal μ A x :=
      TauCeti.Probability.multivariateGaussianPDFReal_pos hA.det_pos μ x
    have htoReal :
        ((TauCeti.Probability.multivariateGaussianPDF μ A x)⁻¹ *
          TauCeti.Probability.multivariateGaussianPDF μ M x).toReal =
          TauCeti.Probability.multivariateGaussianPDFReal μ M x /
            TauCeti.Probability.multivariateGaussianPDFReal μ A x := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
        TauCeti.Probability.toReal_multivariateGaussianPDF,
        TauCeti.Probability.toReal_multivariateGaussianPDF, div_eq_inv_mul]
    rw [htoReal, Real.log_div hp.ne' hq.ne',
      log_multivariateGaussianPDFReal μ hM x, log_multivariateGaussianPDFReal μ hA x,
      Real.log_div hA.det_pos.ne' hM.det_pos.ne']
    ring
  rw [InformationTheory.toReal_klDiv_of_measure_eq hPQ (by simp), integral_congr_ae hllr]
  have hintA : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * ⟪A⁻¹.toEuclideanLin (x - μ), x - μ⟫) P :=
    (integrable_quadForm_multivariateGaussian μ M A⁻¹).const_mul (1 / 2 : ℝ)
  have hintM : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * ⟪M⁻¹.toEuclideanLin (x - μ), x - μ⟫) P :=
    (integrable_quadForm_multivariateGaussian μ M M⁻¹).const_mul (1 / 2 : ℝ)
  have hintAdd : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * Real.log (A.det / M.det) +
        (1 / 2 : ℝ) * ⟪A⁻¹.toEuclideanLin (x - μ), x - μ⟫) P :=
    (integrable_const _).add hintA
  have huniv : P.real Set.univ = 1 := by simp [Measure.real, P]
  rw [integral_sub hintAdd hintM,
    integral_add (integrable_const _) hintA,
    integral_const, integral_const_mul, integral_const_mul,
    integral_quadForm_multivariateGaussian μ hM.posSemidef A⁻¹,
    integral_quadForm_multivariateGaussian μ hM.posSemidef M⁻¹,
    trace_maskedMatrix_inv_mul_eq_card hM S,
    Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
    Matrix.trace_one, huniv, one_smul,
    gaussianMutualInfo_eq μ hM S, det_maskedMatrix_eq_objectiveFun M S]
  ring

/-- Pushing forward `multivariateGaussian μ (maskedMatrix M S)` along `partitionEuclideanEquiv S`
gives the exact product of the `S`-marginal and `Sᶜ`-marginal Gaussians. -/
theorem map_partitionEuclideanEquiv_maskedMatrix (μ : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (S : Finset ι) :
    (multivariateGaussian μ (maskedMatrix M S)).map (partitionEuclideanEquiv S) =
      (multivariateGaussian (restrictMean μ S) (principalSubmatrix M S)).prod
        (multivariateGaussian (restrictMean μ Sᶜ) (principalSubmatrix M Sᶜ)) := by
  set A := maskedMatrix M S
  set e := partitionEquiv S
  have hA : A.PosDef := maskedMatrix_posDef hM S
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ (S ⊕ (Sᶜ : Finset ι)) :=
    fun x ↦ WithLp.toLp 2 fun k ↦ x (e k)
  have hf_meas : Measurable f := by
    have hcont : Continuous f :=
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun k ↦ (EuclideanSpace.proj (e k)).continuous)
    exact hcont.measurable
  have hcomp : (partitionEuclideanEquiv S : EuclideanSpace ℝ ι → _) =
      (EuclideanSpace.sumEquivProd : EuclideanSpace ℝ (S ⊕ (Sᶜ : Finset ι)) → _) ∘ f := by
    ext x i <;> simp [f, e, partitionEuclideanEquiv, partitionEuclideanLinearEquiv]
  rw [hcomp, ← Measure.map_map (by fun_prop) hf_meas]
  have hmapf : (multivariateGaussian μ A).map f =
      multivariateGaussian (f μ) (blockDiagMatrix M S) := by
    rw [TauCeti.Probability.map_comp_multivariateGaussian μ hA.posSemidef e,
      maskedMatrix_submatrix_partitionEquiv]
  rw [hmapf]
  have hBpsd : (blockDiagMatrix M S).PosSemidef := (blockDiagMatrix_posDef hM S).posSemidef
  have hind : IndepFun (fun x : EuclideanSpace ℝ (S ⊕ (Sᶜ : Finset ι)) ↦
      (EuclideanSpace.sumEquivProd x).1)
      (fun x ↦ (EuclideanSpace.sumEquivProd x).2)
      (multivariateGaussian (f μ) (blockDiagMatrix M S)) := by
    rw [TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff (f μ) hBpsd,
      blockDiagMatrix_eq_fromBlocks]
    ext i j
    simp
  have hprod := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (by fun_prop) (by fun_prop)).mp hind
  have hpair : (fun x : EuclideanSpace ℝ (S ⊕ (Sᶜ : Finset ι)) ↦
      ((EuclideanSpace.sumEquivProd x).1, (EuclideanSpace.sumEquivProd x).2)) =
      (EuclideanSpace.sumEquivProd : EuclideanSpace ℝ (S ⊕ (Sᶜ : Finset ι)) → _) := by
    ext x <;> rfl
  rw [hpair] at hprod
  rw [hprod]
  have hmarg1 : (multivariateGaussian (f μ) (blockDiagMatrix M S)).map
      (fun x ↦ (EuclideanSpace.sumEquivProd x).1) =
      multivariateGaussian (restrictMean μ S) (principalSubmatrix M S) := by
    have h1 := TauCeti.Probability.map_comp_multivariateGaussian (f μ) hBpsd
      (Sum.inl : S → S ⊕ (Sᶜ : Finset ι))
    rw [blockDiagMatrix_eq_fromBlocks] at h1 ⊢
    convert h1 using 2 <;> ext i <;> simp [f, e]
  have hmarg2 : (multivariateGaussian (f μ) (blockDiagMatrix M S)).map
      (fun x ↦ (EuclideanSpace.sumEquivProd x).2) =
      multivariateGaussian (restrictMean μ Sᶜ) (principalSubmatrix M Sᶜ) := by
    have h2 := TauCeti.Probability.map_comp_multivariateGaussian (f μ) hBpsd
      (Sum.inr : (Sᶜ : Finset ι) → S ⊕ (Sᶜ : Finset ι))
    rw [blockDiagMatrix_eq_fromBlocks] at h2 ⊢
    convert h2 using 2 <;> ext i <;> simp [f, e]
  rw [hmarg1, hmarg2]

/-- `klDiv` is invariant under pushforward by a measurable equivalence. -/
private theorem klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  apply le_antisymm
  · exact InformationTheory.klDiv_map_le μ ν e.measurable
  · have h := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
    simpa [Measure.map_map e.symm.measurable e.measurable] using h

/-- Exact measure-theoretic mutual information theorem: the Kullback–Leibler divergence between
the joint law of `(X_S, X_T)` and the product of the marginal laws `Law(X_S) ⊗ Law(X_T)` equals
`gaussianMutualInfo μ M S = (1/2) log((det Σ_{SS} det Σ_{TT}) / det Σ_{XX})`. -/
theorem klDiv_joint_prodMarginals_eq_gaussianMutualInfo (μ : EuclideanSpace ℝ ι)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (S : Finset ι) :
    (InformationTheory.klDiv
      ((multivariateGaussian μ M).map (partitionEuclideanEquiv S))
      ((multivariateGaussian (restrictMean μ S) (principalSubmatrix M S)).prod
        (multivariateGaussian (restrictMean μ Sᶜ) (principalSubmatrix M Sᶜ)))).toReal =
      gaussianMutualInfo μ M S := by
  rw [← map_partitionEuclideanEquiv_maskedMatrix μ hM S]
  let e : EuclideanSpace ℝ ι ≃ᵐ
      EuclideanSpace ℝ S × EuclideanSpace ℝ (Sᶜ : Finset ι) :=
    (partitionEuclideanEquiv S).toHomeomorph.toMeasurableEquiv
  have he : (partitionEuclideanEquiv S : EuclideanSpace ℝ ι → _) = e := rfl
  rw [he, klDiv_map_measurableEquiv e, klDiv_multivariateGaussian_maskedMatrix_eq μ hM S]

end MutualInformation

section Equation6Discrepancy

/-- Counterexample showing that the literal printed right-hand side of Equation (6)
(`paper.md:72`, which prints `det(Σ_{SS}) det(Σ_{SS})` instead of `det(Σ_{SS}) det(Σ_{TT})`)
fails on a positive definite diagonal covariance matrix `diag(1, 2)` with `S = {0}`. -/
theorem paperEq6_counterexample :
    ∃ (μ : EuclideanSpace ℝ (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℝ) (S : Finset (Fin 2)),
      M.PosDef ∧
      gaussianMutualInfo μ M S ≠
        (1 / 2 : ℝ) * Real.log
          (((principalSubmatrix M S).det * (principalSubmatrix M S).det) / M.det) := by
  refine ⟨0, Matrix.diagonal ![1, 2], {0}, ?_, ?_⟩
  · rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  · have hM : (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)).PosDef := by
      rw [Matrix.posDef_diagonal_iff]
      intro i
      fin_cases i <;> norm_num
    have hdetM : (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)).det = 2 := by
      simp [Matrix.det_diagonal, Fin.prod_univ_two]
    have hdetS : (principalSubmatrix (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)) {0}).det = 1 := by
      have : Fintype.card ({0} : Finset (Fin 2)) = 1 := by decide
      rw [Matrix.det_eq_elem_of_card_eq_one this ⟨0, by simp⟩]
      simp
    have hdetT : (principalSubmatrix (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)) ({0}ᶜ)).det = 2 := by
      have : Fintype.card (({0} : Finset (Fin 2))ᶜ : Finset (Fin 2)) = 1 := by decide
      rw [Matrix.det_eq_elem_of_card_eq_one this ⟨1, by decide⟩]
      simp
    rw [gaussianMutualInfo_eq 0 hM {0}, objectiveFun_eq_det_mul_det, hdetS, hdetT, hdetM]
    norm_num

end Equation6Discrepancy

end Papers.arxiv_2407_14747

end
