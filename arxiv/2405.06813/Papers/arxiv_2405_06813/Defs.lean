module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyang Zhang, "A note on distance
   variance for categorical variables", arXiv:2405.06813 (v1), https://arxiv.org/abs/2405.06813.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions and Spread Axioms for Categorical Distance Variance

This module defines the mathematical objects, functionals, spread axioms, and concrete candidate
measures studied in Qingyang Zhang, *"A note on distance variance for categorical variables"*
(`arXiv:2405.06813v1`), building on canonical carriers from `Mathlib` (`EuclideanSpace`, `Matrix`,
`PMF`, `ContDiffOn`) and `PaperLib` (`ProbabilityTheory.IsProbDist`, `TauCeti.MajorizedBy`,
`InformationTheory.finiteShannonEntropy`, `InformationTheory.tsallisEntropy`):

- **Categorical distance variance and kernel extensions** (Section 1 & Appendix):
  `generalDistanceVarianceSq`, `generalDistanceVariance`, `twoValuedDistance`,
  `twoValuedDistanceVariance`, `distanceVarianceSq`, `distanceVariance`,
  `pmfDistanceVariance`, `alphaDistanceVariance`, `gaussianKernelDistanceVariance`, and the
  fourth-order U-statistic estimator `unbiasedDistanceVarianceSqEstimator` (alongside the
  printed display `paperPrintedEstimator` analyzed in `README.md#formalization-notes`).
- **Geometric representation and generalized class $\Delta_g$** (Section 2.1):
  `oneHotVec`, `probCenter`, `geomSpread`, `giniIndex`, `tsallisEntropyInt`, `shannonEntropy`,
  and `finiteExtropy`.
- **Algebraic representation and generalized class $\Delta_a$** (Section 2.2):
  `oneHotCovMatrix`, `matrixEntryLpNorm`, `matrixEntrySupNorm`, and `algSpread`.
- **Strict majorization and spread axioms (A1)–(A3)** (Section 3 & Section 4):
  `StrictMajorizedBy`, `SatisfiesAxiomA1`, `SatisfiesAxiomA2`, `SatisfiesAxiomA3`,
  `IsValidSpreadMeasure`, `IsDDispersion`, `expSpread`, `shiftedExpSpread`, `sinSpread`, and
  `linSimilarity`.

## Main declarations

* `Papers.arxiv_2405_06813.generalDistanceVarianceSq`,
  `Papers.arxiv_2405_06813.distanceVarianceSq`,
  `Papers.arxiv_2405_06813.distanceVariance`,
  `Papers.arxiv_2405_06813.unbiasedDistanceVarianceSqEstimator`
* `Papers.arxiv_2405_06813.oneHotVec`, `Papers.arxiv_2405_06813.probCenter`,
  `Papers.arxiv_2405_06813.geomSpread`, `Papers.arxiv_2405_06813.giniIndex`,
  `Papers.arxiv_2405_06813.finiteExtropy`
* `Papers.arxiv_2405_06813.oneHotCovMatrix`, `Papers.arxiv_2405_06813.algSpread`
* `Papers.arxiv_2405_06813.StrictMajorizedBy`, `Papers.arxiv_2405_06813.SatisfiesAxiomA1`,
  `Papers.arxiv_2405_06813.SatisfiesAxiomA2`, `Papers.arxiv_2405_06813.SatisfiesAxiomA3`,
  `Papers.arxiv_2405_06813.IsValidSpreadMeasure`, `Papers.arxiv_2405_06813.IsDDispersion`

## Source correspondence

Read against `manuscript.tex` (`arXiv:2405.06813v1`):

* Section 1 (`manuscript.tex:69-91`) & Appendix (`manuscript.tex:270-286`):
  `generalDistanceVarianceSq`, `generalDistanceVariance`, `twoValuedDistance`,
  `twoValuedDistanceVariance`, `distanceVarianceSq`, `distanceVariance`,
  `pmfDistanceVariance`, `alphaDistanceVariance`, `gaussianKernelDistanceVariance`,
  `unbiasedDistanceVarianceSqEstimator`, `paperPrintedEstimator`.
* Section 2.1 (`manuscript.tex:105-142`): `oneHotVec`, `probCenter`, `geomSpread`,
  `giniIndex`, `tsallisEntropyInt`, `shannonEntropy`, `finiteExtropy`.
* Section 2.2 (`manuscript.tex:144-179`): `oneHotCovMatrix`, `matrixEntryLpNorm`,
  `matrixEntrySupNorm`, `algSpread`.
* Section 3 (`manuscript.tex:180-250`) & Section 4 (`manuscript.tex:255-258`):
  `StrictMajorizedBy`, `SatisfiesAxiomA1`, `SatisfiesAxiomA2`, `SatisfiesAxiomA3`,
  `IsValidSpreadMeasure`, `IsDDispersion`, `expSpread`, `shiftedExpSpread`, `sinSpread`,
  `linSimilarity`.

## Formalization Notes

See `README.md#formalization-notes` for five statement discrepancies documented in
`arXiv:2405.06813v1` (the missing factor of `2` and middle-term coefficient in the printed
estimator `paperPrintedEstimator`, the factor-of-`2` and `K - 1` offset in the `p = l = 1`
special cases of `geomSpread`, the simplex normalization typo in Example 1, the sufficiency-only
direction of the second-order criterion in Remark 1, and the `K - 1` vertex offset of `expSpread`
under Axiom (A1)).
-/

public section

open Finset Function
open scoped BigOperators

namespace Papers.arxiv_2405_06813

/-! ### 1. Categorical distance variance, kernel variants, and U-statistic estimator -/

section DistanceVarianceDefs

variable {K : ℕ}

/-- Three-copy expectation functional defining the squared categorical distance variance
$\mathbb{E}[d^2(X_1, X_2)] + \mathbb{E}^2[d(X_1, X_2)] - 2\mathbb{E}[d(X_1, X_2) d(X_1, X_3)]$
for a discrete weight vector `π : Fin K → ℝ` and pairwise dissimilarity `d : Fin K → Fin K → ℝ`. -/
def generalDistanceVarianceSq (d : Fin K → Fin K → ℝ) (π : Fin K → ℝ) : ℝ :=
  (∑ k₁ : Fin K, ∑ k₂ : Fin K, π k₁ * π k₂ * (d k₁ k₂) ^ 2) +
    (∑ k₁ : Fin K, ∑ k₂ : Fin K, π k₁ * π k₂ * d k₁ k₂) ^ 2 -
    2 * ∑ k₁ : Fin K, ∑ k₂ : Fin K, ∑ k₃ : Fin K, π k₁ * π k₂ * π k₃ * d k₁ k₂ * d k₁ k₃

/-- Definitional unfolding of `generalDistanceVarianceSq`. -/
theorem generalDistanceVarianceSq_def (d : Fin K → Fin K → ℝ) (π : Fin K → ℝ) :
    generalDistanceVarianceSq d π =
      (∑ k₁ : Fin K, ∑ k₂ : Fin K, π k₁ * π k₂ * (d k₁ k₂) ^ 2) +
        (∑ k₁ : Fin K, ∑ k₂ : Fin K, π k₁ * π k₂ * d k₁ k₂) ^ 2 -
        2 * ∑ k₁ : Fin K, ∑ k₂ : Fin K, ∑ k₃ : Fin K, π k₁ * π k₂ * π k₃ * d k₁ k₂ * d k₁ k₃ := by
  rw [generalDistanceVarianceSq]

/-- Square-root categorical distance variance induced by a pairwise dissimilarity `d`. -/
noncomputable def generalDistanceVariance (d : Fin K → Fin K → ℝ) (π : Fin K → ℝ) : ℝ :=
  Real.sqrt (generalDistanceVarianceSq d π)

/-- Definitional unfolding of `generalDistanceVariance`. -/
theorem generalDistanceVariance_def (d : Fin K → Fin K → ℝ) (π : Fin K → ℝ) :
    generalDistanceVariance d π = Real.sqrt (generalDistanceVarianceSq d π) := by
  rw [generalDistanceVariance]

/-- Two-valued categorical dissimilarity taking value `c₁` on the diagonal and `c₂` off the
diagonal. -/
def twoValuedDistance (c₁ c₂ : ℝ) (k₁ k₂ : Fin K) : ℝ :=
  if k₁ = k₂ then c₁ else c₂

theorem twoValuedDistance_def (c₁ c₂ : ℝ) :
    twoValuedDistance (K := K) c₁ c₂ = fun k₁ k₂ ↦ if k₁ = k₂ then c₁ else c₂ := by
  ext k₁ k₂; rw [twoValuedDistance]

@[simp, grind =]
theorem twoValuedDistance_apply (c₁ c₂ : ℝ) (k₁ k₂ : Fin K) :
    twoValuedDistance c₁ c₂ k₁ k₂ = if k₁ = k₂ then c₁ else c₂ := by
  rw [twoValuedDistance]

/-- Closed-form categorical distance variance for a two-valued dissimilarity with diagonal value
`c₁` and off-diagonal value `c₂`:
$|c_1 - c_2| \sqrt{(\sum_k \pi_k^2)^2 + \sum_k \pi_k^2 - 2\sum_k \pi_k^3}$. -/
noncomputable def twoValuedDistanceVariance (c₁ c₂ : ℝ) (π : Fin K → ℝ) : ℝ :=
  |c₁ - c₂| *
    Real.sqrt ((∑ k : Fin K, (π k) ^ 2) ^ 2 + (∑ k : Fin K, (π k) ^ 2) -
      2 * ∑ k : Fin K, (π k) ^ 3)

theorem twoValuedDistanceVariance_def (c₁ c₂ : ℝ) (π : Fin K → ℝ) :
    twoValuedDistanceVariance c₁ c₂ π =
      |c₁ - c₂| *
        Real.sqrt ((∑ k : Fin K, (π k) ^ 2) ^ 2 + (∑ k : Fin K, (π k) ^ 2) -
          2 * ∑ k : Fin K, (π k) ^ 3) := by
  rw [twoValuedDistanceVariance]

/-- Squared Euclidean categorical distance variance
$\mathcal{V}^2(X) = 2\bigl[(\sum_{k=1}^K \pi_k^2)^2 + \sum_{k=1}^K \pi_k^2 -
2\sum_{k=1}^K \pi_k^3\bigr]$. -/
def distanceVarianceSq (π : Fin K → ℝ) : ℝ :=
  2 * ((∑ k : Fin K, (π k) ^ 2) ^ 2 + (∑ k : Fin K, (π k) ^ 2) - 2 * ∑ k : Fin K, (π k) ^ 3)

theorem distanceVarianceSq_def (π : Fin K → ℝ) :
    distanceVarianceSq π =
      2 * ((∑ k : Fin K, (π k) ^ 2) ^ 2 + (∑ k : Fin K, (π k) ^ 2) -
        2 * ∑ k : Fin K, (π k) ^ 3) := by
  rw [distanceVarianceSq]

/-- Euclidean categorical distance variance $\mathcal{V}(X) = \sqrt{\mathcal{V}^2(X)}$. -/
noncomputable def distanceVariance (π : Fin K → ℝ) : ℝ :=
  Real.sqrt (distanceVarianceSq π)

theorem distanceVariance_def (π : Fin K → ℝ) :
    distanceVariance π = Real.sqrt (distanceVarianceSq π) := by
  rw [distanceVariance]

/-- Categorical distance variance of a `PMF (Fin K)` via its real probability vector. -/
noncomputable def pmfDistanceVariance (P : PMF (Fin K)) : ℝ :=
  distanceVariance P.toProbDist

theorem pmfDistanceVariance_def (P : PMF (Fin K)) :
    pmfDistanceVariance P = distanceVariance P.toProbDist := by
  rw [pmfDistanceVariance]

/-- $\alpha$-distance variance $\mathcal{V}_\alpha(X)$ with exponent `α > 0` on Euclidean
one-hot distances ($d^\alpha(k_1, k_2) = 0$ if $k_1 = k_2$ and $2^{\alpha/2}$ otherwise). -/
noncomputable def alphaDistanceVariance (α : ℝ) (π : Fin K → ℝ) : ℝ :=
  generalDistanceVariance (twoValuedDistance 0 ((2 : ℝ) ^ (α / 2))) π

theorem alphaDistanceVariance_def (α : ℝ) (π : Fin K → ℝ) :
    alphaDistanceVariance α π =
      generalDistanceVariance (twoValuedDistance 0 ((2 : ℝ) ^ (α / 2))) π := by
  rw [alphaDistanceVariance]

/-- Gaussian-kernel distance variance $\mathcal{V}_\kappa(X, \sigma^2)$ with kernel
$\kappa(\mathbf{z}_1, \mathbf{z}_2) = \exp(-\|\mathbf{z}_1 - \mathbf{z}_2\|_2 / \sigma^2)$
for positive bandwidth parameter `σSq > 0`. -/
noncomputable def gaussianKernelDistanceVariance (σSq : ℝ) (π : Fin K → ℝ) : ℝ :=
  generalDistanceVariance (twoValuedDistance 1 (Real.exp (-Real.sqrt 2 / σSq))) π

theorem gaussianKernelDistanceVariance_def (σSq : ℝ) (π : Fin K → ℝ) :
    gaussianKernelDistanceVariance σSq π =
      generalDistanceVariance (twoValuedDistance 1 (Real.exp (-Real.sqrt 2 / σSq))) π := by
  rw [gaussianKernelDistanceVariance]

/-- Exact unbiased fourth-order U-statistic estimator $\widehat{\mathcal{V}^2(X)}$ for sample
size `n ≥ 4` and empirical frequency vector `πHat : Fin K → ℝ` ($\widehat{\pi}_k = N_k / n$):
$$2 \left[ \frac{n^3}{(n-1)(n-2)(n-3)} \left(1 - \sum_k \widehat{\pi}_k^2\right)^2
  - \frac{2n^2}{(n-2)(n-3)} \sum_k \widehat{\pi}_k^3
  + \frac{n(3n+2)}{(n-2)(n-3)} \sum_k \widehat{\pi}_k^2
  - \frac{n(n+2)}{(n-2)(n-3)} \right].$$ -/
noncomputable def unbiasedDistanceVarianceSqEstimator (n : ℕ) (πHat : Fin K → ℝ) : ℝ :=
  let nr : ℝ := (n : ℝ)
  let s2 : ℝ := ∑ k : Fin K, (πHat k) ^ 2
  let s3 : ℝ := ∑ k : Fin K, (πHat k) ^ 3
  2 * (nr ^ 3 / ((nr - 1) * (nr - 2) * (nr - 3)) * (1 - s2) ^ 2 -
    2 * nr ^ 2 / ((nr - 2) * (nr - 3)) * s3 +
    nr * (3 * nr + 2) / ((nr - 2) * (nr - 3)) * s2 -
    nr * (nr + 2) / ((nr - 2) * (nr - 3)))

theorem unbiasedDistanceVarianceSqEstimator_def (n : ℕ) (πHat : Fin K → ℝ) :
    unbiasedDistanceVarianceSqEstimator n πHat =
      2 * ((n : ℝ) ^ 3 / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) *
        (1 - ∑ k : Fin K, (πHat k) ^ 2) ^ 2 -
        2 * (n : ℝ) ^ 2 / (((n : ℝ) - 2) * ((n : ℝ) - 3)) * (∑ k : Fin K, (πHat k) ^ 3) +
        (n : ℝ) * (3 * (n : ℝ) + 2) / (((n : ℝ) - 2) * ((n : ℝ) - 3)) *
          (∑ k : Fin K, (πHat k) ^ 2) -
        (n : ℝ) * ((n : ℝ) + 2) / (((n : ℝ) - 2) * ((n : ℝ) - 3))) := by
  rw [unbiasedDistanceVarianceSqEstimator]

/-- Candidate fourth-order empirical estimator omitting the overall factor of `2` and using
coefficient `-n(n-6)/((n-2)(n-3))` on $\sum_k \widehat{\pi}_k^2$ in place of
`+n(3n+2)/((n-2)(n-3))`. -/
noncomputable def paperPrintedEstimator (n : ℕ) (πHat : Fin K → ℝ) : ℝ :=
  let nr : ℝ := (n : ℝ)
  let s2 : ℝ := ∑ k : Fin K, (πHat k) ^ 2
  let s3 : ℝ := ∑ k : Fin K, (πHat k) ^ 3
  nr ^ 3 / ((nr - 1) * (nr - 2) * (nr - 3)) * (1 - s2) ^ 2 -
    2 * nr ^ 2 / ((nr - 2) * (nr - 3)) * s3 -
    nr * (nr - 6) / ((nr - 2) * (nr - 3)) * s2 -
    nr * (nr + 2) / ((nr - 2) * (nr - 3))

theorem paperPrintedEstimator_def (n : ℕ) (πHat : Fin K → ℝ) :
    paperPrintedEstimator n πHat =
      (n : ℝ) ^ 3 / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) *
        (1 - ∑ k : Fin K, (πHat k) ^ 2) ^ 2 -
        2 * (n : ℝ) ^ 2 / (((n : ℝ) - 2) * ((n : ℝ) - 3)) * (∑ k : Fin K, (πHat k) ^ 3) -
        (n : ℝ) * ((n : ℝ) - 6) / (((n : ℝ) - 2) * ((n : ℝ) - 3)) *
          (∑ k : Fin K, (πHat k) ^ 2) -
        (n : ℝ) * ((n : ℝ) + 2) / (((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
  rw [paperPrintedEstimator]

end DistanceVarianceDefs

/-! ### 2. Geometric representation, generalized class $\Delta_g$, and entropies -/

section GeometricDefs

variable {K : ℕ}

/-- One-hot encoded vector $\mathbf{Z}(k) \in \mathbb{R}^K$ (`EuclideanSpace ℝ (Fin K)`)
having `1` at coordinate `k` and `0` elsewhere. -/
noncomputable def oneHotVec (k : Fin K) : EuclideanSpace ℝ (Fin K) :=
  (WithLp.equiv 2 (Fin K → ℝ)).symm (Pi.single k 1)

theorem oneHotVec_def (k : Fin K) :
    oneHotVec k = (WithLp.equiv 2 (Fin K → ℝ)).symm (Pi.single k 1) := by
  rw [oneHotVec]

@[simp, grind =]
theorem oneHotVec_apply (k i : Fin K) :
    (oneHotVec k : Fin K → ℝ) i = if i = k then 1 else 0 := by
  classical
  simp [oneHotVec]

/-- Geometric center (expectation vector) $\mathbb{E}[\mathbf{Z}] = (\pi_1, \dots, \pi_K)$
in `EuclideanSpace ℝ (Fin K)`. -/
noncomputable def probCenter (π : Fin K → ℝ) : EuclideanSpace ℝ (Fin K) :=
  (WithLp.equiv 2 (Fin K → ℝ)).symm π

theorem probCenter_def (π : Fin K → ℝ) :
    probCenter π = (WithLp.equiv 2 (Fin K → ℝ)).symm π := by
  rw [probCenter]

@[simp, grind =]
theorem probCenter_apply (π : Fin K → ℝ) (i : Fin K) :
    (probCenter π : Fin K → ℝ) i = π i := by
  rw [probCenter]; rfl

/-- Generalized geometric spread measure
$\Delta_g(X, w, l, p) = \sum_{k=1}^K w(\pi_k) |\mathbf{Z}(k) - \mathbb{E}[\mathbf{Z}]|_p^l$
for finite real exponents `p > 0` and `l`, where
$|\mathbf{Z}(k) - \mathbb{E}[\mathbf{Z}]|_p = \bigl(|1 - \pi_k|^p + \sum_{k' \neq k}
|\pi_{k'}|^p\bigr)^{1/p}$. -/
noncomputable def geomSpread (w : ℝ → ℝ) (l p : ℝ) (π : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, w (π k) *
    ((|1 - π k| ^ p + ∑ k' ∈ univ.erase k, |π k'| ^ p) ^ (1 / p)) ^ l

theorem geomSpread_def (w : ℝ → ℝ) (l p : ℝ) (π : Fin K → ℝ) :
    geomSpread w l p π =
      ∑ k : Fin K, w (π k) *
        ((|1 - π k| ^ p + ∑ k' ∈ univ.erase k, |π k'| ^ p) ^ (1 / p)) ^ l := by
  rw [geomSpread]

/-- Gini index (Gini–Simpson diversity / quadratic Tsallis entropy)
$G(X) = 1 - \sum_{k=1}^K \pi_k^2$. -/
def giniIndex (π : Fin K → ℝ) : ℝ :=
  1 - ∑ k : Fin K, (π k) ^ 2

theorem giniIndex_def (π : Fin K → ℝ) :
    giniIndex π = 1 - ∑ k : Fin K, (π k) ^ 2 := by
  rw [giniIndex]

/-- Tsallis entropy $H_m(X) = \frac{1}{m - 1}\bigl(1 - \sum_{k=1}^K \pi_k^m\bigr)$ for integer
order `m > 1` (agreeing with `InformationTheory.tsallisEntropy (m : ℝ) π`). -/
noncomputable def tsallisEntropyInt (m : ℕ) (π : Fin K → ℝ) : ℝ :=
  (1 - ∑ k : Fin K, (π k) ^ m) / ((m : ℝ) - 1)

theorem tsallisEntropyInt_def (m : ℕ) (π : Fin K → ℝ) :
    tsallisEntropyInt m π = (1 - ∑ k : Fin K, (π k) ^ m) / ((m : ℝ) - 1) := by
  rw [tsallisEntropyInt]

/-- Discrete Shannon entropy $H_1(X) = -\sum_{k=1}^K \pi_k \log \pi_k$, delegating directly to
`InformationTheory.finiteShannonEntropy`. -/
noncomputable def shannonEntropy (π : Fin K → ℝ) : ℝ :=
  InformationTheory.finiteShannonEntropy π

theorem shannonEntropy_def (π : Fin K → ℝ) :
    shannonEntropy π = InformationTheory.finiteShannonEntropy π := by
  rw [shannonEntropy]

/-- Discrete extropy $J(X) = -\sum_{k=1}^K (1 - \pi_k) \log(1 - \pi_k)$ (Lad et al., 2015),
the complementary dual of Shannon entropy. -/
noncomputable def finiteExtropy (π : Fin K → ℝ) : ℝ :=
  -∑ k : Fin K, (1 - π k) * Real.log (1 - π k)

theorem finiteExtropy_def (π : Fin K → ℝ) :
    finiteExtropy π = -∑ k : Fin K, (1 - π k) * Real.log (1 - π k) := by
  rw [finiteExtropy]

end GeometricDefs

/-! ### 3. Algebraic representation: covariance matrix $V(\mathbf{Z})$ and $\Delta_a(X, p)$ -/

section AlgebraicDefs

variable {K : ℕ}

/-- Variance-covariance matrix $V(\mathbf{Z}) \in \mathbb{R}^{K \times K}$ of the one-hot
encoding $\mathbf{Z}$, with diagonal entries $\pi_k(1 - \pi_k)$ and off-diagonal entries
$-\pi_k \pi_{k'}$. -/
def oneHotCovMatrix (π : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k k' ↦ if k = k' then π k * (1 - π k) else -(π k * π k')

theorem oneHotCovMatrix_def (π : Fin K → ℝ) :
    oneHotCovMatrix π =
      Matrix.of fun k k' ↦ if k = k' then π k * (1 - π k) else -(π k * π k') := by
  rw [oneHotCovMatrix]

@[simp, grind =]
theorem oneHotCovMatrix_apply (π : Fin K → ℝ) (k k' : Fin K) :
    oneHotCovMatrix π k k' = if k = k' then π k * (1 - π k) else -(π k * π k') := by
  rw [oneHotCovMatrix, Matrix.of_apply]

/-- Entrywise $L_p$ norm $\|M\|_p = \bigl(\sum_{k, k'} |M_{k, k'}|^p\bigr)^{1/p}$ of a finite
real matrix `M` for `0 < p`. -/
noncomputable def matrixEntryLpNorm (p : ℝ) (M : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  (∑ k : Fin K, ∑ k' : Fin K, |M k k'| ^ p) ^ (1 / p)

theorem matrixEntryLpNorm_def (p : ℝ) (M : Matrix (Fin K) (Fin K) ℝ) :
    matrixEntryLpNorm p M = (∑ k : Fin K, ∑ k' : Fin K, |M k k'| ^ p) ^ (1 / p) := by
  rw [matrixEntryLpNorm]

/-- Entrywise $L_\infty$ (max) norm $\|M\|_\infty = \sup_{k, k'} |M_{k, k'}|$ on nonempty finite
index types (defined via `Finset.sup'` on `univ ×ˢ univ`). -/
def matrixEntrySupNorm [NeZero K] (M : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  (univ ×ˢ univ).sup'
    ⟨(⟨0, NeZero.pos K⟩, ⟨0, NeZero.pos K⟩), mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩
    fun ij : Fin K × Fin K ↦ |M ij.1 ij.2|

theorem matrixEntrySupNorm_def [NeZero K] (M : Matrix (Fin K) (Fin K) ℝ) :
    matrixEntrySupNorm M =
      (univ ×ˢ univ).sup'
        ⟨(⟨0, NeZero.pos K⟩, ⟨0, NeZero.pos K⟩), mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩
        fun ij : Fin K × Fin K ↦ |M ij.1 ij.2| := by
  rw [matrixEntrySupNorm]

/-- Algebraic spread extension $\Delta_a(X, p) = \|V(\mathbf{Z})\|_p$ for finite `0 < p`. -/
noncomputable def algSpread (p : ℝ) (π : Fin K → ℝ) : ℝ :=
  matrixEntryLpNorm p (oneHotCovMatrix π)

theorem algSpread_def (p : ℝ) (π : Fin K → ℝ) :
    algSpread p π = matrixEntryLpNorm p (oneHotCovMatrix π) := by
  rw [algSpread]

end AlgebraicDefs

/-! ### 4. Strict majorization, spread axioms (A1)–(A3), and candidate functionals -/

section AxiomDefs

variable {K : ℕ}

/-- Strict majorization $\pi \prec_s \pi'$ on `Fin K → ℝ`: $\pi \prec \pi'$ (`TauCeti.MajorizedBy`)
and $\pi'$ does not majorize $\pi$ (equivalently, $\pi'$ is not a coordinate permutation of $\pi$,
or at least one sorted tail sum inequality is strict). -/
def StrictMajorizedBy (π π' : Fin K → ℝ) : Prop :=
  TauCeti.MajorizedBy π π' ∧ ¬TauCeti.MajorizedBy π' π

theorem strictMajorizedBy_def (π π' : Fin K → ℝ) :
    StrictMajorizedBy π π' ↔ TauCeti.MajorizedBy π π' ∧ ¬TauCeti.MajorizedBy π' π := by
  rw [StrictMajorizedBy]

@[simp, grind =]
theorem strictMajorizedBy_iff (π π' : Fin K → ℝ) :
    StrictMajorizedBy π π' ↔ TauCeti.MajorizedBy π π' ∧ ¬TauCeti.MajorizedBy π' π := by
  rw [StrictMajorizedBy]

/-- **Axiom (A1)** (nonnegativity and vertex degeneracy characterization): $\Delta(\pi) \ge 0$ for
every probability distribution $\pi \in \mathcal{S}^K$, with equality $\Delta(\pi) = 0$ if and
only if $\pi_k = 1$ for some category $k$. -/
def SatisfiesAxiomA1 (Δ : (Fin K → ℝ) → ℝ) : Prop :=
  ∀ π : Fin K → ℝ, ProbabilityTheory.IsProbDist π →
    0 ≤ Δ π ∧ (Δ π = 0 ↔ ∃ k : Fin K, π k = 1)

theorem satisfiesAxiomA1_def (Δ : (Fin K → ℝ) → ℝ) :
    SatisfiesAxiomA1 Δ ↔
      ∀ π : Fin K → ℝ, ProbabilityTheory.IsProbDist π →
        0 ≤ Δ π ∧ (Δ π = 0 ↔ ∃ k : Fin K, π k = 1) := by
  rw [SatisfiesAxiomA1]

/-- **Axiom (A2)** (continuous differentiability on the relative interior of the probability
simplex): $\Delta$ is $C^1$ on $\{\pi \in \mathcal{S}^K \mid \forall k, 0 < \pi_k\}$. -/
def SatisfiesAxiomA2 (Δ : (Fin K → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ 1 Δ {π : Fin K → ℝ | ProbabilityTheory.IsProbDist π ∧ ∀ k : Fin K, 0 < π k}

theorem satisfiesAxiomA2_def (Δ : (Fin K → ℝ) → ℝ) :
    SatisfiesAxiomA2 Δ ↔
      ContDiffOn ℝ 1 Δ
        {π : Fin K → ℝ | ProbabilityTheory.IsProbDist π ∧ ∀ k : Fin K, 0 < π k} := by
  rw [SatisfiesAxiomA2]

/-- **Axiom (A3)** (strict Schur-concavity): if $\pi, \pi' \in \mathcal{S}^K$ satisfy
$\pi \prec_s \pi'$, then $\Delta(\pi') < \Delta(\pi)$. -/
def SatisfiesAxiomA3 (Δ : (Fin K → ℝ) → ℝ) : Prop :=
  ∀ π π' : Fin K → ℝ, ProbabilityTheory.IsProbDist π → ProbabilityTheory.IsProbDist π' →
    StrictMajorizedBy π π' → Δ π' < Δ π

theorem satisfiesAxiomA3_def (Δ : (Fin K → ℝ) → ℝ) :
    SatisfiesAxiomA3 Δ ↔
      ∀ π π' : Fin K → ℝ, ProbabilityTheory.IsProbDist π → ProbabilityTheory.IsProbDist π' →
        StrictMajorizedBy π π' → Δ π' < Δ π := by
  rw [SatisfiesAxiomA3]

/-- A functional $\Delta : (\mathrm{Fin}\,K \to \mathbb{R}) \to \mathbb{R}$ is a valid categorical
spread measure if it satisfies Axioms (A1), (A2), and (A3). -/
def IsValidSpreadMeasure (Δ : (Fin K → ℝ) → ℝ) : Prop :=
  SatisfiesAxiomA1 Δ ∧ SatisfiesAxiomA2 Δ ∧ SatisfiesAxiomA3 Δ

theorem isValidSpreadMeasure_def (Δ : (Fin K → ℝ) → ℝ) :
    IsValidSpreadMeasure Δ ↔
      SatisfiesAxiomA1 Δ ∧ SatisfiesAxiomA2 Δ ∧ SatisfiesAxiomA3 Δ := by
  rw [IsValidSpreadMeasure]

/-- Gilula & Haberman's (1995) **D-dispersion** predicate on the probability simplex: $\Delta$ is
continuous, symmetric (permutation-invariant), concave, non-negative, vanishes on every vertex
distribution, and attains its maximum at the uniform distribution. -/
def IsDDispersion (Δ : (Fin K → ℝ) → ℝ) : Prop :=
  ContinuousOn Δ {π : Fin K → ℝ | ProbabilityTheory.IsProbDist π} ∧
  TauCeti.IsPermInvariantOn {π : Fin K → ℝ | ProbabilityTheory.IsProbDist π} Δ ∧
  ConcaveOn ℝ {π : Fin K → ℝ | ProbabilityTheory.IsProbDist π} Δ ∧
  (∀ π : Fin K → ℝ, ProbabilityTheory.IsProbDist π → 0 ≤ Δ π) ∧
  (∀ k : Fin K, Δ (Pi.single k 1) = 0)

theorem isDDispersion_def (Δ : (Fin K → ℝ) → ℝ) :
    IsDDispersion Δ ↔
      ContinuousOn Δ {π : Fin K → ℝ | ProbabilityTheory.IsProbDist π} ∧
      TauCeti.IsPermInvariantOn {π : Fin K → ℝ | ProbabilityTheory.IsProbDist π} Δ ∧
      ConcaveOn ℝ {π : Fin K → ℝ | ProbabilityTheory.IsProbDist π} Δ ∧
      (∀ π : Fin K → ℝ, ProbabilityTheory.IsProbDist π → 0 ≤ Δ π) ∧
      (∀ k : Fin K, Δ (Pi.single k 1) = 0) := by
  rw [IsDDispersion]

/-- Exponential $p = 1$ spread candidate $\sum_{k=1}^K \exp(\pi_k)(1 - \pi_k)$. -/
noncomputable def expSpread (π : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, Real.exp (π k) * (1 - π k)

theorem expSpread_def (π : Fin K → ℝ) :
    expSpread π = ∑ k : Fin K, Real.exp (π k) * (1 - π k) := by
  rw [expSpread]

/-- Zero-vertex-normalized exponential $p = 1$ spread measure
$\sum_{k=1}^K (\exp(\pi_k) - 1)(1 - \pi_k)$ satisfying (A1)–(A3) for all $K \ge 1$. -/
noncomputable def shiftedExpSpread (π : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (Real.exp (π k) - 1) * (1 - π k)

theorem shiftedExpSpread_def (π : Fin K → ℝ) :
    shiftedExpSpread π = ∑ k : Fin K, (Real.exp (π k) - 1) * (1 - π k) := by
  rw [shiftedExpSpread]

/-- Trigonometric $p = 1$ spread measure $\sum_{k=1}^K \sin(\pi_k)(1 - \pi_k)$. -/
noncomputable def sinSpread (π : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, Real.sin (π k) * (1 - π k)

theorem sinSpread_def (π : Fin K → ℝ) :
    sinSpread π = ∑ k : Fin K, Real.sin (π k) * (1 - π k) := by
  rw [sinSpread]

/-- Lin's (1998) information-theoretic categorical measure
$\frac{\log \pi_k + \log \pi_{k'} - 2\log(\pi_k + \pi_{k'})}{2\log(\pi_k + \pi_{k'})}$. -/
noncomputable def linSimilarity (π : Fin K → ℝ) (k k' : Fin K) : ℝ :=
  (Real.log (π k) + Real.log (π k') - 2 * Real.log (π k + π k')) /
    (2 * Real.log (π k + π k'))

theorem linSimilarity_def (π : Fin K → ℝ) (k k' : Fin K) :
    linSimilarity π k k' =
      (Real.log (π k) + Real.log (π k') - 2 * Real.log (π k + π k')) /
        (2 * Real.log (π k + π k')) := by
  rw [linSimilarity]

end AxiomDefs

end Papers.arxiv_2405_06813
