module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadali Mohammadi, Zahra Mobini, Hien
   Quoc Ngo, Michail Matthaiou, "Next Generation Multiple Access with Cell-Free Massive MIMO",
   arXiv:2408.14598 (v1), https://arxiv.org/abs/2408.14598. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
public import PaperLib.Probability.RandomMatrix.GaussianTraceLemma
public import PaperLib.Probability.RandomMatrix.OrthogonalProjectionMean
public import PaperLib.Probability.RandomMatrix.WishartInverseTrace
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Cell-Free Massive MIMO: Random Matrix Preliminaries (Lemmas 1, 3, and 6)

This module formalizes the three random-matrix preliminary lemmas in Section II-D of Mohammadi,
Mobini, Ngo, and Matthaiou, *Next Generation Multiple Access with Cell-Free Massive MIMO*
(`arXiv:2408.14598v1`), under standard Lean axioms:

* **Lemma 1** (`\label{lemma:tracelemma}`, Equations 5–8): asymptotic trace lemma for independent
  $\mathbf{x}, \mathbf{w} \sim \mathcal{CN}(\mathbf{0}, \frac{1}{M}\mathbf{I}_M)$ and sequences
  $\mathbf{A}_M \in \mathbb{C}^{M \times M}$ with uniformly bounded Euclidean spectral norm
  (convergence in probability and almost surely, cross-form convergence, mean-square squared-form
  convergence, and $O(M^{-p/2})$ $p$-th moment bounds for all $p > 0$).
* **Lemma 3** (`\label{lemma:Wishart}`, Equation 10): inverse trace expectation
  $\mathbb{E}[\mathrm{tr}(\mathbf{X}^{-1})] = \frac{K}{N - K}$ for a $K \times K$ central complex
  Wishart matrix $\mathbf{X}$ with $N > K$ degrees of freedom and identity covariance
  $\mathbf{I}_K$ (together with the distinct real Wishart complement $\frac{K}{N - K - 1}$ for
  $N \ge K + 2$).
* **Lemma 6** (`\label{Lemma:B}`, Equation 13): expected orthogonal complement projection
  $\mathbb{E}[\mathbf{I}_M - \mathbf{R}^H(\mathbf{R}\mathbf{R}^H)^{-1}\mathbf{R}] =
  \frac{M - N}{M}\mathbf{I}_M$ ($M > N$) for right-unitary-invariant random matrices
  $\mathbf{R} \in \mathbb{C}^{N \times M}$ with almost surely nonsingular $\mathbf{R}\mathbf{R}^H$,
  and specifically for standard proper complex Gaussian matrices.

## Main declarations

* `Papers.arxiv_2408_14598.lemma1_opNorm_le_iff`,
  `Papers.arxiv_2408_14598.lemma1_traceLemma_tendsto_in_prob`,
  `Papers.arxiv_2408_14598.lemma1_traceLemma_ae_tendsto`,
  `Papers.arxiv_2408_14598.lemma1_traceLemma_cross_l2_eq`,
  `Papers.arxiv_2408_14598.lemma1_traceLemma_cross_l2_le`,
  `Papers.arxiv_2408_14598.lemma1_traceLemma_cross_tendsto_in_prob`,
  `Papers.arxiv_2408_14598.lemma1_traceLemma_sq_diff_tendsto_zero`,
  `Papers.arxiv_2408_14598.lemma1_traceLemma_moment_bound`,
  `Papers.arxiv_2408_14598.lemma1_traceLemma_isBigO_moment`: spectral-norm characterization and
  all parts of Lemma 1 (Equations 5–8).
* `Papers.arxiv_2408_14598.lemma3_complexWishart_inv_eq`,
  `Papers.arxiv_2408_14598.lemma3_complexWishart_trace_inv_eq`,
  `Papers.arxiv_2408_14598.lemma3_complexWishart_trace_inv_hasLaw`,
  `Papers.arxiv_2408_14598.lemma3_realWishart_trace_inv_eq`: Lemma 3 (Equation 10).
* `Papers.arxiv_2408_14598.orthogonalComplementProj`,
  `Papers.arxiv_2408_14598.lemma6_integral_orthogonalComplementProj_of_rightUnitaryInvariant`,
  `Papers.arxiv_2408_14598.lemma6_integral_orthogonalComplementProj_stdComplexGaussian`,
  `Papers.arxiv_2408_14598.lemma6_integral_orthogonalComplementProj_hasLaw`: Lemma 6
  (Equation 13).

## Source correspondence

* `Final_CameraReady.tex`, Section II-D:
  * Lemma 1 (`\label{lemma:tracelemma}`, lines 1023–1035, Equations 5–8). Note that line 1032
    prints $N^{p/2}$ in the denominator of Equation (8), which is a typographical slip for
    $M^{p/2}$ matching the vector dimension $M$ in Equations (5)–(7).
  * Lemma 3 (`\label{lemma:Wishart}`, lines 1042–1049, Equation 10), requiring $K < N$ for
    integrability of $\mathbf{X}^{-1}$ under the central complex Wishart law.
  * Lemma 6 (`\label{Lemma:B}`, lines 1068–1077, Equation 13), requiring right-unitary invariance
    of $\mathbf{R}$ (such as i.i.d. $\mathcal{CN}(0, 1)$ entries) and $M > N$.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator ComplexOrder Topology

namespace Papers.arxiv_2408_14598

/-! ### Lemma 1: Trace Lemma (Equations 5–8) -/

/-- Spectral operator-norm characterization: `∀ v, ‖A v‖ ≤ C ‖v‖` on `EuclideanSpace ℂ (Fin M)` is
equivalent to the continuous linear map operator norm bound `‖A‖_op ≤ C`. -/
theorem lemma1_opNorm_le_iff {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) {C : ℝ} (hC : 0 ≤ C) :
    (∀ v : EuclideanSpace ℂ (Fin M), ‖Matrix.toEuclideanLin A v‖ ≤ C * ‖v‖) ↔
      ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ C :=
  ProbabilityTheory.opNorm_toEuclideanLin_le_iff A hC

/-- **Lemma 1, Equation (5)** (convergence in probability): for
$\mathbf{x} \sim \mathcal{CN}(\mathbf{0}, \frac{1}{M}\mathbf{I}_M)$ and deterministic matrices
$\mathbf{A}_M \in \mathbb{C}^{M \times M}$ with uniformly bounded spectral norm,
$\mathbf{x}^H \mathbf{A}_M \mathbf{x} - \frac{1}{M}\mathrm{tr}(\mathbf{A}_M) \to 0$ in probability
as $M \to \infty$. -/
theorem lemma1_traceLemma_tendsto_in_prob
    (A : ∀ M : ℕ, Matrix (Fin M) (Fin M) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ (M : ℕ) (v : EuclideanSpace ℂ (Fin M)), ‖Matrix.toEuclideanLin (A M) v‖ ≤ C * ‖v‖)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun M : ℕ ↦
        (properComplexGaussianMeasure (0 : Fin M → ℂ)
            (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).real
          {x : Fin M → ℂ | ε ≤ ‖star x ⬝ᵥ (A M *ᵥ x) - ((M : ℂ)⁻¹) * (A M).trace‖})
      atTop (nhds 0) :=
  ProbabilityTheory.traceLemma_tendsto_in_prob A hC hA hε

/-- **Lemma 1, Equation (5)** (almost sure convergence): on the infinite product space of
$\mathbf{x}_M \sim \mathcal{CN}(\mathbf{0}, \frac{1}{M}\mathbf{I}_M)$,
$\mathbf{x}_M^H \mathbf{A}_M \mathbf{x}_M - \frac{1}{M}\mathrm{tr}(\mathbf{A}_M) \to 0$ almost
surely as $M \to \infty$ under a uniform spectral norm bound. -/
theorem lemma1_traceLemma_ae_tendsto
    (A : ∀ M : ℕ, Matrix (Fin M) (Fin M) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ (M : ℕ) (v : EuclideanSpace ℂ (Fin M)), ‖Matrix.toEuclideanLin (A M) v‖ ≤ C * ‖v‖) :
    ∀ᵐ ω ∂(Measure.infinitePi fun M : ℕ ↦
        properComplexGaussianMeasure (0 : Fin M → ℂ)
          (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))),
      Tendsto (fun M : ℕ ↦ star (ω M) ⬝ᵥ (A M *ᵥ ω M) - ((M : ℂ)⁻¹) * (A M).trace)
        atTop (nhds 0) :=
  ProbabilityTheory.traceLemma_ae_tendsto A hC hA

/-- Exact second moment of the independent cross quadratic form $\mathbf{x}^H \mathbf{A} \mathbf{w}$
for independent $\mathbf{x}, \mathbf{w} \sim \mathcal{CN}(\mathbf{0}, \frac{1}{M}\mathbf{I}_M)$. -/
theorem lemma1_traceLemma_cross_l2_eq {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    ∫ p : (Fin M → ℂ) × (Fin M → ℂ), ‖star p.1 ⬝ᵥ (A *ᵥ p.2)‖ ^ 2
      ∂((properComplexGaussianMeasure (0 : Fin M → ℂ)
          (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).prod
        (properComplexGaussianMeasure (0 : Fin M → ℂ)
          (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)))) =
      ((M : ℝ)⁻¹) ^ 2 * ∑ i : Fin M, ∑ j : Fin M, ‖A i j‖ ^ 2 :=
  ProbabilityTheory.traceLemma_cross_l2_eq A

/-- Non-asymptotic $L^2$ bound $\mathbb{E}[|\mathbf{x}^H \mathbf{A} \mathbf{w}|^2] \le C^2 / M$
under the spectral norm bound $\|\mathbf{A}\|_{\mathrm{op}} \le C$. -/
theorem lemma1_traceLemma_cross_l2_le {M : ℕ} (hM : 0 < M) (A : Matrix (Fin M) (Fin M) ℂ) {C : ℝ}
    (hC : 0 ≤ C)
    (hA : ∀ v : EuclideanSpace ℂ (Fin M), ‖Matrix.toEuclideanLin A v‖ ≤ C * ‖v‖) :
    ∫ p : (Fin M → ℂ) × (Fin M → ℂ), ‖star p.1 ⬝ᵥ (A *ᵥ p.2)‖ ^ 2
      ∂((properComplexGaussianMeasure (0 : Fin M → ℂ)
          (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).prod
        (properComplexGaussianMeasure (0 : Fin M → ℂ)
          (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)))) ≤
      C ^ 2 / (M : ℝ) :=
  ProbabilityTheory.traceLemma_cross_l2_le hM A hC hA

/-- **Lemma 1, Equation (6)**: for independent
$\mathbf{x}, \mathbf{w} \sim \mathcal{CN}(\mathbf{0}, \frac{1}{M}\mathbf{I}_M)$ and uniformly
spectral-norm-bounded $\mathbf{A}_M$, $\mathbf{x}^H \mathbf{A}_M \mathbf{w} \to 0$ in probability
as $M \to \infty$. -/
theorem lemma1_traceLemma_cross_tendsto_in_prob
    (A : ∀ M : ℕ, Matrix (Fin M) (Fin M) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ (M : ℕ) (v : EuclideanSpace ℂ (Fin M)), ‖Matrix.toEuclideanLin (A M) v‖ ≤ C * ‖v‖)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun M : ℕ ↦
        ((properComplexGaussianMeasure (0 : Fin M → ℂ)
            (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).prod
          (properComplexGaussianMeasure (0 : Fin M → ℂ)
            (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)))).real
          {p : (Fin M → ℂ) × (Fin M → ℂ) | ε ≤ ‖star p.1 ⬝ᵥ (A M *ᵥ p.2)‖})
      atTop (nhds 0) :=
  ProbabilityTheory.traceLemma_cross_tendsto_in_prob A hC hA hε

/-- **Lemma 1, Equation (7)**: mean-square convergence
$\mathbb{E}[|(\mathbf{x}^H \mathbf{A}_M \mathbf{x})^2 - (\frac{1}{M}\mathrm{tr}(\mathbf{A}_M))^2|^2]
\to 0$ as $M \to \infty$ under a uniform spectral norm bound. -/
theorem lemma1_traceLemma_sq_diff_tendsto_zero
    (A : ∀ M : ℕ, Matrix (Fin M) (Fin M) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ (M : ℕ) (v : EuclideanSpace ℂ (Fin M)), ‖Matrix.toEuclideanLin (A M) v‖ ≤ C * ‖v‖) :
    Tendsto (fun M : ℕ ↦
        ∫ x : Fin M → ℂ,
          ‖(star x ⬝ᵥ (A M *ᵥ x)) ^ 2 - (((M : ℂ)⁻¹) * (A M).trace) ^ 2‖ ^ 2
          ∂(properComplexGaussianMeasure (0 : Fin M → ℂ)
            (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))))
      atTop (nhds 0) :=
  ProbabilityTheory.traceLemma_sq_diff_tendsto_zero A hC hA

/-- **Lemma 1, Equation (8)** (explicit non-asymptotic moment bound): for every $p > 0$, there
exists $K \ge 0$ depending only on $p$ such that
$\mathbb{E}[|\mathbf{x}^H \mathbf{A} \mathbf{x} - \frac{1}{M}\mathrm{tr}(\mathbf{A})|^p] \le
K C^p M^{-p/2}$ whenever $\|\mathbf{A}\|_{\mathrm{op}} \le C$. -/
theorem lemma1_traceLemma_moment_bound {p : ℝ} (hp : 0 < p) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {M : ℕ}, 0 < M → ∀ (A : Matrix (Fin M) (Fin M) ℂ) {C : ℝ}, 0 ≤ C →
        (∀ v : EuclideanSpace ℂ (Fin M), ‖Matrix.toEuclideanLin A v‖ ≤ C * ‖v‖) →
        ∫ x : Fin M → ℂ, ‖star x ⬝ᵥ (A *ᵥ x) - ((M : ℂ)⁻¹) * A.trace‖ ^ p
          ∂(properComplexGaussianMeasure (0 : Fin M → ℂ)
            (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) ≤
          K * C ^ p * (M : ℝ) ^ (-p / 2) :=
  ProbabilityTheory.traceLemma_moment_bound hp

/-- **Lemma 1, Equation (8)** (big-O form): for every $p > 0$ and uniformly spectral-norm-bounded
sequence $\mathbf{A}_M$,
$\mathbb{E}[|\mathbf{x}^H \mathbf{A}_M \mathbf{x} - \frac{1}{M}\mathrm{tr}(\mathbf{A}_M)|^p] =
\mathcal{O}(M^{-p/2})$ as $M \to \infty$ (the source text line 1032 prints $N^{p/2}$ for the
vector dimension $M^{p/2}$). -/
theorem lemma1_traceLemma_isBigO_moment {p : ℝ} (hp : 0 < p)
    (A : ∀ M : ℕ, Matrix (Fin M) (Fin M) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ (M : ℕ) (v : EuclideanSpace ℂ (Fin M)), ‖Matrix.toEuclideanLin (A M) v‖ ≤ C * ‖v‖) :
    (fun M : ℕ ↦
        ∫ x : Fin M → ℂ, ‖star x ⬝ᵥ (A M *ᵥ x) - ((M : ℂ)⁻¹) * (A M).trace‖ ^ p
          ∂(properComplexGaussianMeasure (0 : Fin M → ℂ)
            (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)))) =O[atTop]
      (fun M : ℕ ↦ (M : ℝ) ^ (-p / 2)) :=
  ProbabilityTheory.traceLemma_isBigO_moment hp A hC hA

/-- Non-vacuity witness for Lemma 1: a concrete sequence of non-scalar, non-Hermitian complex
matrices with uniform spectral norm bound `C = 1` satisfying Lemma 1. -/
theorem lemma1_nonHermitian_witness :
    ∃ A : ∀ M : ℕ, Matrix (Fin M) (Fin M) ℂ,
      (∀ M : ℕ, 2 ≤ M → ∀ c : ℂ, A M ≠ c • (1 : Matrix (Fin M) (Fin M) ℂ)) ∧
      (∀ M : ℕ, 2 ≤ M → ¬ (A M).IsHermitian) ∧
      (∀ (M : ℕ) (v : EuclideanSpace ℂ (Fin M)),
        ‖Matrix.toEuclideanLin (A M) v‖ ≤ (1 : ℝ) * ‖v‖) ∧
      (∀ {ε : ℝ}, 0 < ε →
        Tendsto (fun M : ℕ ↦
            (properComplexGaussianMeasure (0 : Fin M → ℂ)
                (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).real
              {x : Fin M → ℂ | ε ≤ ‖star x ⬝ᵥ (A M *ᵥ x) - ((M : ℂ)⁻¹) * (A M).trace‖})
          atTop (nhds 0)) :=
  ProbabilityTheory.exists_complexGaussianTraceLemma_witness

/-! ### Lemma 3: Inverse Wishart Trace Expectation (Equation 10) -/

private def traceCLM (K : ℕ) : Matrix (Fin K) (Fin K) ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin K) ℂ ℂ)

/-- Inverse matrix expectation of a $K \times K$ central complex Wishart matrix
$\mathbf{X} \sim \mathcal{CW}_K(N, \mathbf{I}_K)$ with $N > K$ degrees of freedom:
$\mathbb{E}[\mathbf{X}^{-1}] = \frac{1}{N - K}\mathbf{I}_K$. -/
theorem lemma3_complexWishart_inv_eq {N K : ℕ} (hKN : K < N) :
    ∫ X : Matrix (Fin K) (Fin K) ℂ, X⁻¹ ∂stdComplexWishartMeasure N K =
      ((N : ℂ) - (K : ℂ))⁻¹ • (1 : Matrix (Fin K) (Fin K) ℂ) :=
  ProbabilityTheory.integral_inv_stdComplexWishartMeasure hKN

/-- **Lemma 3, Equation (10)**: for a $K \times K$ central complex Wishart matrix $\mathbf{X}$ with
$N > K$ degrees of freedom and covariance matrix $\mathbf{I}_K$,
$\mathbb{E}[\mathrm{tr}(\mathbf{X}^{-1})] = \frac{K}{N - K}$. -/
theorem lemma3_complexWishart_trace_inv_eq {N K : ℕ} (hKN : K < N) :
    ∫ X : Matrix (Fin K) (Fin K) ℂ, X⁻¹.trace ∂stdComplexWishartMeasure N K =
      (K : ℂ) / ((N : ℂ) - (K : ℂ)) := by
  have hint := ProbabilityTheory.integrable_inv_stdComplexWishartMeasure hKN
  have hcomm := (traceCLM K).integral_comp_comm hint
  change ∫ X : Matrix (Fin K) (Fin K) ℂ, X⁻¹.trace ∂stdComplexWishartMeasure N K =
    (∫ X : Matrix (Fin K) (Fin K) ℂ, X⁻¹ ∂stdComplexWishartMeasure N K).trace at hcomm
  rw [hcomm, ProbabilityTheory.integral_inv_stdComplexWishartMeasure hKN,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, div_eq_inv_mul]

/-- Real-valued form of **Lemma 3, Equation (10)**: for $\mathbf{X} \sim \mathcal{CW}_K(N,
\mathbf{I}_K)$ with $N > K$,
$\mathbb{E}[\mathrm{Re}(\mathrm{tr}(\mathbf{X}^{-1}))] = \frac{K}{N - K}$. -/
theorem lemma3_complexWishart_trace_inv_re_eq {N K : ℕ} (hKN : K < N) :
    ∫ X : Matrix (Fin K) (Fin K) ℂ, X⁻¹.trace.re ∂stdComplexWishartMeasure N K =
      (K : ℝ) / ((N : ℝ) - (K : ℝ)) := by
  have hint : Integrable (fun X : Matrix (Fin K) (Fin K) ℂ ↦ X⁻¹.trace)
      (stdComplexWishartMeasure N K) :=
    (traceCLM K).integrable_comp (ProbabilityTheory.integrable_inv_stdComplexWishartMeasure hKN)
  have hcomm := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomm
  rw [hcomm, lemma3_complexWishart_trace_inv_eq hKN]
  have hcast : ((K : ℂ) / ((N : ℂ) - (K : ℂ))) = (((K : ℝ) / ((N : ℝ) - (K : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-- `HasLaw` formulation of **Lemma 3, Equation (10)** for any random matrix $\mathbf{X}$ having
the standard central complex Wishart law $\mathcal{CW}_K(N, \mathbf{I}_K)$ with $N > K$. -/
theorem lemma3_complexWishart_trace_inv_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K : ℕ} (hKN : K < N) {X : Ω → Matrix (Fin K) (Fin K) ℂ}
    (hX : HasLaw X (stdComplexWishartMeasure N K) P) :
    ∫ ω, (X ω)⁻¹.trace ∂P = (K : ℂ) / ((N : ℂ) - (K : ℂ)) := by
  have hinv : Measurable (fun W : Matrix (Fin K) (Fin K) ℂ ↦ W⁻¹) := by
    have heq : (fun W : Matrix (Fin K) (Fin K) ℂ ↦ W⁻¹) =
        fun W ↦ W.det⁻¹ • W.adjugate := funext fun W ↦ by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  have hmeas_inv : Measurable (fun W : Matrix (Fin K) (Fin K) ℂ ↦ W⁻¹.trace) :=
    (traceCLM K).continuous.measurable.comp hinv
  rw [← integral_map hX.aemeasurable hmeas_inv.aestronglyMeasurable, hX.map_eq,
    lemma3_complexWishart_trace_inv_eq hKN]

/-- Real central Wishart complement to Lemma 3: for a $K \times K$ real central Wishart matrix
with $N = K + p$ degrees of freedom ($p \ge 2$) and covariance $\mathbf{I}_K$,
$\mathbb{E}[\mathrm{tr}(\mathbf{W}^{-1})] = \frac{K}{p - 1} = \frac{K}{N - K - 1}$ (contrasting
with $\frac{K}{N - K}$ in the complex Wishart case of Equation 10). -/
theorem lemma3_realWishart_trace_inv_eq (K : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin K) (Fin K) ℝ),
        (W : Matrix (Fin K) (Fin K) ℝ)⁻¹.trace
        ∂nonsingularWishartMeasure ((K : ℝ) + p) 1 =
      (K : ℝ) / ((p : ℝ) - 1) :=
  TauCeti.Probability.integral_trace_inv_nonsingularWishartMeasure_one K hp

/-- Non-vacuity witness for Lemma 3 at $N = 3, K = 2$:
$\mathrm{stdComplexWishartMeasure}\; 3\; 2$ is a probability measure with
$\mathbb{E}[\mathrm{tr}(\mathbf{X}^{-1})] = 2$. -/
theorem lemma3_complexWishart_witness :
    IsProbabilityMeasure (stdComplexWishartMeasure 3 2) ∧
      ∫ X : Matrix (Fin 2) (Fin 2) ℂ, X⁻¹.trace ∂stdComplexWishartMeasure 3 2 = (2 : ℂ) := by
  refine ⟨inferInstance, ?_⟩
  rw [lemma3_complexWishart_trace_inv_eq (N := 3) (K := 2) (by decide)]
  norm_num

/-! ### Lemma 6: Orthogonal Complement Projection Expectation (Equation 13) -/

/-- Orthogonal complement projection matrix
$\mathbf{B} = \mathbf{I}_M - \mathbf{R}^H (\mathbf{R}\mathbf{R}^H)^{-1}\mathbf{R}$
for $\mathbf{R} \in \mathbb{C}^{N \times M}$ (Lemma 6, Equation 13). -/
abbrev orthogonalComplementProj {N M : ℕ} (R : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.orthogonalComplementProj R

/-- The orthogonal complement projection $\mathbf{B}$ is Hermitian. -/
theorem lemma6_orthogonalComplementProj_isHermitian {N M : ℕ} (R : Matrix (Fin N) (Fin M) ℂ) :
    (orthogonalComplementProj R).IsHermitian :=
  Matrix.orthogonalComplementProj_isHermitian R

/-- When $\mathbf{R}\mathbf{R}^H$ is nonsingular, $\mathbf{B}$ is idempotent:
$\mathbf{B}^2 = \mathbf{B}$. -/
theorem lemma6_orthogonalComplementProj_mul_self {N M : ℕ} {R : Matrix (Fin N) (Fin M) ℂ}
    (hdet : IsUnit (R * Rᴴ).det) :
    orthogonalComplementProj R * orthogonalComplementProj R = orthogonalComplementProj R :=
  Matrix.orthogonalComplementProj_mul_self hdet

/-- When $\mathbf{R}\mathbf{R}^H$ is nonsingular, $\mathbf{B}$ is positive semidefinite. -/
theorem lemma6_posSemidef_orthogonalComplementProj {N M : ℕ} {R : Matrix (Fin N) (Fin M) ℂ}
    (hdet : IsUnit (R * Rᴴ).det) :
    (orthogonalComplementProj R).PosSemidef :=
  Matrix.posSemidef_orthogonalComplementProj hdet

/-- When $\mathbf{R}\mathbf{R}^H$ is nonsingular, $\mathbf{B}$ annihilates $\mathbf{R}$:
$\mathbf{R}\mathbf{B} = \mathbf{0}$. -/
theorem lemma6_mul_orthogonalComplementProj_eq_zero {N M : ℕ} {R : Matrix (Fin N) (Fin M) ℂ}
    (hdet : IsUnit (R * Rᴴ).det) :
    R * orthogonalComplementProj R = 0 :=
  Matrix.mul_orthogonalComplementProj_eq_zero hdet

/-- When $\mathbf{R}\mathbf{R}^H$ is nonsingular, $\mathrm{tr}(\mathbf{B}) = M - N$. -/
theorem lemma6_trace_orthogonalComplementProj_eq {N M : ℕ} {R : Matrix (Fin N) (Fin M) ℂ}
    (hdet : IsUnit (R * Rᴴ).det) :
    (orthogonalComplementProj R).trace = (M : ℂ) - (N : ℂ) :=
  Matrix.trace_orthogonalComplementProj_eq hdet

/-- **Lemma 6, Equation (13)** (right-unitary-invariant law): for any right-unitary-invariant
random matrix $\mathbf{R} \in \mathbb{C}^{N \times M}$ on a probability space with $M > N$ and
$\mathbf{R}\mathbf{R}^H$ almost surely nonsingular,
$\mathbb{E}[\mathbf{I}_M - \mathbf{R}^H(\mathbf{R}\mathbf{R}^H)^{-1}\mathbf{R}] =
\frac{M - N}{M}\mathbf{I}_M$. -/
theorem lemma6_integral_orthogonalComplementProj_of_rightUnitaryInvariant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N M : ℕ} (hNM : N < M) {R : Ω → Matrix (Fin N) (Fin M) ℂ}
    (hR : AEMeasurable R P)
    (hdet : ∀ᵐ ω ∂P, IsUnit (R ω * (R ω)ᴴ).det)
    (hinv : ∀ U : Matrix (Fin M) (Fin M) ℂ, Uᴴ * U = 1 →
      P.map (fun ω ↦ R ω * U) = P.map R) :
    ∫ ω, orthogonalComplementProj (R ω) ∂P =
      (((M : ℂ) - (N : ℂ)) / (M : ℂ)) • (1 : Matrix (Fin M) (Fin M) ℂ) :=
  ProbabilityTheory.integral_orthogonalComplementProj_of_rightUnitaryInvariant hR
    (lt_of_le_of_lt (Nat.zero_le N) hNM) hdet hinv

/-- **Lemma 6, Equation (13)** (standard complex Gaussian matrix): for an $N \times M$ standard
proper complex Gaussian matrix $\mathbf{R}$ with $M > N$,
$\mathbb{E}[\mathbf{I}_M - \mathbf{R}^H(\mathbf{R}\mathbf{R}^H)^{-1}\mathbf{R}] =
\frac{M - N}{M}\mathbf{I}_M$. -/
theorem lemma6_integral_orthogonalComplementProj_stdComplexGaussian {N M : ℕ} (hNM : N < M) :
    ∫ R : Matrix (Fin N) (Fin M) ℂ, orthogonalComplementProj R ∂stdComplexGaussianMatrix N M =
      (((M : ℂ) - (N : ℂ)) / (M : ℂ)) • (1 : Matrix (Fin M) (Fin M) ℂ) :=
  ProbabilityTheory.integral_orthogonalComplementProj_stdComplexGaussianMatrix (le_of_lt hNM)
    (lt_of_le_of_lt (Nat.zero_le N) hNM)

/-- `HasLaw` formulation of **Lemma 6, Equation (13)** for any random matrix $\mathbf{R}$ with
standard proper complex Gaussian law `stdComplexGaussianMatrix N M` ($M > N$). -/
theorem lemma6_integral_orthogonalComplementProj_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N M : ℕ} (hNM : N < M) {R : Ω → Matrix (Fin N) (Fin M) ℂ}
    (hR : HasLaw R (stdComplexGaussianMatrix N M) P) :
    ∫ ω, orthogonalComplementProj (R ω) ∂P =
      (((M : ℂ) - (N : ℂ)) / (M : ℂ)) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  rw [← integral_map hR.aemeasurable
      Matrix.measurable_orthogonalComplementProj.aestronglyMeasurable,
    hR.map_eq, lemma6_integral_orthogonalComplementProj_stdComplexGaussian hNM]

/-- Non-vacuity witness for Lemma 6 at $N = 1, M = 3$: `stdComplexGaussianMatrix 1 3` is a
probability measure with a.s. nonsingular $\mathbf{R}\mathbf{R}^H$ and
$\mathbb{E}[\mathbf{B}] = \frac{2}{3}\mathbf{I}_3$. -/
theorem lemma6_orthogonalComplementProj_witness :
    IsProbabilityMeasure (stdComplexGaussianMatrix 1 3) ∧
    (∀ᵐ R ∂stdComplexGaussianMatrix 1 3, IsUnit (R * Rᴴ).det) ∧
    (∫ R : Matrix (Fin 1) (Fin 3) ℂ, orthogonalComplementProj R ∂stdComplexGaussianMatrix 1 3 =
      ((2 : ℂ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) :=
  ProbabilityTheory.exists_orthogonalComplementProj_mean_witness

end Papers.arxiv_2408_14598

end
end
