module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikrant Malik, Taylan Kargin, Victoria
   Kostina, Babak Hassibi, "A Distributionally Robust Approach to Shannon Limits using the
   Wasserstein Distance", arXiv:2405.06528 (v2), https://arxiv.org/abs/2405.06528. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Papers.arxiv_2405_06528.BuresGelbrich

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Bures–Wasserstein Metric, Gelbrich Bound, and Gaussian Vector Channel Saddle-Point Theory

This module formalizes the Bures–Wasserstein distance and Gelbrich lower bound from Section II and
Section III of `arXiv:2405.06528v2` (compiled IEEEtran equation numbers `(1)–(54)`), together
with the multivariate Gaussian mutual information extremality and saddle-point lemmas from
Appendix A (`\label{lem:gwc}`, Eqs. `(32)–(44)`) and Appendix B (Lemma B.2, `\label{lem:B1}`,
Eqs. `(49)–(50)`):

1. **Bures–Wasserstein distance and Gelbrich bound** (`\eqref{eq:bw_dist}` Eq. `(5)`,
   `\eqref{eq:bwsca}` Eq. `(10)`, `\eqref{eq:gelbrich}` Eq. `(28)`,
   `\eqref{eq:w2bwineq}` Eq. `(29)`):
   - `buresWasserstein`, `buresWasserstein_def`, `buresWasserstein_sq`,
     `buresWasserstein_nonneg`, `buresWasserstein_self`, `buresWasserstein_comm`,
     `buresWasserstein_eq_toReal_wassersteinEDist`.
   - `buresWasserstein_sq_add_norm_sub_sq_le_wassersteinEDist_sq` (`\eqref{eq:gelbrich}`,
     Eq. `(28)`) and `buresWasserstein_covMatrix_le_wassersteinEDist`
     (`\eqref{eq:w2bwineq}`, Eq. `(29)`).
   - `buresWasserstein_fin_one` (`\eqref{eq:bwsca}`, Eq. `(10)`) and compiled-typo
     counterexample `buresWasserstein_literal_typo_counterexample` for `\eqref{eq:bw_dist}`
     (Eq. `(5)`).
2. **Additive linear vector channel and Lemma A.1** (`\label{lem:gwc}`,
   `\eqref{eq:app_A_gaussian}` Eq. `(32)`, `\eqref{eq:gaussian_mutual}` Eq. `(40)`):
   - `additiveChannelJoint`, `additiveChannelMutualInfo`,
     `additiveChannelMutualInfo_add_klDiv_output`,
     `additiveChannelMutualInfo_multivariateGaussian`
     (`\eqref{eq:gaussian_mutual}`, Eq. `(40)`).
   - `additiveChannelMutualInfo_le_multivariateGaussian` and
     `additiveChannelMutualInfo_eq_multivariateGaussian_iff` (`\label{lem:gwc}`, Eq. `(32)`).
3. **Linear-residual Gaussian mutual information lower bound and Diggavi–Cover inequality**
   (`\eqref{eq:gworst_0}`–`\eqref{eq:gworst_1}` Eqs. `(43)–(44)`,
   `\eqref{eq:ineqsss0}`–`\eqref{eq:ineqsss}` Eqs. `(49)–(50)`):
   - `ofReal_half_log_det_div_le_mutualInfo_of_residual` (general linear residual
     $E = X_g - B Y$), `ofReal_half_log_det_div_cov_sub_le_mutualInfo`
     (`\eqref{eq:gworst_1}`, Eq. `(44)`, $B = I$).
   - `multivariateGaussian_le_additiveChannelMutualInfo` (Diggavi–Cover worst-case additive
     noise inequality `\eqref{eq:ineqsss}`, Eq. `(50)`) and
     `additiveChannelMutualInfo_saddle_point`
     (`\eqref{eq:ineqsss0}`–`\eqref{eq:ineqsss}`, Eqs. `(49)–(50)`).
4. **Second-moment trace identity and linear-Gaussian test-channel distortion**:
   - `integral_norm_sq_eq_trace_covMatrix_add_norm_integral_sq`,
     `trace_covMatrix_le_integral_norm_sq`,
     `additiveChannelKernel_shifted_distortion_and_info`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set InformationTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2405_06528

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### 1. Bures–Wasserstein metric and Gelbrich lower bound -/

/-- The **Bures–Wasserstein distance** $\mathrm{BW}(S_1, S_2)$ on covariance matrices
(`\eqref{eq:bw_dist}`, Eq. `(5)`, with the inner matrix square root
$(S_1^{1/2} S_2 S_1^{1/2})^{1/2}$ restored):
$\mathrm{BW}(S_1, S_2) = \sqrt{\mathrm{tr}(S_1) + \mathrm{tr}(S_2) -
  2\,\mathrm{tr}((S_1^{1/2} S_2 S_1^{1/2})^{1/2})}$. -/
def buresWasserstein (S₁ S₂ : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt (TauCeti.gaussianWassersteinSq 0 0 S₁ S₂)

/-- Definitional unfolding of `buresWasserstein`. -/
theorem buresWasserstein_def (S₁ S₂ : Matrix ι ι ℝ) :
    buresWasserstein S₁ S₂ = Real.sqrt (TauCeti.gaussianWassersteinSq 0 0 S₁ S₂) := rfl

/-- Explicit trace formula for `buresWasserstein` matching `\eqref{eq:bw_dist}` (Eq. `(5)`). -/
theorem buresWasserstein_eq_sqrt_trace (S₁ S₂ : Matrix ι ι ℝ) :
    buresWasserstein S₁ S₂ =
      Real.sqrt (S₁.trace + S₂.trace -
        2 * (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)).trace) := by
  rw [buresWasserstein_def, TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero,
    zero_pow two_ne_zero, zero_add]

/-- The Bures–Wasserstein distance is always nonnegative. -/
theorem buresWasserstein_nonneg (S₁ S₂ : Matrix ι ι ℝ) :
    0 ≤ buresWasserstein S₁ S₂ :=
  Real.sqrt_nonneg _

/-- For positive-semidefinite covariance matrices $S_1, S_2 \succeq 0$,
$\mathrm{BW}(S_1, S_2)^2 = \mathrm{tr}(S_1) + \mathrm{tr}(S_2) -
2\,\mathrm{tr}((S_1^{1/2} S_2 S_1^{1/2})^{1/2})$. -/
theorem buresWasserstein_sq {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    buresWasserstein S₁ S₂ ^ 2 = TauCeti.gaussianWassersteinSq 0 0 S₁ S₂ :=
  Real.sq_sqrt (gaussianWassersteinSq_nonneg_of_posSemidef hS₁ hS₂ 0 0)

/-- Symmetry of the Bures–Wasserstein distance on positive-semidefinite matrices. -/
theorem buresWasserstein_comm {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    buresWasserstein S₁ S₂ = buresWasserstein S₂ S₁ := by
  rw [buresWasserstein_def, buresWasserstein_def,
    gaussianWassersteinSq_comm hS₁ hS₂ 0 0]

/-- The Bures–Wasserstein distance from any positive-semidefinite matrix to itself vanishes. -/
@[simp]
theorem buresWasserstein_self {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    buresWasserstein S S = 0 := by
  rw [buresWasserstein_def, gaussianWassersteinSq_self hS 0, Real.sqrt_zero]

/-- For arbitrary positive-semidefinite covariance matrices $S_1, S_2 \succeq 0$, the
quadratic Wasserstein distance $\mathrm{W}_2(\mathcal{N}(0, S_1), \mathcal{N}(0, S_2))$
equals $\mathrm{ENNReal.ofReal}(\mathrm{BW}(S_1, S_2))$. -/
theorem wassersteinEDist_multivariateGaussian_zero_eq_buresWasserstein
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    TauCeti.wassersteinEDist 2 (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) =
      ENNReal.ofReal (buresWasserstein S₁ S₂) :=
  wassersteinEDist_two_multivariateGaussian_of_posSemidef hS₁ hS₂ 0 0

/-- Real-valued equality $\mathrm{W}_2(\mathcal{N}(0, S_1), \mathcal{N}(0, S_2)) =
\mathrm{BW}(S_1, S_2)$ for centered multivariate Gaussians. -/
theorem buresWasserstein_eq_toReal_wassersteinEDist
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (TauCeti.wassersteinEDist 2 (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂)).toReal =
      buresWasserstein S₁ S₂ := by
  rw [wassersteinEDist_multivariateGaussian_zero_eq_buresWasserstein hS₁ hS₂,
    ENNReal.toReal_ofReal (buresWasserstein_nonneg S₁ S₂)]

/-- Decomposition of `TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂` into `‖m₁ - m₂‖ ^ 2` plus
`TauCeti.gaussianWassersteinSq 0 0 S₁ S₂`. -/
theorem gaussianWassersteinSq_eq_norm_sub_sq_add_zero
    (m₁ m₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ =
      ‖m₁ - m₂‖ ^ 2 + TauCeti.gaussianWassersteinSq 0 0 S₁ S₂ := by
  simp only [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero]
  ring

/-- **Gelbrich lower bound (`\eqref{eq:gelbrich}`, Eq. `(28)`)**: for any square-integrable
probability measures $P, P_\circ$ on $\mathbb{R}^d$ with means $\mu, \mu_\circ$ and
covariances $S, S_\circ$,
$\mathrm{BW}(S, S_\circ)^2 + \|\mu_\circ - \mu\|^2 \le \mathrm{W}_2(P, P_\circ)^2$. -/
theorem buresWasserstein_sq_add_norm_sub_sq_le_wassersteinEDist_sq
    {P P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    (hP : MemLp id 2 P) (hP₀ : MemLp id 2 P₀) :
    buresWasserstein (TauCeti.covMatrix P) (TauCeti.covMatrix P₀) ^ 2 +
        ‖(∫ x, x ∂P₀) - (∫ x, x ∂P)‖ ^ 2 ≤
      (TauCeti.wassersteinEDist 2 P P₀).toReal ^ 2 := by
  have hpsd := TauCeti.posSemidef_covMatrix P hP
  have hpsd₀ := TauCeti.posSemidef_covMatrix P₀ hP₀
  have hgel := gelbrich_le_wassersteinEDist_toReal_sq hP hP₀
  rw [gaussianWassersteinSq_eq_norm_sub_sq_add_zero, ← buresWasserstein_sq hpsd hpsd₀,
    norm_sub_rev (∫ x, x ∂P) (∫ x, x ∂P₀), add_comm] at hgel
  exact hgel

/-- **Covariance Bures–Wasserstein lower bound (`\eqref{eq:w2bwineq}`, Eq. `(29)`)**: for any
square-integrable probability measures $P, P_\circ$ on $\mathbb{R}^d$,
$\mathrm{BW}(\mathrm{Cov}(P), \mathrm{Cov}(P_\circ)) \le \mathrm{W}_2(P, P_\circ)$. -/
theorem buresWasserstein_covMatrix_le_wassersteinEDist
    {P P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    (hP : MemLp id 2 P) (hP₀ : MemLp id 2 P₀) :
    ENNReal.ofReal (buresWasserstein (TauCeti.covMatrix P) (TauCeti.covMatrix P₀)) ≤
      TauCeti.wassersteinEDist 2 P P₀ := by
  have hle : TauCeti.gaussianWassersteinSq 0 0 (TauCeti.covMatrix P) (TauCeti.covMatrix P₀) ≤
      TauCeti.gaussianWassersteinSq (∫ x, x ∂P) (∫ x, x ∂P₀)
        (TauCeti.covMatrix P) (TauCeti.covMatrix P₀) := by
    conv_rhs => rw [gaussianWassersteinSq_eq_norm_sub_sq_add_zero]
    linarith [sq_nonneg ‖(∫ x, x ∂P) - (∫ x, x ∂P₀)‖]
  calc ENNReal.ofReal (buresWasserstein (TauCeti.covMatrix P) (TauCeti.covMatrix P₀))
      ≤ ENNReal.ofReal (Real.sqrt (TauCeti.gaussianWassersteinSq (∫ x, x ∂P) (∫ x, x ∂P₀)
          (TauCeti.covMatrix P) (TauCeti.covMatrix P₀))) :=
        ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hle)
    _ ≤ TauCeti.wassersteinEDist 2 P P₀ :=
        gelbrich_sqrt_le_wassersteinEDist hP hP₀

/-- Real-valued form of `\eqref{eq:w2bwineq}` (Eq. `(29)`):
$\mathrm{BW}(\mathrm{Cov}(P), \mathrm{Cov}(P_\circ)) \le
\mathrm{W}_2(P, P_\circ).\mathrm{toReal}$. -/
theorem buresWasserstein_covMatrix_le_toReal_wassersteinEDist
    {P P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    (hP : MemLp id 2 P) (hP₀ : MemLp id 2 P₀) :
    buresWasserstein (TauCeti.covMatrix P) (TauCeti.covMatrix P₀) ≤
      (TauCeti.wassersteinEDist 2 P P₀).toReal := by
  have hsq := buresWasserstein_sq_add_norm_sub_sq_le_wassersteinEDist_sq hP hP₀
  have hle : buresWasserstein (TauCeti.covMatrix P) (TauCeti.covMatrix P₀) ^ 2 ≤
      (TauCeti.wassersteinEDist 2 P P₀).toReal ^ 2 := by
    linarith [sq_nonneg ‖(∫ x, x ∂P₀) - (∫ x, x ∂P)‖]
  nlinarith [buresWasserstein_nonneg (TauCeti.covMatrix P) (TauCeti.covMatrix P₀),
    ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 2 P P₀)]

private lemma sqrt_sq_smul_one {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt ((c ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = c • 1 := by
  have h_eq : (c ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = (c • 1) * (c • 1) := by
    simp [sq, smul_smul]
  rw [h_eq, CFC.sqrt_mul_self (c • 1) (Matrix.PosSemidef.one.smul hc).nonneg]

/-- **Scalar Bures–Wasserstein formula (`\eqref{eq:bwsca}`, Eq. `(10)`)**: in dimension $d = 1$
(`Fin 1`), for standard deviations $\sigma, \sigma_\circ \ge 0$,
$\mathrm{BW}(\sigma^2 I_1, \sigma_\circ^2 I_1) = |\sigma - \sigma_\circ|$. -/
theorem buresWasserstein_fin_one {σ σ₀ : ℝ} (hσ : 0 ≤ σ) (hσ₀ : 0 ≤ σ₀) :
    buresWasserstein ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      |σ - σ₀| := by
  have hsqrt_σ : CFC.sqrt ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = σ • 1 :=
    sqrt_sq_smul_one hσ
  have hprod : CFC.sqrt ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
      ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
      CFC.sqrt ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      ((σ * σ₀) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hsqrt_σ]
    ext i j
    simp [mul_pow]
    ring
  have hsqrt_prod :
      CFC.sqrt (CFC.sqrt ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
        ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
        CFC.sqrt ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
      (σ * σ₀) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hprod, sqrt_sq_smul_one (mul_nonneg hσ hσ₀)]
  rw [buresWasserstein_eq_sqrt_trace, hsqrt_prod]
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul,
    mul_one]
  rw [show σ ^ 2 + σ₀ ^ 2 - 2 * (σ * σ₀) = (σ - σ₀) ^ 2 by ring, Real.sqrt_sq_eq_abs]

/-- **Counterexample to the literal compiled formula in `\eqref{eq:bw_dist}` (Eq. `(5)`, missing
outer $^{1/2}$ inside the trace)**: for $d = 1$ and $S_0 = 4 I_1$ ($\sigma = \sigma_\circ = 2$),
the literal expression $\mathrm{tr}(S_0) + \mathrm{tr}(S_0) -
2\,\mathrm{tr}(S_0^{1/2} S_0 S_0^{1/2})$ evaluates to $-24 < 0$, whereas
$\mathrm{BW}(S_0, S_0) = 0$. -/
theorem buresWasserstein_literal_typo_counterexample :
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := ((2 : ℝ) ^ 2) • 1
    S₀.trace + S₀.trace - 2 * (CFC.sqrt S₀ * S₀ * CFC.sqrt S₀).trace = -24 ∧
      buresWasserstein S₀ S₀ = 0 := by
  dsimp only
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hsqrt : CFC.sqrt (((2 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = (2 : ℝ) • 1 :=
    sqrt_sq_smul_one (by positivity)
  refine ⟨?_, buresWasserstein_self (h1.smul (by positivity))⟩
  rw [hsqrt]
  simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul]
  norm_num

/-! ### 2. Additive linear vector channel and Lemma A.1 (`\label{lem:gwc}`, Eq. `(32)`) -/

private lemma dirac_prod_eq_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (x : α) (ν : Measure β) [IsFiniteMeasure ν] :
    (Measure.dirac x).prod ν = ν.map (Prod.mk x) := by
  classical
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply (by fun_prop) (hs.prod ht),
    show Prod.mk x ⁻¹' (s ×ˢ t) = if x ∈ s then t else ∅ by
      ext z; by_cases hx : x ∈ s <;> simp [hx],
    Measure.dirac_apply' x hs]
  by_cases hx : x ∈ s <;> simp [hx]

/-- The Markov transition kernel $x \mapsto (P_Z).\mathrm{map}(z \mapsto A x + z)$ of the additive
vector channel $Y = A X + Z$ with channel matrix $A$ and noise distribution $P_Z$. -/
def additiveChannelKernel (A : Matrix ι ι ℝ)
    (P_Z : Measure (EuclideanSpace ℝ ι)) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ ι) P_Z).map
    (fun p ↦ A.toEuclideanLin p.1 + p.2)

/-- Definitional unfolding of `additiveChannelKernel`. -/
theorem additiveChannelKernel_def (A : Matrix ι ι ℝ)
    (P_Z : Measure (EuclideanSpace ℝ ι)) :
    additiveChannelKernel A P_Z =
      (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ ι) P_Z).map
        (fun p ↦ A.toEuclideanLin p.1 + p.2) := rfl

instance instIsMarkovKernelAdditiveChannelKernel (A : Matrix ι ι ℝ)
    (P_Z : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P_Z] :
    IsMarkovKernel (additiveChannelKernel A P_Z) := by
  rw [additiveChannelKernel_def]
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Pointwise evaluation of `additiveChannelKernel A P_Z` at an input vector $x \in \mathbb{R}^d$:
$\kappa(x) = (P_Z).\mathrm{map}(z \mapsto A x + z)$. -/
theorem additiveChannelKernel_apply (A : Matrix ι ι ℝ)
    (P_Z : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P_Z]
    (x : EuclideanSpace ℝ ι) :
    additiveChannelKernel A P_Z x = P_Z.map (fun z ↦ A.toEuclideanLin x + z) := by
  rw [additiveChannelKernel_def, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, dirac_prod_eq_map,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- For Gaussian additive noise $P_Z = \mathcal{N}(0, S_Z)$ ($S_Z \succeq 0$),
`additiveChannelKernel A (multivariateGaussian 0 SZ) x =
multivariateGaussian (A.toEuclideanLin x) SZ`. -/
theorem additiveChannelKernel_multivariateGaussian_apply (A : Matrix ι ι ℝ)
    {SZ : Matrix ι ι ℝ} (hSZ : SZ.PosSemidef) (x : EuclideanSpace ℝ ι) :
    additiveChannelKernel A (multivariateGaussian 0 SZ) x =
      multivariateGaussian (A.toEuclideanLin x) SZ := by
  rw [additiveChannelKernel_apply]
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) hSZ (1 : Matrix ι ι ℝ) (A.toEuclideanLin x)
  simp only [Matrix.toLpLin_one, LinearMap.id_coe, id_eq, zero_add, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one] at h
  simpa only [add_comm (A.toEuclideanLin x)] using h

/-- The joint distribution of $(X, A X + Z)$ for independent $X \sim P_X$ and $Z \sim P_Z$. -/
def additiveChannelJoint (A : Matrix ι ι ℝ)
    (P_X P_Z : Measure (EuclideanSpace ℝ ι)) :
    Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (P_X.prod P_Z).map (fun p ↦ (p.1, A.toEuclideanLin p.1 + p.2))

/-- Definitional unfolding of `additiveChannelJoint`. -/
theorem additiveChannelJoint_def (A : Matrix ι ι ℝ)
    (P_X P_Z : Measure (EuclideanSpace ℝ ι)) :
    additiveChannelJoint A P_X P_Z =
      (P_X.prod P_Z).map (fun p ↦ (p.1, A.toEuclideanLin p.1 + p.2)) := rfl

instance instIsProbabilityMeasureAdditiveChannelJoint (A : Matrix ι ι ℝ)
    (P_X P_Z : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Z] :
    IsProbabilityMeasure (additiveChannelJoint A P_X P_Z) := by
  rw [additiveChannelJoint_def]
  infer_instance

/-- The semi-direct product $P_X \otimes_m \mathrm{additiveChannelKernel}\ A\ P_Z$ agrees with
`additiveChannelJoint A P_X P_Z`. -/
theorem compProd_additiveChannelKernel_eq_additiveChannelJoint (A : Matrix ι ι ℝ)
    (P_X P_Z : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Z] :
    P_X ⊗ₘ additiveChannelKernel A P_Z = additiveChannelJoint A P_X P_Z := by
  ext s hs
  rw [Measure.compProd_apply hs, additiveChannelJoint_def, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply (hs.preimage (by fun_prop))]
  refine lintegral_congr fun x ↦ ?_
  rw [additiveChannelKernel_apply, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

/-- The first marginal of `additiveChannelJoint A P_X P_Z` is $P_X$. -/
@[simp]
theorem fst_additiveChannelJoint (A : Matrix ι ι ℝ)
    (P_X P_Z : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Z] :
    (additiveChannelJoint A P_X P_Z).fst = P_X := by
  rw [← compProd_additiveChannelKernel_eq_additiveChannelJoint, Measure.fst_compProd]

/-- The output marginal $(A X + Z)_\# (P_X \otimes P_Z)$ of the additive channel $Y = A X + Z$. -/
def additiveChannelOutput (A : Matrix ι ι ℝ)
    (P_X P_Z : Measure (EuclideanSpace ℝ ι)) :
    Measure (EuclideanSpace ℝ ι) :=
  (P_X.prod P_Z).map (fun p ↦ A.toEuclideanLin p.1 + p.2)

/-- Definitional unfolding of `additiveChannelOutput`. -/
theorem additiveChannelOutput_def (A : Matrix ι ι ℝ)
    (P_X P_Z : Measure (EuclideanSpace ℝ ι)) :
    additiveChannelOutput A P_X P_Z =
      (P_X.prod P_Z).map (fun p ↦ A.toEuclideanLin p.1 + p.2) := rfl

instance instIsProbabilityMeasureAdditiveChannelOutput (A : Matrix ι ι ℝ)
    (P_X P_Z : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Z] :
    IsProbabilityMeasure (additiveChannelOutput A P_X P_Z) := by
  rw [additiveChannelOutput_def]
  infer_instance

/-- The second marginal of `additiveChannelJoint A P_X P_Z` equals
`additiveChannelOutput A P_X P_Z`. -/
@[simp]
theorem snd_additiveChannelJoint (A : Matrix ι ι ℝ)
    (P_X P_Z : Measure (EuclideanSpace ℝ ι)) :
    (additiveChannelJoint A P_X P_Z).snd = additiveChannelOutput A P_X P_Z := by
  rw [Measure.snd, additiveChannelJoint_def, Measure.map_map measurable_snd (by fun_prop),
    additiveChannelOutput_def]
  rfl

/-- Composition of `additiveChannelKernel A P_Z` with $P_X$ equals
`additiveChannelOutput A P_X P_Z`. -/
@[simp]
theorem comp_additiveChannelKernel (A : Matrix ι ι ℝ)
    (P_X P_Z : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Z] :
    additiveChannelKernel A P_Z ∘ₘ P_X = additiveChannelOutput A P_X P_Z := by
  rw [← Measure.snd_compProd, compProd_additiveChannelKernel_eq_additiveChannelJoint,
    snd_additiveChannelJoint]

/-- The **mutual information** $I(X; A X + Z)$ of an input distribution $P_X$ and independent
additive noise distribution $P_Z$ across $Y = A X + Z$. -/
def additiveChannelMutualInfo (A : Matrix ι ι ℝ)
    (P_X P_Z : Measure (EuclideanSpace ℝ ι)) : ℝ≥0∞ :=
  channelMutualInfo P_X (additiveChannelKernel A P_Z)

/-- Definitional unfolding of `additiveChannelMutualInfo`. -/
theorem additiveChannelMutualInfo_def (A : Matrix ι ι ℝ)
    (P_X P_Z : Measure (EuclideanSpace ℝ ι)) :
    additiveChannelMutualInfo A P_X P_Z =
      channelMutualInfo P_X (additiveChannelKernel A P_Z) := rfl

/-- `additiveChannelMutualInfo A P_X P_Z` equals `mutualInfo (additiveChannelJoint A P_X P_Z)`. -/
theorem additiveChannelMutualInfo_eq_mutualInfo (A : Matrix ι ι ℝ)
    (P_X P_Z : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Z] :
    additiveChannelMutualInfo A P_X P_Z =
      mutualInfo (additiveChannelJoint A P_X P_Z) := by
  rw [additiveChannelMutualInfo_def, channelMutualInfo_def,
    compProd_additiveChannelKernel_eq_additiveChannelJoint]

/-- When $X_g \sim \mathcal{N}(m_X, S)$ and $Z_g \sim \mathcal{N}(m_Z, S_Z)$ are
independent multivariate Gaussians ($S, S_Z \succeq 0$), the output distribution of
$Y = A X_g + Z_g$ is $\mathcal{N}(A m_X + m_Z, A S A^T + S_Z)$. -/
theorem additiveChannelOutput_multivariateGaussian (A : Matrix ι ι ℝ)
    (m_X m_Z : EuclideanSpace ℝ ι) {S SZ : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hSZ : SZ.PosSemidef) :
    additiveChannelOutput A (multivariateGaussian m_X S) (multivariateGaussian m_Z SZ) =
      multivariateGaussian (A.toEuclideanLin m_X + m_Z) (A * S * Aᵀ + SZ) := by
  have hblk : (Matrix.fromBlocks S (0 : Matrix ι ι ℝ) 0 SZ).PosSemidef := by
    let P₁ : Matrix ι (ι ⊕ ι) ℝ := Matrix.fromCols 1 0
    let P₂ : Matrix ι (ι ⊕ ι) ℝ := Matrix.fromCols 0 1
    have hdecomp : Matrix.fromBlocks S (0 : Matrix ι ι ℝ) 0 SZ =
        P₁ᴴ * S * P₁ + P₂ᴴ * SZ * P₂ := by
      ext (i | i) (j | j) <;>
        simp [P₁, P₂, Matrix.mul_apply, Matrix.one_apply]
    rw [hdecomp]
    exact (hS.conjTranspose_mul_mul_same P₁).add (hSZ.conjTranspose_mul_mul_same P₂)
  have hprod : (multivariateGaussian m_X S).prod (multivariateGaussian m_Z SZ) =
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (m_X, m_Z))
        (Matrix.fromBlocks S 0 0 SZ)).map EuclideanSpace.sumEquivProd := by
    have hind : IndepFun (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ (EuclideanSpace.sumEquivProd x).1)
        (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ (EuclideanSpace.sumEquivProd x).2)
        (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (m_X, m_Z))
          (Matrix.fromBlocks S 0 0 SZ)) := by
      rw [TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff _ hblk]
      ext i j; rfl
    have hfst : (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (m_X, m_Z))
        (Matrix.fromBlocks S 0 0 SZ)).map
        (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ (EuclideanSpace.sumEquivProd x).1) =
        multivariateGaussian m_X S := by
      change (multivariateGaussian _ _).map (fun x ↦ WithLp.toLp 2 fun i ↦ x (Sum.inl i)) = _
      rw [TauCeti.Probability.map_comp_multivariateGaussian _ hblk Sum.inl]
      rfl
    have hsnd : (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (m_X, m_Z))
        (Matrix.fromBlocks S 0 0 SZ)).map
        (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ (EuclideanSpace.sumEquivProd x).2) =
        multivariateGaussian m_Z SZ := by
      change (multivariateGaussian _ _).map (fun x ↦ WithLp.toLp 2 fun i ↦ x (Sum.inr i)) = _
      rw [TauCeti.Probability.map_comp_multivariateGaussian _ hblk Sum.inr]
      rfl
    have heq := (indepFun_iff_map_prod_eq_prod_map_map
      (by fun_prop) (by fun_prop)).mp hind
    rw [← hfst, ← hsnd, ← heq]
  let L : Matrix ι (ι ⊕ ι) ℝ := Matrix.fromCols A 1
  have hL_mul : ∀ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm p) = A.toEuclideanLin p.1 + p.2 := by
    intro p
    ext i
    have happly : (L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm p)).ofLp =
        L.mulVec (EuclideanSpace.sumEquivProd.symm p).ofLp := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) L (EuclideanSpace.sumEquivProd.symm p)
    have hA : (A.toEuclideanLin p.1).ofLp = A.mulVec p.1.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A p.1
    change (L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm p)).ofLp i =
      (A.toEuclideanLin p.1).ofLp i + p.2.ofLp i
    rw [happly, hA]
    dsimp [L, Matrix.fromCols, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_sum_type]
    simp [Matrix.one_apply]
  have hcov : L * Matrix.fromBlocks S 0 0 SZ * Lᵀ = A * S * Aᵀ + SZ := by
    dsimp [L]
    simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows]
  rw [additiveChannelOutput_def, hprod, Measure.map_map (by fun_prop) (by fun_prop)]
  have hfun : ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ A.toEuclideanLin p.1 + p.2) ∘
      EuclideanSpace.sumEquivProd) =
      fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦ L.toEuclideanLin z + 0 := by
    funext z
    simp only [Function.comp_apply, add_zero]
    have h := (hL_mul (EuclideanSpace.sumEquivProd z)).symm
    have hsymm : EuclideanSpace.sumEquivProd.symm (EuclideanSpace.sumEquivProd z) = z := by
      ext (i | i) <;> rfl
    rwa [hsymm] at h
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian _ hblk L 0,
    hcov, hL_mul (m_X, m_Z), add_zero]

omit [DecidableEq ι] in
/-- For $S \succeq 0$ and $S_Z \succ 0$, the output covariance $A S A^T + S_Z$
is strictly positive definite. -/
theorem posDef_mul_posSemidef_mul_transpose_add {S SZ : Matrix ι ι ℝ} (A : Matrix ι ι ℝ)
    (hS : S.PosSemidef) (hSZ : SZ.PosDef) :
    (A * S * Aᵀ + SZ).PosDef := by
  classical
  have hASA : (A * S * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same A
  have hdet_pos : 0 < (A * S * Aᵀ + SZ).det := by
    rw [add_comm]
    exact hSZ.det_pos.trans_le (hSZ.posSemidef.det_le_det_add hASA)
  exact (hASA.add hSZ.posSemidef).posDef_iff_det_ne_zero.mpr hdet_pos.ne'

/-- **Exact Golden/Pythagorean decomposition for an AWGN vector channel**: for any square-integrable
input distribution $P_X$ on $\mathbb{R}^d$ with mean $m_X = \int x\,dP_X$ and covariance
$S = \mathrm{Cov}(P_X)$, and additive Gaussian noise $Z_g \sim \mathcal{N}(0, S_Z)$ with
$S_Z \succ 0$,
$I(X; A X + Z_g) + D(P_{A X + Z_g} \Vert \mathcal{N}(A m_X, A S A^T + S_Z)) =
\mathrm{ENNReal.ofReal}(\frac{1}{2} \log \frac{\det(A S A^T + S_Z)}{\det S_Z})$. -/
theorem additiveChannelMutualInfo_add_klDiv_output (A : Matrix ι ι ℝ)
    {P_X : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X)
    {SZ : Matrix ι ι ℝ} (hSZ : SZ.PosDef) :
    let m_X := ∫ x, x ∂P_X
    let S := TauCeti.covMatrix P_X
    let SY := A * S * Aᵀ + SZ
    additiveChannelMutualInfo A P_X (multivariateGaussian 0 SZ) +
        klDiv (additiveChannelOutput A P_X (multivariateGaussian 0 SZ))
          (multivariateGaussian (A.toEuclideanLin m_X) SY) =
      ENNReal.ofReal (2⁻¹ * Real.log (SY.det / SZ.det)) := by
  dsimp only
  set m_X := ∫ x, x ∂P_X
  set S := TauCeti.covMatrix P_X
  set SY := A * S * Aᵀ + SZ
  have hS : S.PosSemidef := TauCeti.posSemidef_covMatrix P_X hX
  have hSY : SY.PosDef := posDef_mul_posSemidef_mul_transpose_add A hS hSZ
  have hgolden := channelMutualInfo_add_klDiv_comp P_X
    (additiveChannelKernel A (multivariateGaussian 0 SZ))
    (multivariateGaussian (A.toEuclideanLin m_X) SY)
  rw [← additiveChannelMutualInfo_def, comp_additiveChannelKernel] at hgolden
  rw [hgolden]
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦
    2⁻¹ * (Real.log (SY.det / SZ.det) - (Fintype.card ι : ℝ) + (SY⁻¹ * SZ).trace +
      ⟪A.toEuclideanLin m_X - A.toEuclideanLin x,
        SY⁻¹.toEuclideanLin (A.toEuclideanLin m_X - A.toEuclideanLin x)⟫)
  have hpt : ∀ x : EuclideanSpace ℝ ι,
      klDiv (additiveChannelKernel A (multivariateGaussian 0 SZ) x)
        (multivariateGaussian (A.toEuclideanLin m_X) SY) = ENNReal.ofReal (g x) := fun x ↦ by
    rw [additiveChannelKernel_multivariateGaussian_apply A hSZ.posSemidef x,
      klDiv_multivariateGaussian (A.toEuclideanLin x) (A.toEuclideanLin m_X) hSZ hSY]
  have hg_nonneg : ∀ x : EuclideanSpace ℝ ι, 0 ≤ g x := fun x ↦ by
    have h1 := toReal_klDiv_multivariateGaussian (A.toEuclideanLin x) (A.toEuclideanLin m_X)
      hSZ hSY
    dsimp only [g]
    rw [← h1]
    exact ENNReal.toReal_nonneg
  have hquad_eq : ∀ x : EuclideanSpace ℝ ι,
      ⟪A.toEuclideanLin m_X - A.toEuclideanLin x,
        SY⁻¹.toEuclideanLin (A.toEuclideanLin m_X - A.toEuclideanLin x)⟫ =
        ⟪x - m_X, (Aᵀ * SY⁻¹ * A).toEuclideanLin (x - m_X)⟫ := fun x ↦ by
    have hsub : A.toEuclideanLin m_X - A.toEuclideanLin x = -(A.toEuclideanLin (x - m_X)) := by
      rw [← map_sub, ← map_neg]; congr 1; abel
    rw [hsub, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    have hadj : Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    calc ⟪A.toEuclideanLin (x - m_X), SY⁻¹.toEuclideanLin (A.toEuclideanLin (x - m_X))⟫
        = ⟪x - m_X, LinearMap.adjoint A.toEuclideanLin
            (SY⁻¹.toEuclideanLin (A.toEuclideanLin (x - m_X)))⟫ := by
          rw [LinearMap.adjoint_inner_right]
      _ = ⟪x - m_X, (Aᵀ * SY⁻¹ * A).toEuclideanLin (x - m_X)⟫ := by
          rw [← hadj, Matrix.toLpLin_mul, Matrix.toLpLin_mul]
          rfl
  have hB_herm : (Aᵀ * SY⁻¹ * A).IsHermitian := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact Matrix.isHermitian_conjTranspose_mul_mul A hSY.inv.isHermitian
  have hg_int : Integrable g P_X := by
    have hq := integrable_inner_toEuclideanLin_sub_of_memLp_two hX (Aᵀ * SY⁻¹ * A) m_X
    have hgeq : g = fun x ↦ 2⁻¹ * (Real.log (SY.det / SZ.det) - (Fintype.card ι : ℝ) +
        (SY⁻¹ * SZ).trace + ⟪x - m_X, (Aᵀ * SY⁻¹ * A).toEuclideanLin (x - m_X)⟫) := by
      funext x; dsimp [g]; rw [hquad_eq]
    rw [hgeq]
    exact ((integrable_const _).add hq).const_mul _
  have hint_quad : ∫ x, ⟪x - m_X, (Aᵀ * SY⁻¹ * A).toEuclideanLin (x - m_X)⟫ ∂P_X =
      (SY⁻¹ * (A * S * Aᵀ)).trace := by
    rw [integral_inner_toEuclideanLin_sub_eq_trace_add hX hB_herm m_X]
    change ((Aᵀ * SY⁻¹ * A) * S).trace +
      ⟪m_X - m_X, (Aᵀ * SY⁻¹ * A).toEuclideanLin (m_X - m_X)⟫ = _
    rw [sub_self, map_zero, inner_zero_right, add_zero]
    calc ((Aᵀ * SY⁻¹ * A) * S).trace
        = (Aᵀ * (SY⁻¹ * (A * S))).trace := by simp only [Matrix.mul_assoc]
      _ = ((SY⁻¹ * (A * S)) * Aᵀ).trace := Matrix.trace_mul_comm Aᵀ _
      _ = (SY⁻¹ * (A * S * Aᵀ)).trace := by simp only [Matrix.mul_assoc]
  have htrace_sum : (SY⁻¹ * SZ).trace + (SY⁻¹ * (A * S * Aᵀ)).trace =
      (Fintype.card ι : ℝ) := by
    rw [← Matrix.trace_add, ← Matrix.mul_add, add_comm SZ (A * S * Aᵀ)]
    change (SY⁻¹ * SY).trace = _
    rw [Matrix.nonsing_inv_mul SY (isUnit_iff_ne_zero.mpr hSY.det_pos.ne'), Matrix.trace_one]
  have hint_g : ∫ x, g x ∂P_X = 2⁻¹ * Real.log (SY.det / SZ.det) := by
    have hgeq : g = fun x ↦ 2⁻¹ * (Real.log (SY.det / SZ.det) - (Fintype.card ι : ℝ) +
        (SY⁻¹ * SZ).trace) + 2⁻¹ * ⟪x - m_X, (Aᵀ * SY⁻¹ * A).toEuclideanLin (x - m_X)⟫ := by
      funext x; dsimp [g]; rw [hquad_eq]; ring
    rw [hgeq, integral_add (integrable_const _)
      ((integrable_inner_toEuclideanLin_sub_of_memLp_two hX (Aᵀ * SY⁻¹ * A) m_X).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hint_quad]
    linarith [htrace_sum]
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall hg_nonneg), hint_g]

/-- **Closed-form Gaussian mutual information (`\eqref{eq:gaussian_mutual}`, Eq. `(40)`)**: for
$X_g \sim \mathcal{N}(m_X, S)$ ($S \succeq 0$) and independent additive Gaussian noise
$Z_g \sim \mathcal{N}(0, S_Z)$ ($S_Z \succ 0$),
$I(X_g; A X_g + Z_g) = \frac{1}{2} \log \frac{\det(A S A^T + S_Z)}{\det S_Z}$. -/
theorem additiveChannelMutualInfo_multivariateGaussian (A : Matrix ι ι ℝ)
    (m_X : EuclideanSpace ℝ ι) {S SZ : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hSZ : SZ.PosDef) :
    additiveChannelMutualInfo A (multivariateGaussian m_X S) (multivariateGaussian 0 SZ) =
      ENNReal.ofReal (2⁻¹ * Real.log ((A * S * Aᵀ + SZ).det / SZ.det)) := by
  have hdecomp := additiveChannelMutualInfo_add_klDiv_output A
    (P_X := multivariateGaussian m_X S) IsGaussian.memLp_two_id hSZ
  dsimp only at hdecomp
  rw [integral_id_multivariateGaussian, covMatrix_multivariateGaussian m_X hS,
    additiveChannelOutput_multivariateGaussian A m_X 0 hS hSZ.posSemidef, add_zero,
    klDiv_self, add_zero] at hdecomp
  exact hdecomp

/-- Real-valued form of `\eqref{eq:gaussian_mutual}` (Eq. `(40)`). -/
theorem toReal_additiveChannelMutualInfo_multivariateGaussian (A : Matrix ι ι ℝ)
    (m_X : EuclideanSpace ℝ ι) {S SZ : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hSZ : SZ.PosDef) :
    (additiveChannelMutualInfo A (multivariateGaussian m_X S)
      (multivariateGaussian 0 SZ)).toReal =
      2⁻¹ * Real.log ((A * S * Aᵀ + SZ).det / SZ.det) := by
  have hASA : (A * S * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same A
  have hdet_le : SZ.det ≤ (A * S * Aᵀ + SZ).det := by
    rw [add_comm]
    exact hSZ.posSemidef.det_le_det_add hASA
  have hdiv : 1 ≤ (A * S * Aᵀ + SZ).det / SZ.det :=
    (one_le_div hSZ.det_pos).mpr hdet_le
  have hnonneg : 0 ≤ 2⁻¹ * Real.log ((A * S * Aᵀ + SZ).det / SZ.det) :=
    mul_nonneg (by positivity) (Real.log_nonneg hdiv)
  rw [additiveChannelMutualInfo_multivariateGaussian A m_X hS hSZ,
    ENNReal.toReal_ofReal hnonneg]

/-- **Lemma A.1 (`\label{lem:gwc}`, `\eqref{eq:app_A_gaussian}`, Eq. `(32)`)**: among all
square-integrable channel inputs $X \sim P_X$ with covariance $S = \mathrm{Cov}(P_X)$, a
Gaussian input $X_g \sim \mathcal{N}(0, S)$ maximizes the mutual information
$I(X; A X + Z_g)$ across an AWGN vector channel with noise $Z_g \sim \mathcal{N}(0, S_Z)$
($S_Z \succ 0$). -/
theorem additiveChannelMutualInfo_le_multivariateGaussian (A : Matrix ι ι ℝ)
    {P_X : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X)
    {SZ : Matrix ι ι ℝ} (hSZ : SZ.PosDef) :
    additiveChannelMutualInfo A P_X (multivariateGaussian 0 SZ) ≤
      additiveChannelMutualInfo A (multivariateGaussian 0 (TauCeti.covMatrix P_X))
        (multivariateGaussian 0 SZ) := by
  have hS : (TauCeti.covMatrix P_X).PosSemidef := TauCeti.posSemidef_covMatrix P_X hX
  rw [additiveChannelMutualInfo_multivariateGaussian A 0 hS hSZ,
    ← additiveChannelMutualInfo_add_klDiv_output A hX hSZ]
  exact le_self_add

/-- Equality characterization in Lemma A.1 (`\label{lem:gwc}`, Eq. `(32)`):
$I(X; A X + Z_g) = I(X_g; A X_g + Z_g)$ if and only if the output law $P_{A X + Z_g}$ is
Gaussian $\mathcal{N}(A \mathbb{E}[X], A S A^T + S_Z)$ (in particular, equality holds
whenever $P_X = \mathcal{N}(0, S)$). -/
theorem additiveChannelMutualInfo_eq_multivariateGaussian_iff (A : Matrix ι ι ℝ)
    {P_X : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X)
    {SZ : Matrix ι ι ℝ} (hSZ : SZ.PosDef) :
    additiveChannelMutualInfo A P_X (multivariateGaussian 0 SZ) =
        additiveChannelMutualInfo A (multivariateGaussian 0 (TauCeti.covMatrix P_X))
          (multivariateGaussian 0 SZ) ↔
      additiveChannelOutput A P_X (multivariateGaussian 0 SZ) =
        multivariateGaussian (A.toEuclideanLin (∫ x, x ∂P_X))
          (A * TauCeti.covMatrix P_X * Aᵀ + SZ) := by
  have hS : (TauCeti.covMatrix P_X).PosSemidef := TauCeti.posSemidef_covMatrix P_X hX
  have hdecomp := additiveChannelMutualInfo_add_klDiv_output A hX hSZ
  dsimp only at hdecomp
  rw [additiveChannelMutualInfo_multivariateGaussian A 0 hS hSZ, ← hdecomp]
  have hfin : additiveChannelMutualInfo A P_X (multivariateGaussian 0 SZ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans_eq hdecomp)
  nth_rw 1 [← add_zero (additiveChannelMutualInfo A P_X (multivariateGaussian 0 SZ))]
  rw [ENNReal.add_right_inj hfin, eq_comm, klDiv_eq_zero_iff]

/-! ### 3. Linear-residual Gaussian mutual information lower bound and Diggavi–Cover inequality -/

private lemma exp_llr_gaussian_mul_pdf_eq (m₁ m₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (x : EuclideanSpace ℝ ι) :
    Real.exp (2⁻¹ * (Real.log (S₁.det / S₂.det) -
        ⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ +
        ⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫)) *
      multivariateGaussianPDFReal m₁ S₁ x =
    multivariateGaussianPDFReal m₂ S₂ x := by
  have hdet₁ : 0 < S₁.det := hS₁.det_pos
  have hdet₂ : 0 < S₂.det := hS₂.det_pos
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  dsimp only
  have hsplit :
      2⁻¹ * (Real.log (S₁.det / S₂.det) -
        ⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ +
        ⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫) =
      2⁻¹ * Real.log (S₁.det / S₂.det) +
        ((-⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ / 2) -
          (-⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ / 2)) := by ring
  rw [hsplit, Real.exp_add,
    show 2⁻¹ * Real.log (S₁.det / S₂.det) = Real.log (S₁.det / S₂.det) * (2⁻¹ : ℝ) by ring,
    ← Real.rpow_def_of_pos (div_pos hdet₁ hdet₂),
    Real.div_rpow hdet₁.le hdet₂.le]
  have hdet_cancel : (S₁.det ^ (2⁻¹ : ℝ) / S₂.det ^ (2⁻¹ : ℝ)) * S₁.det ^ (-(1 : ℝ) / 2) =
      S₂.det ^ (-(1 : ℝ) / 2) := by
    rw [div_eq_mul_inv, mul_right_comm, ← Real.rpow_add hdet₁,
      show (2⁻¹ : ℝ) + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul,
      ← Real.rpow_neg hdet₂.le, show -(2⁻¹ : ℝ) = -(1 : ℝ) / 2 by ring]
  have hexp_cancel :
      Real.exp ((-⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ / 2) -
          (-⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ / 2)) *
        Real.exp (-⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ / 2) =
      Real.exp (-⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ / 2) := by
    rw [← Real.exp_add, sub_add_cancel]
  calc (S₁.det ^ (2⁻¹ : ℝ) / S₂.det ^ (2⁻¹ : ℝ)) *
        Real.exp ((-⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ / 2) -
          (-⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ / 2)) *
        ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S₁.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ / 2))
      = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        ((S₁.det ^ (2⁻¹ : ℝ) / S₂.det ^ (2⁻¹ : ℝ)) * S₁.det ^ (-(1 : ℝ) / 2)) *
        (Real.exp ((-⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ / 2) -
          (-⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ / 2)) *
          Real.exp (-⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ / 2)) := by ring
    _ = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S₂.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ / 2) := by
        rw [hdet_cancel, hexp_cancel]

private lemma lintegral_exp_llr_gaussian_eq_one (m₁ m₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (2⁻¹ * (Real.log (S₁.det / S₂.det) -
        ⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ +
        ⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫))) ∂(multivariateGaussian m₁ S₁) = 1 := by
  have hmeas : Measurable fun x : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (Real.exp (2⁻¹ * (Real.log (S₁.det / S₂.det) -
        ⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ +
        ⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫))) := by fun_prop
  rw [multivariateGaussian_eq_withDensity hS₁,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_multivariateGaussianPDF m₁ S₁) hmeas]
  have hpt : (multivariateGaussianPDF m₁ S₁ * fun x : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (Real.exp (2⁻¹ * (Real.log (S₁.det / S₂.det) -
        ⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ +
        ⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫)))) =
      multivariateGaussianPDF m₂ S₂ := by
    funext x
    rw [Pi.mul_apply, multivariateGaussianPDF_def, multivariateGaussianPDF_def]
    dsimp only
    rw [mul_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      exp_llr_gaussian_mul_pdf_eq m₁ m₂ hS₁ hS₂ x]
  have huniv : ∫⁻ a : EuclideanSpace ℝ ι, multivariateGaussianPDF m₂ S₂ a ∂volume =
      (multivariateGaussian m₂ S₂) Set.univ := by
    rw [multivariateGaussian_eq_withDensity hS₂, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  rw [hpt, huniv, measure_univ]

/-- **Linear-residual Gaussian mutual information lower bound**: let $\rho$ be a square-integrable
probability measure on $\mathbb{R}^d \times \mathbb{R}^d$ whose first marginal is Gaussian
$\rho.\mathrm{fst} = \mathcal{N}(m_1, S)$ ($S \succ 0$). For any matrix
$B \in \mathbb{R}^{d \times d}$ such that the linear residual $E = X - B Y$ (pushed forward by
$z \mapsto z.1 - B z.2$) has positive-definite covariance $S_E = \mathrm{Cov}(X - B Y) \succ 0$,
$\mathrm{ENNReal.ofReal}(\frac{1}{2} \log \frac{\det S}{\det S_E}) \le I(\rho)$. -/
theorem ofReal_half_log_det_div_le_mutualInfo_of_residual
    {ρ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} [IsProbabilityMeasure ρ]
    (hρ₁ : MemLp Prod.fst 2 ρ) (hρ₂ : MemLp Prod.snd 2 ρ)
    {m₁ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hfst : ρ.fst = multivariateGaussian m₁ S) (B : Matrix ι ι ℝ)
    (hSE : (TauCeti.covMatrix (ρ.map fun z ↦ z.1 - B.toEuclideanLin z.2)).PosDef) :
    let SE := TauCeti.covMatrix (ρ.map fun z ↦ z.1 - B.toEuclideanLin z.2)
    ENNReal.ofReal (2⁻¹ * Real.log (S.det / SE.det)) ≤ mutualInfo ρ := by
  dsimp only
  set ρ_E := ρ.map fun z ↦ z.1 - B.toEuclideanLin z.2
  have _ : IsProbabilityMeasure ρ_E := by
    dsimp [ρ_E]; infer_instance
  have hB_mem : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      B.toEuclideanLin z.2) 2 ρ :=
    B.toEuclideanLin.toContinuousLinearMap.comp_memLp' hρ₂
  have hE_mem_ρ : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      z.1 - B.toEuclideanLin z.2) 2 ρ := hρ₁.sub hB_mem
  have hE_mem : MemLp id 2 ρ_E :=
    (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr hE_mem_ρ
  set m_E := ∫ e, e ∂ρ_E
  set SE := TauCeti.covMatrix ρ_E
  set R := ρ.fst.prod ρ.snd
  let f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun z ↦
    2⁻¹ * (Real.log (S.det / SE.det) -
      ⟪(z.1 - B.toEuclideanLin z.2) - m_E,
        SE⁻¹.toEuclideanLin ((z.1 - B.toEuclideanLin z.2) - m_E)⟫ +
      ⟪z.1 - m₁, S⁻¹.toEuclideanLin (z.1 - m₁)⟫)
  have hf_meas : Measurable f := by fun_prop
  set Q := R.withDensity (fun z ↦ ENNReal.ofReal (Real.exp (f z)))
  have hQ_univ : Q Set.univ = 1 := by
    dsimp [Q, R]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hfst,
      lintegral_prod_symm _ (by fun_prop)]
    have hinner : ∀ y : EuclideanSpace ℝ ι,
        ∫⁻ x, ENNReal.ofReal (Real.exp (f (x, y))) ∂(multivariateGaussian m₁ S) = 1 := fun y ↦ by
      have heq : ∀ x : EuclideanSpace ℝ ι, f (x, y) =
          2⁻¹ * (Real.log (S.det / SE.det) -
            ⟪x - (B.toEuclideanLin y + m_E),
              SE⁻¹.toEuclideanLin (x - (B.toEuclideanLin y + m_E))⟫ +
            ⟪x - m₁, S⁻¹.toEuclideanLin (x - m₁)⟫) := fun x ↦ by
        dsimp [f]; rw [sub_sub]
      simp_rw [heq]
      exact lintegral_exp_llr_gaussian_eq_one m₁ (B.toEuclideanLin y + m_E) hS hSE
    simp_rw [hinner, lintegral_const, measure_univ, mul_one]
  have _ : IsProbabilityMeasure Q := ⟨hQ_univ⟩
  have hQR : Q ≪ R := withDensity_absolutelyContinuous R _
  have hRQ : R ≪ Q :=
    absolutelyContinuous_withDensity_ofReal (by fun_prop) (.of_forall fun z ↦ Real.exp_pos (f z))
  have hllr_QR : llr Q R =ᵐ[R] f := TauCeti.llr_withDensity_exp hf_meas.aemeasurable
  have hfst_mem : MemLp id 2 ρ.fst := by
    rw [hfst]; exact IsGaussian.memLp_two_id
  let gE : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪x - m_E, SE⁻¹.toEuclideanLin (x - m_E)⟫
  let gX : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪x - m₁, S⁻¹.toEuclideanLin (x - m₁)⟫
  let φE : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun z ↦ z.1 - B.toEuclideanLin z.2
  have hgE_int : Integrable gE ρ_E :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two hE_mem SE⁻¹ m_E
  have hgX_int : Integrable gX ρ.fst :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two hfst_mem S⁻¹ m₁
  have h1_int : Integrable (fun z ↦ gE (φE z)) ρ :=
    (integrable_map_measure hgE_int.aestronglyMeasurable (by fun_prop)).mp hgE_int
  have h2_int : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ gX z.1) ρ :=
    (integrable_map_measure hgX_int.aestronglyMeasurable measurable_fst.aemeasurable).mp hgX_int
  have hf_int : Integrable f ρ :=
    (((integrable_const (Real.log (S.det / SE.det))).sub h1_int).add h2_int).const_mul 2⁻¹
  have hint_f : ∫ z, f z ∂ρ = 2⁻¹ * Real.log (S.det / SE.det) := by
    have h1_val : ∫ z, gE (φE z) ∂ρ = (Fintype.card ι : ℝ) := by
      rw [← integral_map (by fun_prop) hgE_int.aestronglyMeasurable]
      dsimp only [gE]
      rw [integral_inner_toEuclideanLin_sub_eq_trace_add hE_mem hSE.inv.isHermitian m_E]
      change (SE⁻¹ * SE).trace + ⟪m_E - m_E, SE⁻¹.toEuclideanLin (m_E - m_E)⟫ = _
      rw [Matrix.nonsing_inv_mul SE (isUnit_iff_ne_zero.mpr hSE.det_pos.ne'),
        Matrix.trace_one, sub_self, map_zero, inner_zero_right, add_zero]
    have h2_val : ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, gX z.1 ∂ρ =
        (Fintype.card ι : ℝ) := by
      have hm₁ : ∫ x, x ∂ρ.fst = m₁ := by rw [hfst, integral_id_multivariateGaussian]
      have hcov₁ : TauCeti.covMatrix ρ.fst = S := by
        rw [hfst, covMatrix_multivariateGaussian m₁ hS.posSemidef]
      rw [← integral_map measurable_fst.aemeasurable hgX_int.aestronglyMeasurable]
      change ∫ x, gX x ∂ρ.fst = _
      dsimp only [gX]
      rw [integral_inner_toEuclideanLin_sub_eq_trace_add hfst_mem hS.inv.isHermitian m₁,
        hm₁, hcov₁, Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
        Matrix.trace_one, sub_self, map_zero, inner_zero_right, add_zero]
    have hsum : ∫ z, (Real.log (S.det / SE.det) - gE (φE z) + gX z.1) ∂ρ =
        Real.log (S.det / SE.det) := by
      have hsub : ∫ z, (Real.log (S.det / SE.det) - gE (φE z)) ∂ρ =
          Real.log (S.det / SE.det) - (Fintype.card ι : ℝ) := by
        rw [integral_sub (integrable_const _) h1_int, integral_const, probReal_univ, one_smul,
          h1_val]
      have hadd := integral_add ((integrable_const (Real.log (S.det / SE.det))).sub h1_int) h2_int
      dsimp only [Pi.add_apply, Pi.sub_apply] at hadd
      rw [hadd, hsub, h2_val]
      ring
    change ∫ z, 2⁻¹ * (Real.log (S.det / SE.det) - gE (φE z) + gX z.1) ∂ρ = _
    rw [integral_const_mul, hsum]
  rw [mutualInfo_def]
  change ENNReal.ofReal (2⁻¹ * Real.log (S.det / SE.det)) ≤ klDiv ρ R
  by_cases hac : ρ ≪ R
  · have hρQ : ρ ≪ Q := hac.trans hRQ
    have hchain := TauCeti.llr_add_llr hρQ hac
    have hllr_ρ : llr Q R =ᵐ[ρ] f := hac.ae_le hllr_QR
    have hchain_f : llr ρ Q + f =ᵐ[ρ] llr ρ R := by
      filter_upwards [hchain, hllr_ρ] with z hz₁ hz₂
      simp only [Pi.add_apply] at hz₁ ⊢
      rw [← hz₂, hz₁]
    by_cases hint_ρQ : Integrable (llr ρ Q) ρ
    · have hint_ρR : Integrable (llr ρ R) ρ := (integrable_congr hchain_f).mp (hint_ρQ.add hf_int)
      have hkl_ρQ : (klDiv ρ Q).toReal = ∫ z, llr ρ Q z ∂ρ := by
        rw [toReal_klDiv_of_measure_eq hρQ (by simp)]
      have hkl_ρR : (klDiv ρ R).toReal = ∫ z, llr ρ R z ∂ρ := by
        rw [toReal_klDiv_of_measure_eq hac (by simp)]
      have hne_top : klDiv ρ R ≠ ∞ := klDiv_ne_top hac hint_ρR
      rw [← ENNReal.ofReal_toReal hne_top]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hkl_ρR, ← integral_congr_ae hchain_f, Pi.add_def, integral_add hint_ρQ hf_int,
        ← hkl_ρQ, hint_f]
      linarith [ENNReal.toReal_nonneg (a := klDiv ρ Q)]
    · have hint_ρR : ¬ Integrable (llr ρ R) ρ := fun h' ↦ by
        have h'' := ((integrable_congr hchain_f.symm).mp h').sub hf_int
        rw [add_sub_cancel_right] at h''
        exact hint_ρQ h''
      rw [klDiv_of_not_integrable hint_ρR]
      exact le_top
  · rw [klDiv_of_not_ac hac]
    exact le_top

/-- **Appendix A Eq. `(44)` (`\eqref{eq:gworst_1}`, `appendix.tex:56`)**: for any joint
distribution $\rho$ of $(X_g, \widehat{X})$ with Gaussian source $X_g \sim \mathcal{N}(0, S)$
($S \succ 0$) and positive-definite error covariance
$S_{X_g - \widehat{X}} = \mathrm{Cov}(X_g - \widehat{X})$,
$\mathrm{ENNReal.ofReal}(\frac{1}{2} \log \frac{\det S}{\det S_{X_g - \widehat{X}}}) \le
I(X_g; \widehat{X})$. -/
theorem ofReal_half_log_det_div_cov_sub_le_mutualInfo
    {ρ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} [IsProbabilityMeasure ρ]
    (hρ₁ : MemLp Prod.fst 2 ρ) (hρ₂ : MemLp Prod.snd 2 ρ)
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hfst : ρ.fst = multivariateGaussian 0 S)
    (hSE : (TauCeti.covMatrix (ρ.map fun z ↦ z.1 - z.2)).PosDef) :
    let S_err := TauCeti.covMatrix (ρ.map fun z ↦ z.1 - z.2)
    ENNReal.ofReal (2⁻¹ * Real.log (S.det / S_err.det)) ≤ mutualInfo ρ := by
  have h := ofReal_half_log_det_div_le_mutualInfo_of_residual hρ₁ hρ₂ hS hfst
    (1 : Matrix ι ι ℝ)
  simp only [Matrix.toLpLin_one, LinearMap.id_coe, id_eq] at h
  exact h hSE

/-! #### Diggavi–Cover worst-case additive noise inequality (`\eqref{eq:ineqsss}`, Eq. `(50)`) -/

private lemma channelMutualInfo_map_additiveChannelKernel
    (H L : Matrix ι ι ℝ)
    (P_W P_Z : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure P_W] [IsProbabilityMeasure P_Z] :
    additiveChannelMutualInfo H (P_W.map L.toEuclideanLin) P_Z =
      additiveChannelMutualInfo (H * L) P_W P_Z := by
  let κ_H := additiveChannelKernel H P_Z
  let κ_HL := additiveChannelKernel (H * L) P_Z
  have hκ_apply : ∀ w : EuclideanSpace ℝ ι, κ_HL w = κ_H (L.toEuclideanLin w) := fun w ↦ by
    rw [additiveChannelKernel_apply, additiveChannelKernel_apply]
    congr 1; funext z
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hcomp : κ_HL ∘ₘ P_W = κ_H ∘ₘ (P_W.map L.toEuclideanLin) := by
    ext s hs
    rw [Measure.bind_apply hs κ_HL.aemeasurable,
      Measure.bind_apply hs κ_H.aemeasurable,
      lintegral_map (Kernel.measurable_coe κ_H hs) (by fun_prop)]
    refine lintegral_congr fun w ↦ by rw [hκ_apply]
  rw [additiveChannelMutualInfo_def, additiveChannelMutualInfo_def,
    channelMutualInfo_eq_lintegral_klDiv (P_W.map L.toEuclideanLin) κ_H,
    channelMutualInfo_eq_lintegral_klDiv P_W κ_HL, hcomp,
    lintegral_map (by
      simpa only [Kernel.const_apply] using
        ProbabilityTheory.Kernel.measurable_klDiv κ_H
          (Kernel.const _ (κ_H ∘ₘ (P_W.map L.toEuclideanLin))))
      (by fun_prop)]
  refine lintegral_congr fun w ↦ by rw [hκ_apply]

private lemma cov_linear_single {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (M : Matrix ι ι ℝ) (i j : ι) :
    cov[fun x : EuclideanSpace ℝ ι ↦ (M.toEuclideanLin x) i,
      fun x : EuclideanSpace ℝ ι ↦ (M.toEuclideanLin x) j; P] =
      (M * TauCeti.covMatrix P * Mᵀ) i j := by
  have hcoord : ∀ k : ι,
      (fun x : EuclideanSpace ℝ ι ↦ (M.toEuclideanLin x) k) =
        fun x ↦ ⟪Mᵀ.toEuclideanLin (EuclideanSpace.single k 1), x⟫ := fun k ↦ by
    funext x
    have hadj : Mᵀ.toEuclideanLin = LinearMap.adjoint M.toEuclideanLin := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [hadj, LinearMap.adjoint_inner_left, EuclideanSpace.inner_single_left]
    simp
  rw [hcoord i, hcoord j, ← covarianceBilin_apply_eq_cov hP,
    TauCeti.covarianceBilin_eq_covMatrix P hP]
  have hadj : M.toEuclideanLin = LinearMap.adjoint Mᵀ.toEuclideanLin := by
    nth_rw 1 [← Matrix.transpose_transpose M,
      ← Matrix.conjTranspose_eq_transpose_of_trivial Mᵀ,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [← LinearMap.adjoint_inner_right, ← hadj]
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    ← Matrix.mul_assoc]
  have happly : ((M * TauCeti.covMatrix P * Mᵀ).toLpLin 2 2 (EuclideanSpace.single j 1)).ofLp =
      (M * TauCeti.covMatrix P * Mᵀ).mulVec (EuclideanSpace.single j 1).ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (M * TauCeti.covMatrix P * Mᵀ)
        (EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]
  change ((M * TauCeti.covMatrix P * Mᵀ).toLpLin 2 2 (EuclideanSpace.single j 1)).ofLp i = _
  rw [happly]
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]

omit [Fintype ι] [DecidableEq ι] in
private lemma cov_fst_snd_prod_eq_zero
    {P_X P_Z : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Z]
    {f g : EuclideanSpace ℝ ι → ℝ} (hf : MemLp f 2 P_X) (hg : MemLp g 2 P_Z) :
    cov[fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ f p.1,
      fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ g p.2; P_X.prod P_Z] = 0 := by
  have hf1 : Integrable f P_X := hf.integrable one_le_two
  have hg1 : Integrable g P_Z := hg.integrable one_le_two
  rw [covariance]
  have hm₁ : ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, f p.1 ∂(P_X.prod P_Z) =
      ∫ x, f x ∂P_X := by
    simpa using (TauCeti.isCoupling_prod P_X P_Z).integral_comp_fst hf1.aestronglyMeasurable
  have hm₂ : ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, g p.2 ∂(P_X.prod P_Z) =
      ∫ z, g z ∂P_Z := by
    simpa using (TauCeti.isCoupling_prod P_X P_Z).integral_comp_snd hg1.aestronglyMeasurable
  rw [hm₁, hm₂,
    integral_prod_mul (f := fun x ↦ f x - ∫ x', f x' ∂P_X)
      (g := fun z ↦ g z - ∫ z', g z' ∂P_Z),
    integral_sub hf1 (integrable_const _), integral_const, probReal_univ, one_smul, sub_self,
    zero_mul]

private lemma covMatrix_linear_comb_prod
    {P_X P_Z : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Z]
    (hX : MemLp id 2 P_X) (hZ : MemLp id 2 P_Z) (M N : Matrix ι ι ℝ) :
    TauCeti.covMatrix
        ((P_X.prod P_Z).map fun p ↦ M.toEuclideanLin p.1 + N.toEuclideanLin p.2) =
      M * TauCeti.covMatrix P_X * Mᵀ + N * TauCeti.covMatrix P_Z * Nᵀ := by
  have hπ : TauCeti.IsCoupling (P_X.prod P_Z) P_X P_Z := TauCeti.isCoupling_prod P_X P_Z
  have hfst : MemLp (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → _) 2 (P_X.prod P_Z) :=
    hX.comp_measurePreserving hπ.measurePreserving_fst
  have hsnd : MemLp (Prod.snd : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → _) 2 (P_X.prod P_Z) :=
    hZ.comp_measurePreserving hπ.measurePreserving_snd
  have hM : MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ M.toEuclideanLin p.1) 2
      (P_X.prod P_Z) := M.toEuclideanLin.toContinuousLinearMap.comp_memLp' hfst
  have hN : MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ N.toEuclideanLin p.2) 2
      (P_X.prod P_Z) := N.toEuclideanLin.toContinuousLinearMap.comp_memLp' hsnd
  have hMX : ∀ k : ι, MemLp (fun x : EuclideanSpace ℝ ι ↦ (M.toEuclideanLin x) k) 2 P_X := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp'
      (M.toEuclideanLin.toContinuousLinearMap.comp_memLp' hX)
  have hNZ : ∀ k : ι, MemLp (fun z : EuclideanSpace ℝ ι ↦ (N.toEuclideanLin z) k) 2 P_Z := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp'
      (N.toEuclideanLin.toContinuousLinearMap.comp_memLp' hZ)
  ext i j
  rw [TauCeti.covMatrix_apply, Matrix.add_apply]
  have hMi : MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (M.toEuclideanLin p.1) i) 2
      (P_X.prod P_Z) := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hM
  have hMj : MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (M.toEuclideanLin p.1) j) 2
      (P_X.prod P_Z) := (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hM
  have hNi : MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (N.toEuclideanLin p.2) i) 2
      (P_X.prod P_Z) := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hN
  have hNj : MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (N.toEuclideanLin p.2) j) 2
      (P_X.prod P_Z) := (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hN
  have hcov_map :
      cov[fun v : EuclideanSpace ℝ ι ↦ v i, fun v : EuclideanSpace ℝ ι ↦ v j;
        (P_X.prod P_Z).map fun p ↦ M.toEuclideanLin p.1 + N.toEuclideanLin p.2] =
      cov[(fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (M.toEuclideanLin p.1) i) +
          (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (N.toEuclideanLin p.2) i),
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (M.toEuclideanLin p.1) j) +
          (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (N.toEuclideanLin p.2) j);
        P_X.prod P_Z] :=
    covariance_map (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable (by fun_prop)
  rw [hcov_map, covariance_add_left hMi hNi (hMj.add hNj),
    covariance_add_right hMi hMj hNj, covariance_add_right hNi hMj hNj,
    cov_fst_snd_prod_eq_zero (hMX i) (hNZ j),
    covariance_comm (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (N.toEuclideanLin p.2) i),
    cov_fst_snd_prod_eq_zero (hMX j) (hNZ i), add_zero, zero_add]
  have hcov₁ :
      cov[fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (M.toEuclideanLin p.1) i,
        fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (M.toEuclideanLin p.1) j;
        P_X.prod P_Z] = (M * TauCeti.covMatrix P_X * Mᵀ) i j := by
    have hmap₁ : (P_X.prod P_Z).map Prod.fst = P_X := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have h1 :
        cov[fun x : EuclideanSpace ℝ ι ↦ (M.toEuclideanLin x) i,
          fun x : EuclideanSpace ℝ ι ↦ (M.toEuclideanLin x) j;
          (P_X.prod P_Z).map Prod.fst] =
        cov[fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (M.toEuclideanLin p.1) i,
          fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (M.toEuclideanLin p.1) j;
          P_X.prod P_Z] :=
      covariance_map (by fun_prop) (by fun_prop) measurable_fst.aemeasurable
    rw [← h1, hmap₁, cov_linear_single hX M i j]
  have hcov₂ :
      cov[fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (N.toEuclideanLin p.2) i,
        fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (N.toEuclideanLin p.2) j;
        P_X.prod P_Z] = (N * TauCeti.covMatrix P_Z * Nᵀ) i j := by
    have hmap₂ : (P_X.prod P_Z).map Prod.snd = P_Z := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    have h2 :
        cov[fun z : EuclideanSpace ℝ ι ↦ (N.toEuclideanLin z) i,
          fun z : EuclideanSpace ℝ ι ↦ (N.toEuclideanLin z) j;
          (P_X.prod P_Z).map Prod.snd] =
        cov[fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (N.toEuclideanLin p.2) i,
          fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (N.toEuclideanLin p.2) j;
          P_X.prod P_Z] :=
      covariance_map (by fun_prop) (by fun_prop) measurable_snd.aemeasurable
    rw [← h2, hmap₂, cov_linear_single hZ N i j]
  rw [hcov₁, hcov₂]

private lemma mmse_residual_cov_and_det (A : Matrix ι ι ℝ) {SZ : Matrix ι ι ℝ} (hSZ : SZ.PosDef) :
    let SY := A * Aᵀ + SZ
    let B := Aᵀ * SY⁻¹
    let SE := (1 - B * A) * (1 - B * A)ᵀ + B * SZ * Bᵀ
    SE = 1 - Aᵀ * SY⁻¹ * A ∧ SE.PosDef ∧
      (1 : Matrix ι ι ℝ).det / SE.det = SY.det / SZ.det := by
  dsimp only
  set SY := A * Aᵀ + SZ
  set B := Aᵀ * SY⁻¹
  set SE := (1 - B * A) * (1 - B * A)ᵀ + B * SZ * Bᵀ
  have hSY : SY.PosDef := by
    simpa only [Matrix.mul_one] using
      posDef_mul_posSemidef_mul_transpose_add A Matrix.PosSemidef.one hSZ
  have hSY_inv_t : (SY⁻¹)ᵀ = SY⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSY.inv.isHermitian.eq
  have hSY_inv_mul : SY * SY⁻¹ = 1 :=
    Matrix.mul_nonsing_inv SY (isUnit_iff_ne_zero.mpr hSY.det_pos.ne')
  have hBt : Bᵀ = SY⁻¹ * A := by
    dsimp [B]
    rw [Matrix.transpose_mul, hSY_inv_t, Matrix.transpose_transpose]
  have halg : SE = 1 - Aᵀ * SY⁻¹ * A := by
    dsimp [SE]
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hBt]
    have h1 : B * (A * Aᵀ) * (SY⁻¹ * A) + B * SZ * (SY⁻¹ * A) =
        B * (SY * SY⁻¹) * A := by
      dsimp only [SY]
      noncomm_ring
    calc (1 - B * A) * (1 - Aᵀ * (SY⁻¹ * A)) + B * SZ * (SY⁻¹ * A)
        = 1 - B * A - Aᵀ * (SY⁻¹ * A) +
            (B * (A * Aᵀ) * (SY⁻¹ * A) + B * SZ * (SY⁻¹ * A)) := by
          noncomm_ring
      _ = 1 - Aᵀ * SY⁻¹ * A := by
          rw [h1, hSY_inv_mul, Matrix.mul_one]
          dsimp only [B]
          noncomm_ring
  let R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks 1 Aᵀ A SY
  let _ : Invertible (1 : Matrix ι ι ℝ) := invertibleOne
  have hdet_R₁ : R.det = (1 : Matrix ι ι ℝ).det * SZ.det := by
    dsimp [R]
    rw [Matrix.det_fromBlocks₁₁]
    simp [SY]
  have hdet_R₂ : R.det = SY.det * SE.det := by
    let _ : Invertible SY := hSY.isUnit.invertible
    dsimp [R]
    rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, ← halg, mul_comm]
  have hSE_psd : SE.PosSemidef := by
    have h1 : ((1 - B * A) * (1 - B * A)ᵀ).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial (1 - B * A)]
      exact Matrix.posSemidef_self_mul_conjTranspose (1 - B * A)
    have h2 : (B * SZ * Bᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hSZ.posSemidef.mul_mul_conjTranspose_same B
    exact h1.add h2
  have hSE_det_ne : SE.det ≠ 0 := by
    intro hzero
    have hR_zero : R.det = 0 := by rw [hdet_R₂, hzero, mul_zero]
    rw [hdet_R₁, Matrix.det_one, one_mul] at hR_zero
    exact hSZ.det_pos.ne' hR_zero
  have hSE_pd : SE.PosDef := hSE_psd.posDef_iff_det_ne_zero.mpr hSE_det_ne
  have hdet_div : (1 : Matrix ι ι ℝ).det / SE.det = SY.det / SZ.det := by
    rw [div_eq_div_iff hSE_det_ne hSZ.det_pos.ne', hdet_R₁.symm.trans hdet_R₂]
  exact ⟨halg, hSE_pd, hdet_div⟩

/-- **Diggavi–Cover worst-case additive noise inequality (`\cite[Lem. II.2]{diggavi2001worst}`,
`\eqref{eq:ineqsss}`, Eq. `(50)`)**: for any positive-semidefinite input covariance
$S \succeq 0$, any channel matrix $H \in \mathbb{R}^{d \times d}$, and any square-integrable
additive noise distribution $P_Z$ on $\mathbb{R}^d$ with positive-definite covariance
$S_Z = \mathrm{Cov}(P_Z) \succ 0$, a Gaussian noise $Z_g \sim \mathcal{N}(0, S_Z)$
minimizes the mutual information $I(X_g; H X_g + Z)$ for Gaussian input
$X_g \sim \mathcal{N}(0, S)$:
$I(X_g; H X_g + Z_g) \le I(X_g; H X_g + Z)$. -/
theorem multivariateGaussian_le_additiveChannelMutualInfo (H : Matrix ι ι ℝ)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {P_Z : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_Z] (hZ : MemLp id 2 P_Z)
    (hSZ : (TauCeti.covMatrix P_Z).PosDef) :
    additiveChannelMutualInfo H (multivariateGaussian 0 S)
        (multivariateGaussian 0 (TauCeti.covMatrix P_Z)) ≤
      additiveChannelMutualInfo H (multivariateGaussian 0 S) P_Z := by
  set SZ := TauCeti.covMatrix P_Z
  set L := CFC.sqrt S
  have hLLt : L * Lᵀ = S := hS.sqrt_mul_transpose_sqrt
  have hmap_X : (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).map L.toEuclideanLin =
      multivariateGaussian 0 S := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one L 0
    simpa only [map_zero, add_zero, Matrix.mul_one, hLLt] using h
  set A := H * L
  have hAAt : A * Aᵀ = H * S * Hᵀ := by
    dsimp [A]
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc H L Lᵀ, hLLt]
  have hred : additiveChannelMutualInfo H (multivariateGaussian 0 S) P_Z =
      additiveChannelMutualInfo A (multivariateGaussian 0 1) P_Z := by
    rw [← hmap_X, channelMutualInfo_map_additiveChannelKernel H L (multivariateGaussian 0 1) P_Z]
  rw [hred, additiveChannelMutualInfo_multivariateGaussian H 0 hS hSZ, ← hAAt,
    additiveChannelMutualInfo_eq_mutualInfo]
  set ρ := additiveChannelJoint A (multivariateGaussian 0 1) P_Z
  have hπ : TauCeti.IsCoupling ((multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).prod P_Z)
      (multivariateGaussian 0 1) P_Z :=
    TauCeti.isCoupling_prod (multivariateGaussian 0 1) P_Z
  have hfst_prod : MemLp (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → _) 2
      ((multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).prod P_Z) :=
    IsGaussian.memLp_two_id.comp_measurePreserving hπ.measurePreserving_fst
  have hsnd_prod : MemLp (Prod.snd : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → _) 2
      ((multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).prod P_Z) :=
    hZ.comp_measurePreserving hπ.measurePreserving_snd
  have hρ₁ : MemLp Prod.fst 2 ρ :=
    (memLp_map_measure_iff measurable_fst.aestronglyMeasurable (by fun_prop)).mpr hfst_prod
  have hρ₂ : MemLp Prod.snd 2 ρ :=
    (memLp_map_measure_iff measurable_snd.aestronglyMeasurable (by fun_prop)).mpr
      ((A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hfst_prod).add hsnd_prod)
  have hfst_ρ : ρ.fst = multivariateGaussian 0 1 := fst_additiveChannelJoint A _ P_Z
  obtain ⟨halg, hSE_pd, hdet_div⟩ := mmse_residual_cov_and_det A hSZ
  set SY := A * Aᵀ + SZ
  set B := Aᵀ * SY⁻¹
  have hres_map : ρ.map (fun z ↦ z.1 - B.toEuclideanLin z.2) =
      ((multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).prod P_Z).map
        (fun p ↦ (1 - B * A).toEuclideanLin p.1 + (-B).toEuclideanLin p.2) := by
    dsimp only [ρ]
    rw [additiveChannelJoint_def, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext p
    apply WithLp.ofLp_injective
    simp only [Function.comp_apply, Matrix.toEuclideanLin, map_add, WithLp.ofLp_add,
      WithLp.ofLp_sub, WithLp.ofLp_neg, Matrix.ofLp_toLpLin, map_sub, Matrix.toLin'_one,
      Matrix.toLin'_mul, map_neg, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, LinearMap.neg_apply]
    abel
  have hcov_res : TauCeti.covMatrix (ρ.map fun z ↦ z.1 - B.toEuclideanLin z.2) =
      (1 - B * A) * (1 - B * A)ᵀ + B * SZ * Bᵀ := by
    rw [hres_map, covMatrix_linear_comb_prod IsGaussian.memLp_two_id hZ (1 - B * A) (-B),
      covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one]
    dsimp only [SZ]
    simp
  have hSE_cov : (TauCeti.covMatrix (ρ.map fun z ↦ z.1 - B.toEuclideanLin z.2)).PosDef := by
    rw [hcov_res]; exact hSE_pd
  have hbound := ofReal_half_log_det_div_le_mutualInfo_of_residual hρ₁ hρ₂ Matrix.PosDef.one
    hfst_ρ B hSE_cov
  dsimp only at hbound
  rw [hcov_res, hdet_div] at hbound
  exact hbound

/-- **Full Gaussian vector channel saddle-point inequality**
(`\eqref{eq:ineqsss0}`–`\eqref{eq:ineqsss}`, Eqs. `(49)–(50)`): for any square-integrable input
$X \sim P_X$ with covariance $S = \mathrm{Cov}(P_X)$ and any square-integrable noise $Z \sim P_Z$
with positive-definite covariance $S_Z = \mathrm{Cov}(P_Z) \succ 0$, letting
$X_g \sim \mathcal{N}(0, S)$ and $Z_g \sim \mathcal{N}(0, S_Z)$,
$I(X; H X + Z_g) \le I(X_g; H X_g + Z_g) \le I(X_g; H X_g + Z)$. -/
theorem additiveChannelMutualInfo_saddle_point (H : Matrix ι ι ℝ)
    {P_X P_Z : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Z]
    (hX : MemLp id 2 P_X) (hZ : MemLp id 2 P_Z) (hSZ : (TauCeti.covMatrix P_Z).PosDef) :
    additiveChannelMutualInfo H P_X (multivariateGaussian 0 (TauCeti.covMatrix P_Z)) ≤
        additiveChannelMutualInfo H (multivariateGaussian 0 (TauCeti.covMatrix P_X))
          (multivariateGaussian 0 (TauCeti.covMatrix P_Z)) ∧
      additiveChannelMutualInfo H (multivariateGaussian 0 (TauCeti.covMatrix P_X))
          (multivariateGaussian 0 (TauCeti.covMatrix P_Z)) ≤
        additiveChannelMutualInfo H (multivariateGaussian 0 (TauCeti.covMatrix P_X)) P_Z :=
  ⟨additiveChannelMutualInfo_le_multivariateGaussian H hX hSZ,
    multivariateGaussian_le_additiveChannelMutualInfo H (TauCeti.posSemidef_covMatrix P_X hX)
      hZ hSZ⟩

/-! ### 4. Second-moment trace identity and linear-Gaussian test-channel distortion -/

omit [DecidableEq ι] in
/-- For any square-integrable probability distribution $P$ on $\mathbb{R}^d$, its second moment
equals the trace of its covariance matrix plus the squared norm of its mean:
$\int \|x\|^2\,dP = \mathrm{tr}(\mathrm{Cov}(P)) + \|\int x\,dP\|^2$. -/
theorem integral_norm_sq_eq_trace_covMatrix_add_norm_integral_sq
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP : MemLp id 2 P) :
    ∫ x, ‖x‖ ^ 2 ∂P = (TauCeti.covMatrix P).trace + ‖∫ x, x ∂P‖ ^ 2 := by
  classical
  have h := integral_inner_toEuclideanLin_sub_eq_trace_add hP
    (Matrix.isHermitian_one (n := ι) (α := ℝ)) 0
  simp only [sub_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_coe, id_eq,
    real_inner_self_eq_norm_sq, Matrix.one_mul] at h
  exact h

omit [DecidableEq ι] in
/-- The trace of the covariance matrix of a square-integrable probability measure $P$ on
$\mathbb{R}^d$ is at most its second moment $\int \|x\|^2\,dP$. -/
theorem trace_covMatrix_le_integral_norm_sq
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP : MemLp id 2 P) :
    (TauCeti.covMatrix P).trace ≤ ∫ x, ‖x‖ ^ 2 ∂P := by
  rw [integral_norm_sq_eq_trace_covMatrix_add_norm_integral_sq hP]
  linarith [sq_nonneg ‖∫ x, x ∂P‖]

/-- For any square-integrable source $P_X$ on $\mathbb{R}^d$ with mean $m_X = \int x\,dP_X$ and
covariance $S = \mathrm{Cov}(P_X)$, any matrix $A \in \mathbb{R}^{d \times d}$, and any
positive-semidefinite noise covariance $S_Z \succeq 0$, the mean-shifted linear-Gaussian test
channel $\kappa = \mathrm{additiveChannelKernel}\ A\ (\mathcal{N}((I - A) m_X, S_Z))$ satisfies:
1. $\int \|z.1 - z.2\|^2\,d(P_X \otimes_m \kappa) = \mathrm{tr}((A - I) S (A - I)^T + S_Z)$, and
2. $\mathrm{channelMutualInfo}\ P_X\ \kappa \le
   \mathrm{additiveChannelMutualInfo}\ A\ P_X\ (\mathcal{N}(0, S_Z))$. -/
theorem additiveChannelKernel_shifted_distortion_and_info
    {P_X : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X)
    (A : Matrix ι ι ℝ) {SZ : Matrix ι ι ℝ} (hSZ : SZ.PosSemidef) :
    let m_Z := (1 - A).toEuclideanLin (∫ x, x ∂P_X)
    let κ := additiveChannelKernel A (multivariateGaussian m_Z SZ)
    Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2) (P_X ⊗ₘ κ) ∧
      (∫ z, ‖z.1 - z.2‖ ^ 2 ∂(P_X ⊗ₘ κ) =
        ((A - 1) * TauCeti.covMatrix P_X * (A - 1)ᵀ + SZ).trace) ∧
      channelMutualInfo P_X κ ≤
        additiveChannelMutualInfo A P_X (multivariateGaussian 0 SZ) := by
  dsimp only
  set m_X := ∫ x, x ∂P_X
  set m_Z := (1 - A).toEuclideanLin m_X
  set P_Z := multivariateGaussian m_Z SZ
  set κ := additiveChannelKernel A P_Z
  set ρ := P_X ⊗ₘ κ
  have hρ_eq : ρ = additiveChannelJoint A P_X P_Z :=
    compProd_additiveChannelKernel_eq_additiveChannelJoint A P_X P_Z
  have hπ : TauCeti.IsCoupling (P_X.prod P_Z) P_X P_Z := TauCeti.isCoupling_prod P_X P_Z
  have hfst_prod : MemLp (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → _) 2
      (P_X.prod P_Z) := hX.comp_measurePreserving hπ.measurePreserving_fst
  have hsnd_prod : MemLp (Prod.snd : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → _) 2
      (P_X.prod P_Z) := IsGaussian.memLp_two_id.comp_measurePreserving hπ.measurePreserving_snd
  have hρ₁ : MemLp Prod.fst 2 ρ := by
    rw [hρ_eq]
    exact (memLp_map_measure_iff measurable_fst.aestronglyMeasurable (by fun_prop)).mpr hfst_prod
  have hρ₂ : MemLp Prod.snd 2 ρ := by
    rw [hρ_eq]
    exact (memLp_map_measure_iff measurable_snd.aestronglyMeasurable (by fun_prop)).mpr
      ((A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hfst_prod).add hsnd_prod)
  have hsub_mem : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 - z.2) 2 ρ :=
    hρ₁.sub hρ₂
  have hint_sq : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2) ρ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp hsub_mem
  let ρ_E := ρ.map (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 - z.2)
  have _ : IsProbabilityMeasure ρ_E := by
    dsimp [ρ_E]; infer_instance
  have hE_mem : MemLp id 2 ρ_E :=
    (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr hsub_mem
  have hρE_eq : ρ_E = (P_X.prod P_Z).map
      (fun p ↦ (1 - A).toEuclideanLin p.1 + (-1 : Matrix ι ι ℝ).toEuclideanLin p.2) := by
    dsimp only [ρ_E]
    rw [hρ_eq, additiveChannelJoint_def, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext p
    apply WithLp.ofLp_injective
    simp only [Function.comp_apply, Matrix.toEuclideanLin, WithLp.ofLp_add,
      WithLp.ofLp_sub, WithLp.ofLp_neg, Matrix.ofLp_toLpLin, map_sub, Matrix.toLin'_one,
      map_neg, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.neg_apply]
    abel
  have hcov_E : TauCeti.covMatrix ρ_E = (A - 1) * TauCeti.covMatrix P_X * (A - 1)ᵀ + SZ := by
    rw [hρE_eq, covMatrix_linear_comb_prod hX IsGaussian.memLp_two_id (1 - A) (-1),
      covMatrix_multivariateGaussian m_Z hSZ]
    have hneg : (1 - A) * TauCeti.covMatrix P_X * (1 - A)ᵀ =
        (A - 1) * TauCeti.covMatrix P_X * (A - 1)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_sub, Matrix.transpose_one]
      noncomm_ring
    rw [hneg]
    simp
  have hmean_E : ∫ e, e ∂ρ_E = 0 := by
    rw [hρE_eq, integral_map (by fun_prop) (by fun_prop)]
    have h1 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        (1 - A).toEuclideanLin p.1) (P_X.prod P_Z) :=
      ((1 - A).toEuclideanLin.toContinuousLinearMap.comp_memLp' hfst_prod).integrable one_le_two
    have h2 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        (-1 : Matrix ι ι ℝ).toEuclideanLin p.2) (P_X.prod P_Z) :=
      ((-1 : Matrix ι ι ℝ).toEuclideanLin.toContinuousLinearMap.comp_memLp' hsnd_prod).integrable
        one_le_two
    rw [integral_add h1 h2]
    have hm₁ : ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, (1 - A).toEuclideanLin p.1
        ∂(P_X.prod P_Z) = (1 - A).toEuclideanLin m_X := by
      have hint₁ : Integrable (fun x : EuclideanSpace ℝ ι ↦ (1 - A).toEuclideanLin x) P_X :=
        ((1 - A).toEuclideanLin.toContinuousLinearMap.comp_memLp' hX).integrable one_le_two
      rw [hπ.integral_comp_fst hint₁.aestronglyMeasurable]
      exact (1 - A).toEuclideanLin.toContinuousLinearMap.integral_comp_comm
        (hX.integrable one_le_two)
    have hm₂ : ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        (-1 : Matrix ι ι ℝ).toEuclideanLin p.2 ∂(P_X.prod P_Z) = -m_Z := by
      have hint₂ : Integrable (fun z : EuclideanSpace ℝ ι ↦
          (-1 : Matrix ι ι ℝ).toEuclideanLin z) P_Z :=
        ((-1 : Matrix ι ι ℝ).toEuclideanLin.toContinuousLinearMap.comp_memLp'
          IsGaussian.memLp_two_id).integrable one_le_two
      have hcomm : ∫ y, (-1 : Matrix ι ι ℝ).toEuclideanLin y ∂P_Z =
          (-1 : Matrix ι ι ℝ).toEuclideanLin (∫ y, y ∂P_Z) :=
        (-1 : Matrix ι ι ℝ).toEuclideanLin.toContinuousLinearMap.integral_comp_comm
          (IsGaussian.memLp_two_id.integrable one_le_two (μ := P_Z))
      rw [hπ.integral_comp_snd hint₂.aestronglyMeasurable, hcomm, integral_id_multivariateGaussian]
      apply WithLp.ofLp_injective
      simp [Matrix.toEuclideanLin]
    rw [hm₁, hm₂]
    dsimp only [m_Z]
    abel
  have hdist_val : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂ρ =
      ((A - 1) * TauCeti.covMatrix P_X * (A - 1)ᵀ + SZ).trace := by
    have hmap_int : ∫ e, ‖e‖ ^ 2 ∂ρ_E = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂ρ :=
      integral_map (by fun_prop) (by fun_prop)
    rw [← hmap_int, integral_norm_sq_eq_trace_covMatrix_add_norm_integral_sq hE_mem,
      hcov_E, hmean_E, norm_zero, sq, mul_zero, add_zero]
  have hPZ_eq : P_Z = (multivariateGaussian 0 SZ).map (fun z ↦ z + m_Z) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) hSZ (1 : Matrix ι ι ℝ) m_Z
    simpa only [map_zero, zero_add, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_coe, id_eq] using h.symm
  have hjoint_map : additiveChannelJoint A P_X P_Z =
      (additiveChannelJoint A P_X (multivariateGaussian 0 SZ)).map
        (Prod.map id fun y ↦ y + m_Z) := by
    rw [additiveChannelJoint_def, additiveChannelJoint_def, hPZ_eq]
    nth_rw 1 [← Measure.map_id (μ := P_X)]
    rw [Measure.map_prod_map P_X (multivariateGaussian 0 SZ) measurable_id (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext p
    simp [Prod.map, add_assoc]
  have hinfo_le : channelMutualInfo P_X κ ≤
      additiveChannelMutualInfo A P_X (multivariateGaussian 0 SZ) := by
    change additiveChannelMutualInfo A P_X P_Z ≤ _
    rw [additiveChannelMutualInfo_eq_mutualInfo, additiveChannelMutualInfo_eq_mutualInfo,
      hjoint_map]
    exact mutualInfo_map_prodMap_le _ measurable_id (by fun_prop)
  exact ⟨hint_sq, hdist_val, hinfo_le⟩

end Papers.arxiv_2405_06528
