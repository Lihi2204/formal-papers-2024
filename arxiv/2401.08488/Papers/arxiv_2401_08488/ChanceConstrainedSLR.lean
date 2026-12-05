module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Duc Anh, Tran Anh Tuan, Tran Ngoc Thang,
   Nguyen Thi Ngoc Anh, "A Novel Approach in Solving Stochastic Generalized Linear Regression
   via Nonconvex Programming", arXiv:2401.08488 (v1), https://arxiv.org/abs/2401.08488v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Statistics.GeneralizedLinear.BinaryChoice
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Block
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Chance-Constrained Stochastic Logistic Regression

This module formalizes Section 3.1 of Vu Duc Anh, Tran Anh Tuan, Tran Ngoc Thang, and
Nguyen Thi Ngoc Anh, *A Novel Approach in Solving Stochastic Generalized Linear Regression via
Nonconvex Programming* (`arXiv:2401.08488v1`, lines 285–452), developing the chance-constrained
stochastic logistic regression models $(P_1)$–$(P_4)$, their deterministic second-order cone
equivalents, the positive-semidefiniteness characterization of covariance matrices, and the
convexity analysis of the block-vector problem:

1. **Standard normal CDF and quantile function (`stdNormalCdf`, `stdNormalQuantile`)**:
   cumulative distribution function and lower generalized inverse of `gaussianReal 0 1`,
   `IsCdf` instance, continuity, strict monotonicity, reflection symmetry $\Phi(-x) = 1 - \Phi(x)$
   and $\Phi^{-1}(1 - p) = -\Phi^{-1}(p)$, median identities $\Phi(0) = 1 / 2$ and
   $\Phi^{-1}(1 / 2) = 0$, positivity on $(1 / 2, 1)$, and Galois equivalences on $(0, 1)$.
2. **Chance-constrained formulations $(P_1)$, $(P_2)$, $(P_3)$, and cleared-denominator SOCP**:
   logistic negative log-likelihood objectives `slrObjectiveP1` and `slrObjective`, exact equality
   with `∑ i, ProbabilityTheory.bernoulliNLL (y i) (ε i)`, feasible sets `feasibleSetP1`,
   `feasibleSetP2`, `feasibleSetP3Unreduced`, `feasibleSetP3`, and `feasibleSetSOCP`,
   unconditional Gaussian equivalence $(P_1) \Leftrightarrow \mathrm{SOCP}$ for all
   $(w, \varepsilon)$ (including $w = 0$ and singular positive-semidefinite covariances), and
   equivalence of $(P_1)$, $(P_2)$, $(P_3)$, and $\mathrm{SOCP}$ whenever $w^T V_i w > 0$ for all
   $i$.
3. **Block-vector formulation $(P_4)$**: coordinate-splitting and joining maps `splitZ` and
   `joinZ` on `EuclideanSpace ℝ (Fin (d + N))`, augmented block covariance matrix `augCovMatrix`,
   augmented linear constraint vectors `augCoeffVec`, block-vector objective `objectiveP4`,
   constraint functions `constraintG1`–`constraintG4`, feasible sets `feasibleSetP4` and
   `feasibleSetSOCP_p4`, and exact correspondences with $(P_3)$ and the cleared-denominator SOCP.
4. **Covariance matrix characterization**: equivalence between realizability as the covariance
   matrix of a square-integrable probability measure or random vector on `EuclideanSpace ℝ (Fin d)`
   and positive semidefiniteness `V.PosSemidef`.
5. **Convexity of the cleared-denominator SOCP and $(P_4)$**: convexity of the positive-semidefinite
   quadratic-form seminorm $w \mapsto \sqrt{w^T V w}$, containment of $0$ and convexity of
   `feasibleSetSOCP_p4`, convexity of `C ∩ feasibleSetP4` on any convex set `C` where the
   augmented quadratic forms are strictly positive, and global convexity of `objectiveP4`.

## Main declarations

- `Papers.arxiv_2401_08488.stdNormalCdf`, `Papers.arxiv_2401_08488.stdNormalQuantile`,
  `Papers.arxiv_2401_08488.isCdf_stdNormalCdf`,
  `Papers.arxiv_2401_08488.strictMono_stdNormalCdf`,
  `Papers.arxiv_2401_08488.stdNormalCdf_neg`, `Papers.arxiv_2401_08488.stdNormalCdf_zero`,
  `Papers.arxiv_2401_08488.stdNormalQuantile_half`,
  `Papers.arxiv_2401_08488.stdNormalQuantile_inv_two`,
  `Papers.arxiv_2401_08488.stdNormalQuantile_pos_of_mem_Ioo`,
  `Papers.arxiv_2401_08488.stdNormalQuantile_one_sub`,
  `Papers.arxiv_2401_08488.stdNormalQuantile_le_iff`,
  `Papers.arxiv_2401_08488.le_stdNormalQuantile_iff`: standard normal CDF, quantile, symmetry,
  and Galois equivalences.
- `Papers.arxiv_2401_08488.slrObjectiveP1`, `Papers.arxiv_2401_08488.slrObjective`,
  `Papers.arxiv_2401_08488.slrObjectiveP1_eq_slrObjective`,
  `Papers.arxiv_2401_08488.slrObjective_eq_sum_bernoulliNLL`: stochastic logistic regression
  objectives and Bernoulli negative log-likelihood identity.
- `Papers.arxiv_2401_08488.feasibleSetP1`, `Papers.arxiv_2401_08488.feasibleSetP2`,
  `Papers.arxiv_2401_08488.feasibleSetP3Unreduced`,
  `Papers.arxiv_2401_08488.feasibleSetP3Unreduced_eq_feasibleSetP3`,
  `Papers.arxiv_2401_08488.feasibleSetP3`, `Papers.arxiv_2401_08488.feasibleSetSOCP`,
  `Papers.arxiv_2401_08488.mem_feasibleSetP1_iff_mem_feasibleSetSOCP`,
  `Papers.arxiv_2401_08488.mem_feasibleSetP1_iff_mem_feasibleSetP2_of_pos`,
  `Papers.arxiv_2401_08488.mem_feasibleSetP2_iff_mem_feasibleSetP3_of_pos`,
  `Papers.arxiv_2401_08488.mem_feasibleSetP1_iff_mem_feasibleSetP3_of_pos`: chance-constrained
  and deterministic-equivalent feasible sets.
- `Papers.arxiv_2401_08488.splitZ`, `Papers.arxiv_2401_08488.joinZ`,
  `Papers.arxiv_2401_08488.augCovMatrix`, `Papers.arxiv_2401_08488.augCoeffVec`,
  `Papers.arxiv_2401_08488.quadForm_augCovMatrix`,
  `Papers.arxiv_2401_08488.posSemidef_augCovMatrix`,
  `Papers.arxiv_2401_08488.inner_augCoeffVec`,
  `Papers.arxiv_2401_08488.objectiveP4`,
  `Papers.arxiv_2401_08488.constraintG1`, `Papers.arxiv_2401_08488.constraintG2`,
  `Papers.arxiv_2401_08488.constraintG3`, `Papers.arxiv_2401_08488.constraintG4`,
  `Papers.arxiv_2401_08488.feasibleSetP4`, `Papers.arxiv_2401_08488.feasibleSetSOCP_p4`:
  block-vector formulation $(P_4)$ and its cleared-denominator SOCP counterpart.
- `Papers.arxiv_2401_08488.exists_probMeasure_covMatrix_eq_iff_posSemidef`,
  `Papers.arxiv_2401_08488.exists_randomVec_covMatrix_eq_iff_posSemidef`: covariance matrix
  characterization via positive semidefiniteness.
- `Papers.arxiv_2401_08488.seminorm_quadForm_convex`,
  `Papers.arxiv_2401_08488.zero_mem_feasibleSetSOCP_p4`,
  `Papers.arxiv_2401_08488.convex_feasibleSetSOCP_p4`,
  `Papers.arxiv_2401_08488.convex_feasibleSetP4_inter_of_pos`,
  `Papers.arxiv_2401_08488.convexOn_univ_objectiveP4`,
  `Papers.arxiv_2401_08488.convexOn_feasibleSetSOCP_p4_objectiveP4`: convexity of the SOCP
  feasible set, positive-quadratic locus, and $(P_4)$ objective.

## Source correspondence

Anchored to `templateArxiv.tex` (`arXiv:2401.08488v1`, Section 3.1,
lines 285–452):
- Problem $(P_1)$ (`\label{p1}`, lines 289–297):
  `slrObjectiveP1`, `feasibleSetP1`. (Note: the source writes $\sigma(-z) = (1 + e^{-z})^{-1}$
  for the standard logistic sigmoid `Real.sigmoid z`.)
- Problem $(P_2)$ (`\label{p2}`, lines 317–325):
  `slrObjective`, `slrObjectiveP1_eq_slrObjective`, `slrObjective_eq_sum_bernoulliNLL`,
  `feasibleSetP2`, `mem_feasibleSetP1_iff_mem_feasibleSetP2_of_pos`.
- Problem $(P_3)$ (`\label{p3}`, lines 354–375) and cleared-denominator SOCP reformulation (from
  `\label{p1}` and `\label{p3}`, lines 289–297, 354–375):
  `stdNormalCdf`, `stdNormalQuantile`, `feasibleSetP3Unreduced`,
  `feasibleSetP3Unreduced_eq_feasibleSetP3`, `feasibleSetP3`, `feasibleSetSOCP`,
  `mem_feasibleSetP1_iff_mem_feasibleSetSOCP`, `mem_feasibleSetP2_iff_mem_feasibleSetP3_of_pos`,
  `mem_feasibleSetP3_iff_mem_feasibleSetSOCP_of_pos`,
  `mem_feasibleSetP1_iff_mem_feasibleSetP3_of_pos`.
- Problem $(P_4)$ (`\label{p4}`, lines 386–414, 423–429):
  `splitZ`, `joinZ`, `augCovMatrix`, `augCoeffVec`, `quadForm_augCovMatrix`,
  `posSemidef_augCovMatrix`, `inner_augCoeffVec`, `objectiveP4`,
  `constraintG1`, `constraintG2`, `constraintG3`, `constraintG4`, `feasibleSetP4`,
  `feasibleSetSOCP_p4`.
- Proposition 3.1 (`\label{p3.1}`, lines 415–417):
  `exists_probMeasure_covMatrix_eq_iff_posSemidef`,
  `exists_randomVec_covMatrix_eq_iff_posSemidef`.
- Lemma 3.1 (`\label{lm3.1}`, lines 418–451) and convexity of $(P_4)$ (line 452):
  `seminorm_quadForm_convex`, `zero_mem_feasibleSetSOCP_p4`, `convex_feasibleSetSOCP_p4`,
  `convex_feasibleSetP4_inter_of_pos`, `convexOn_univ_objectiveP4`,
  `convexOn_feasibleSetSOCP_p4_objectiveP4`.

## Formalization Notes

Two mathematical scope conditions in Section 3.1 of `arXiv:2401.08488v1` are made explicit in our
statements:
1. **Degenerate variance boundary in $(P_2)$ and $(P_3)$**: The divided-form constraints in
   $(P_3)$ divide by $\sqrt{\mathbf{w}^T V_{\overline{x}^{(i)}} \mathbf{w}}$, which
   vanishes whenever $\mathbf{w} = 0$ or $\mathbf{w} \in \ker V_{\overline{x}^{(i)}}$. Moreover,
   when $\mathbf{w}^T V_{\overline{x}^{(i)}} \mathbf{w} = 0$ and $\alpha_i = 0$ with
   $\mathbf{w}^T \mathbf{m}_{\overline{x}^{(i)}} = \varepsilon_i$, $(P_1)$ and the
   cleared-denominator SOCP are satisfied, whereas $(P_2)$ fails because
   $\mathbb{P}(0 \le 0) = 1 > (1 - \beta_i) / 2$ for $\beta_i \in (0, 1)$. Accordingly,
   `mem_feasibleSetP1_iff_mem_feasibleSetSOCP` holds unconditionally for all
   $(\mathbf{w}, \varepsilon)$, while `mem_feasibleSetP1_iff_mem_feasibleSetP2_of_pos`,
   `mem_feasibleSetP2_iff_mem_feasibleSetP3_of_pos`, and
   `mem_feasibleSetP1_iff_mem_feasibleSetP3_of_pos` require
   $0 < \mathbf{w}^T V_{\overline{x}^{(i)}} \mathbf{w}$ for all $i$.
2. **Non-convexity of the raw $(P_4)$ feasible set and singularity of
   $V_{[\overline{x}^{(i)}, \mathbf{K}^{(i)}]}$**:
   In $(P_4)$ (`\label{p4}`, line 388) and the proof of Lemma 3.1 (`\label{lm3.1}`, line 431), the
   source imposes $\mathbf{Z} \neq 0$ and asserts that $\mathbf{Z} \neq 0$ implies
   $V_{[\overline{x}^{(i)}, \mathbf{K}^{(i)}]}$ is positive definite. Because its bottom-right
   $N \times N$ block is zero, $V_{[\overline{x}^{(i)}, \mathbf{K}^{(i)}]}$ is singular whenever
   $N \ge 1$, and the raw set $\{Z \neq 0 \mid G_i^{(k)}(Z) \le 0\}$ is not convex in general (for
   example, when $\mathbf{m}_{\overline{x}^{(i)}} = 0$ or when $Z$ and $-Z$ both lie in the set,
   their midpoint $0$ is excluded). Clearing denominators and retaining $0$ yields the convex
   SOCP feasible set `feasibleSetSOCP_p4`, which agrees with `feasibleSetP4` on any convex set
   where all augmented quadratic forms are strictly positive
   (`convex_feasibleSetP4_inter_of_pos`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace MatrixOrder Matrix

namespace Papers.arxiv_2401_08488

/-! ### Standard Normal CDF and Quantile Function -/

section StandardNormal

/-- Cumulative distribution function $\Phi(x) = \mathbb{P}(\mathcal{N}(0, 1) \le x)$ of the
standard normal distribution on `ℝ`. -/
noncomputable def stdNormalCdf (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Definitional unfolding of `stdNormalCdf`. -/
theorem stdNormalCdf_def (x : ℝ) :
    stdNormalCdf x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x :=
  rfl

/-- Lower generalized inverse quantile function
$\Phi^{-1}(p) = \inf \{x \in \mathbb{R} \mid p \le \Phi(x)\}$ of the standard normal
distribution. -/
noncomputable def stdNormalQuantile (p : ℝ) : ℝ :=
  ProbabilityTheory.genInvCdf stdNormalCdf p

/-- Definitional unfolding of `stdNormalQuantile`. -/
theorem stdNormalQuantile_def (p : ℝ) :
    stdNormalQuantile p = ProbabilityTheory.genInvCdf stdNormalCdf p :=
  rfl

/-- The standard normal cumulative distribution function satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_stdNormalCdf : ProbabilityTheory.IsCdf stdNormalCdf :=
  ProbabilityTheory.isCdf_cdf (ProbabilityTheory.gaussianReal 0 1)

/-- The standard normal cumulative distribution function is continuous everywhere on `ℝ`. -/
theorem continuous_stdNormalCdf : Continuous stdNormalCdf :=
  continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

/-- The standard normal cumulative distribution function is strictly increasing on `ℝ`. -/
theorem strictMono_stdNormalCdf : StrictMono stdNormalCdf :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- The standard normal cumulative distribution function is strictly positive everywhere. -/
theorem stdNormalCdf_pos (x : ℝ) : 0 < stdNormalCdf x :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

/-- The standard normal cumulative distribution function is strictly less than `1` everywhere. -/
theorem stdNormalCdf_lt_one (x : ℝ) : stdNormalCdf x < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- Reflection symmetry $\Phi(-x) = 1 - \Phi(x)$ of the standard normal CDF. -/
theorem stdNormalCdf_neg (x : ℝ) : stdNormalCdf (-x) = 1 - stdNormalCdf x :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

/-- Median identity $\Phi(0) = 1 / 2$ of the standard normal CDF. -/
@[simp]
theorem stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- Right-inverse identity $\Phi(\Phi^{-1}(p)) = p$ for $p \in (0, 1)$. -/
theorem stdNormalCdf_stdNormalQuantile {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    stdNormalCdf (stdNormalQuantile p) = p :=
  isCdf_stdNormalCdf.apply_genInvCdf continuous_stdNormalCdf hp.1 hp.2

/-- Left-inverse identity $\Phi^{-1}(\Phi(x)) = x$ for all $x \in \mathbb{R}$. -/
@[simp]
theorem stdNormalQuantile_stdNormalCdf (x : ℝ) :
    stdNormalQuantile (stdNormalCdf x) = x :=
  isCdf_stdNormalCdf.genInvCdf_apply_self_of_strictMono strictMono_stdNormalCdf x

/-- Lower Galois equivalence $\Phi^{-1}(p) \le x \iff p \le \Phi(x)$ for $p \in (0, 1)$. -/
theorem stdNormalQuantile_le_iff {p x : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    stdNormalQuantile p ≤ x ↔ p ≤ stdNormalCdf x :=
  isCdf_stdNormalCdf.genInvCdf_le_iff hp.1 hp.2

/-- Upper Galois equivalence $x \le \Phi^{-1}(p) \iff \Phi(x) \le p$ for $p \in (0, 1)$. -/
theorem le_stdNormalQuantile_iff {p x : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    x ≤ stdNormalQuantile p ↔ stdNormalCdf x ≤ p := by
  rw [← strictMono_stdNormalCdf.le_iff_le, stdNormalCdf_stdNormalQuantile hp]

/-- Strict monotonicity of the standard normal quantile function on $(0, 1)$. -/
theorem strictMonoOn_stdNormalQuantile : StrictMonoOn stdNormalQuantile (Set.Ioo (0 : ℝ) 1) :=
  isCdf_stdNormalCdf.strictMonoOn_genInvCdf continuous_stdNormalCdf

/-- Median quantile identity $\Phi^{-1}(1 / 2) = 0$. -/
theorem stdNormalQuantile_half : stdNormalQuantile (1 / 2) = 0 := by
  rw [← stdNormalCdf_zero, stdNormalQuantile_stdNormalCdf]

/-- Median quantile identity $\Phi^{-1}(2^{-1}) = 0$. -/
@[simp]
theorem stdNormalQuantile_inv_two : stdNormalQuantile (2 : ℝ)⁻¹ = 0 := by
  rw [← one_div]
  exact stdNormalQuantile_half

/-- Strict positivity $\Phi^{-1}(p) > 0$ for upper-tail probability levels $p \in (1 / 2, 1)$. -/
theorem stdNormalQuantile_pos_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    0 < stdNormalQuantile p := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp01 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  rw [← stdNormalQuantile_half]
  exact strictMonoOn_stdNormalQuantile hhalf hp01 hp.1

/-- Strict negativity $\Phi^{-1}(p) < 0$ for lower-tail probability levels $p \in (0, 1 / 2)$. -/
theorem stdNormalQuantile_neg_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    stdNormalQuantile p < 0 := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp01 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  rw [← stdNormalQuantile_half]
  exact strictMonoOn_stdNormalQuantile hp01 hhalf hp.2

/-- Complement symmetry $\Phi^{-1}(1 - p) = -\Phi^{-1}(p)$ for $p \in (0, 1)$. -/
theorem stdNormalQuantile_one_sub {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    stdNormalQuantile (1 - p) = -stdNormalQuantile p := by
  have h1p : 1 - p = stdNormalCdf (-stdNormalQuantile p) := by
    rw [stdNormalCdf_neg, stdNormalCdf_stdNormalQuantile hp]
  rw [h1p, stdNormalQuantile_stdNormalCdf]

end StandardNormal

/-! ### Chance-Constrained Stochastic Logistic Regression Formulations $(P_1)$–$(P_3)$ -/

section FormulationsP1ToP3

/-- Sigmoid cross-entropy objective of problem $(P_1)$:
$-\sum_{i=1}^N \bigl(y_i \log \sigma(\varepsilon_i) +
(1 - y_i) \log(1 - \sigma(\varepsilon_i))\bigr)$. -/
noncomputable def slrObjectiveP1 {N : ℕ} (y ε : Fin N → ℝ) : ℝ :=
  -∑ i : Fin N, (y i * Real.log (Real.sigmoid (ε i)) +
    (1 - y i) * Real.log (1 - Real.sigmoid (ε i)))

/-- Definitional unfolding of `slrObjectiveP1`. -/
theorem slrObjectiveP1_def {N : ℕ} (y ε : Fin N → ℝ) :
    slrObjectiveP1 y ε =
      -∑ i : Fin N, (y i * Real.log (Real.sigmoid (ε i)) +
        (1 - y i) * Real.log (1 - Real.sigmoid (ε i))) :=
  rfl

/-- Log-partition objective of problems $(P_2)$ and $(P_3)$:
$-\sum_{i=1}^N \bigl(y_i \varepsilon_i - \log(e^{\varepsilon_i} + 1)\bigr)$. -/
noncomputable def slrObjective {N : ℕ} (y ε : Fin N → ℝ) : ℝ :=
  -∑ i : Fin N, (y i * ε i - Real.log (Real.exp (ε i) + 1))

/-- Definitional unfolding of `slrObjective`. -/
theorem slrObjective_def {N : ℕ} (y ε : Fin N → ℝ) :
    slrObjective y ε = -∑ i : Fin N, (y i * ε i - Real.log (Real.exp (ε i) + 1)) :=
  rfl

/-- `slrObjectiveP1` equals the sum of `PaperLib.ProbabilityTheory.bernoulliNLL` terms. -/
theorem slrObjectiveP1_eq_sum_bernoulliNLL {N : ℕ} (y ε : Fin N → ℝ) :
    slrObjectiveP1 y ε = ∑ i : Fin N, PaperLib.ProbabilityTheory.bernoulliNLL (y i) (ε i) := by
  rw [slrObjectiveP1_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PaperLib.ProbabilityTheory.bernoulliNLL_def]
  ring

/-- `slrObjective` equals the sum of `PaperLib.ProbabilityTheory.bernoulliNLL` terms. -/
theorem slrObjective_eq_sum_bernoulliNLL {N : ℕ} (y ε : Fin N → ℝ) :
    slrObjective y ε = ∑ i : Fin N, PaperLib.ProbabilityTheory.bernoulliNLL (y i) (ε i) := by
  rw [slrObjective_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PaperLib.ProbabilityTheory.bernoulliNLL_eq_neg_mul_add_log_one_add_exp,
    add_comm 1 (Real.exp (ε i))]
  ring

/-- Exact equality between the sigmoid objective of $(P_1)$ and the log-partition objective of
$(P_2)$ and $(P_3)$. -/
theorem slrObjectiveP1_eq_slrObjective {N : ℕ} (y ε : Fin N → ℝ) :
    slrObjectiveP1 y ε = slrObjective y ε := by
  rw [slrObjectiveP1_eq_sum_bernoulliNLL, slrObjective_eq_sum_bernoulliNLL]

/-- Feasible set of problem $(P_1)$: pairs $(w, \varepsilon)$ satisfying the two-sided chance
constraints
$\mathbb{P}(|\langle w, \overline{x}^{(i)}\rangle - \varepsilon_i| \le \alpha_i) \ge \beta_i$
and zero-mean conditions $\mathbb{E}[\langle w, \overline{x}^{(i)}\rangle - \varepsilon_i] = 0$. -/
def feasibleSetP1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N d : ℕ}
    (xBar : Fin N → Ω → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × (Fin N → ℝ)) :=
  {p | ∀ i : Fin N,
    β i ≤ P.real {ω | |inner ℝ p.1 (xBar i ω) - p.2 i| ≤ α i} ∧
    ∫ ω, (inner ℝ p.1 (xBar i ω) - p.2 i) ∂P = 0}

/-- Membership characterization for `feasibleSetP1`. -/
theorem mem_feasibleSetP1_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N d : ℕ}
    (xBar : Fin N → Ω → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ε : Fin N → ℝ) :
    (w, ε) ∈ feasibleSetP1 P xBar α β ↔
      ∀ i : Fin N,
        β i ≤ P.real {ω | |inner ℝ w (xBar i ω) - ε i| ≤ α i} ∧
        ∫ ω, (inner ℝ w (xBar i ω) - ε i) ∂P = 0 :=
  Iff.rfl

/-- Feasible set of problem $(P_2)$: pairs $(w, \varepsilon)$ satisfying the split upper and lower
tail chance constraints and zero-mean conditions. -/
def feasibleSetP2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N d : ℕ}
    (xBar : Fin N → Ω → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × (Fin N → ℝ)) :=
  {p | ∀ i : Fin N,
    (β i + 1) / 2 ≤ P.real {ω | inner ℝ p.1 (xBar i ω) - p.2 i ≤ α i} ∧
    P.real {ω | inner ℝ p.1 (xBar i ω) - p.2 i ≤ -α i} ≤ (1 - β i) / 2 ∧
    ∫ ω, (inner ℝ p.1 (xBar i ω) - p.2 i) ∂P = 0}

/-- Membership characterization for `feasibleSetP2`. -/
theorem mem_feasibleSetP2_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N d : ℕ}
    (xBar : Fin N → Ω → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ε : Fin N → ℝ) :
    (w, ε) ∈ feasibleSetP2 P xBar α β ↔
      ∀ i : Fin N,
        (β i + 1) / 2 ≤ P.real {ω | inner ℝ w (xBar i ω) - ε i ≤ α i} ∧
        P.real {ω | inner ℝ w (xBar i ω) - ε i ≤ -α i} ≤ (1 - β i) / 2 ∧
        ∫ ω, (inner ℝ w (xBar i ω) - ε i) ∂P = 0 :=
  Iff.rfl

/-- Unreduced feasible set of problem $(P_3)$ prior to substituting
$\langle w, m_i \rangle = \varepsilon_i$ into the quantile numerators. -/
noncomputable def feasibleSetP3Unreduced {N d : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × (Fin N → ℝ)) :=
  {p | ∀ i : Fin N,
    stdNormalQuantile ((β i + 1) / 2) -
      (α i + p.2 i - inner ℝ p.1 (m i)) / Real.sqrt (p.1.ofLp ⬝ᵥ (V i) *ᵥ p.1.ofLp) ≤ 0 ∧
    (-α i + p.2 i - inner ℝ p.1 (m i)) / Real.sqrt (p.1.ofLp ⬝ᵥ (V i) *ᵥ p.1.ofLp) -
      stdNormalQuantile ((1 - β i) / 2) ≤ 0 ∧
    inner ℝ p.1 (m i) - p.2 i = 0}

/-- Membership characterization for `feasibleSetP3Unreduced`. -/
theorem mem_feasibleSetP3Unreduced_iff {N d : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ε : Fin N → ℝ) :
    (w, ε) ∈ feasibleSetP3Unreduced V m α β ↔
      ∀ i : Fin N,
        stdNormalQuantile ((β i + 1) / 2) -
          (α i + ε i - inner ℝ w (m i)) / Real.sqrt (w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp) ≤ 0 ∧
        (-α i + ε i - inner ℝ w (m i)) / Real.sqrt (w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp) -
          stdNormalQuantile ((1 - β i) / 2) ≤ 0 ∧
        inner ℝ w (m i) - ε i = 0 :=
  Iff.rfl

/-- Feasible set of problem $(P_3)$ in divided quantile form. -/
noncomputable def feasibleSetP3 {N d : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × (Fin N → ℝ)) :=
  {p | ∀ i : Fin N,
    stdNormalQuantile ((β i + 1) / 2) - α i / Real.sqrt (p.1.ofLp ⬝ᵥ (V i) *ᵥ p.1.ofLp) ≤ 0 ∧
    (-α i) / Real.sqrt (p.1.ofLp ⬝ᵥ (V i) *ᵥ p.1.ofLp) - stdNormalQuantile ((1 - β i) / 2) ≤ 0 ∧
    inner ℝ p.1 (m i) - p.2 i = 0}

/-- Membership characterization for `feasibleSetP3`. -/
theorem mem_feasibleSetP3_iff {N d : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ε : Fin N → ℝ) :
    (w, ε) ∈ feasibleSetP3 V m α β ↔
      ∀ i : Fin N,
        stdNormalQuantile ((β i + 1) / 2) - α i / Real.sqrt (w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp) ≤ 0 ∧
        (-α i) / Real.sqrt (w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp) - stdNormalQuantile ((1 - β i) / 2) ≤ 0 ∧
        inner ℝ w (m i) - ε i = 0 :=
  Iff.rfl

/-- Exact equality between the unreduced and reduced $(P_3)$ feasible sets via the mean
identity $\langle w, m_i \rangle - \varepsilon_i = 0$. -/
theorem feasibleSetP3Unreduced_eq_feasibleSetP3 {N d : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ) :
    feasibleSetP3Unreduced V m α β = feasibleSetP3 V m α β := by
  ext ⟨w, ε⟩
  rw [mem_feasibleSetP3Unreduced_iff, mem_feasibleSetP3_iff]
  refine forall_congr' fun i ↦ ?_
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩
    have heq : inner ℝ w (m i) = ε i := sub_eq_zero.mp h3
    rw [heq, add_sub_cancel_right] at h1 h2
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have heq : inner ℝ w (m i) = ε i := sub_eq_zero.mp h3
    refine ⟨?_, ?_, h3⟩
    · rwa [heq, add_sub_cancel_right]
    · rwa [heq, add_sub_cancel_right]

/-- Cleared-denominator second-order cone feasible set corresponding to $(P_1)$–$(P_3)$:
$\Phi^{-1}((\beta_i + 1) / 2) \sqrt{w^T V_i w} \le \alpha_i$ and
$\langle w, m_i \rangle - \varepsilon_i = 0$. -/
noncomputable def feasibleSetSOCP {N d : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × (Fin N → ℝ)) :=
  {p | ∀ i : Fin N,
    stdNormalQuantile ((β i + 1) / 2) * Real.sqrt (p.1.ofLp ⬝ᵥ (V i) *ᵥ p.1.ofLp) ≤ α i ∧
    inner ℝ p.1 (m i) - p.2 i = 0}

/-- Membership characterization for `feasibleSetSOCP`. -/
theorem mem_feasibleSetSOCP_iff {N d : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ε : Fin N → ℝ) :
    (w, ε) ∈ feasibleSetSOCP V m α β ↔
      ∀ i : Fin N,
        stdNormalQuantile ((β i + 1) / 2) * Real.sqrt (w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp) ≤ α i ∧
        inner ℝ w (m i) - ε i = 0 :=
  Iff.rfl

section GaussianEquivalences

private lemma integral_inner_sub_eq_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.multivariateGaussian m V) P)
    (w : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    (∫ ω, (inner ℝ w (X ω) - c) ∂P = 0) ↔ inner ℝ w m - c = 0 := by
  have hintX : Integrable X P := hX.hasGaussianLaw.integrable
  have hint_in : Integrable (fun ω ↦ inner ℝ w (X ω)) P :=
    (innerSL ℝ w).integrable_comp hintX
  have hint_eq : ∫ ω, inner ℝ w (X ω) ∂P = inner ℝ w m := by
    have h1 := (innerSL ℝ w).integral_comp_comm hintX
    simpa [hX.integral_eq] using h1
  rw [integral_sub hint_in (integrable_const c), integral_const, probReal_univ, one_smul, hint_eq]

private lemma hasLaw_inner_sub_of_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.multivariateGaussian m V) P)
    (hV : V.PosSemidef) (w : EuclideanSpace ℝ (Fin d)) {c : ℝ}
    (hc : inner ℝ w m - c = 0) :
    ProbabilityTheory.HasLaw (fun ω ↦ inner ℝ w (X ω) - c)
      (ProbabilityTheory.gaussianReal 0 (w.ofLp ⬝ᵥ V *ᵥ w.ofLp).toNNReal) P := by
  have hG : ProbabilityTheory.HasGaussianLaw (fun ω ↦ inner ℝ w (X ω)) P :=
    hX.hasGaussianLaw.map_fun (innerSL ℝ w)
  have hintX : Integrable X P := hX.hasGaussianLaw.integrable
  have hmean : P[fun ω ↦ inner ℝ w (X ω)] = inner ℝ w m := by
    have h1 := (innerSL ℝ w).integral_comp_comm hintX
    simpa [hX.integral_eq] using h1
  have hvar : Var[fun ω ↦ inner ℝ w (X ω); P] = w.ofLp ⬝ᵥ V *ᵥ w.ofLp := by
    rw [← covariance_self hG.aemeasurable]
    have hcov := hX.covariance_fun_comp
      (innerSL ℝ w).continuous.aemeasurable (innerSL ℝ w).continuous.aemeasurable
    change cov[fun ω ↦ (innerSL ℝ w) (X ω), fun ω ↦ (innerSL ℝ w) (X ω); P] = _
    have hfun : (⇑(innerSL ℝ w) : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ ⟪w, x⟫ := by
      ext x; simp
    rw [hcov, hfun, ← covarianceBilin_apply_eq_cov, covarianceBilin_multivariateGaussian hV]
    exact IsGaussian.memLp_two_id
  have hlaw1 :
      ProbabilityTheory.HasLaw (fun ω ↦ inner ℝ w (X ω))
        (ProbabilityTheory.gaussianReal (inner ℝ w m) (w.ofLp ⬝ᵥ V *ᵥ w.ofLp).toNNReal) P := by
    refine ⟨hG.aemeasurable, ?_⟩
    rw [hG.map_eq_gaussianReal, hmean, hvar]
  refine ⟨hG.aemeasurable.sub aemeasurable_const, ?_⟩
  have hm : Measurable (fun t : ℝ ↦ t - c) := by fun_prop
  have hcomp :
      (fun ω ↦ inner ℝ w (X ω) - c) = (fun t : ℝ ↦ t - c) ∘ (fun ω ↦ inner ℝ w (X ω)) :=
    rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hG.aemeasurable,
    hlaw1.map_eq, gaussianReal_map_sub_const, hc]

private lemma half_add_mem_Ioo_half_one {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (β + 1) / 2 ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
  ⟨by linarith [hβ.1], by linarith [hβ.2]⟩

private lemma half_add_mem_Ioo_zero_one {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (β + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hβ.1], by linarith [hβ.2]⟩

private lemma p1_single_iff_socp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.multivariateGaussian m V) P)
    (hV : V.PosSemidef) {α β : ℝ} (hα : 0 ≤ α) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (w : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    (β ≤ P.real {ω | |inner ℝ w (X ω) - c| ≤ α} ∧ ∫ ω, (inner ℝ w (X ω) - c) ∂P = 0) ↔
      (stdNormalQuantile ((β + 1) / 2) * Real.sqrt (w.ofLp ⬝ᵥ V *ᵥ w.ofLp) ≤ α ∧
        inner ℝ w m - c = 0) := by
  rw [integral_inner_sub_eq_iff hX w c]
  refine and_congr_left fun hc ↦ ?_
  have hlaw := hasLaw_inner_sub_of_eq hX hV w hc
  have hmeas : MeasurableSet {t : ℝ | |t| ≤ α} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  rw [hlaw.measureReal_eq hmeas]
  set q : ℝ := w.ofLp ⬝ᵥ V *ᵥ w.ofLp
  have hq_nonneg : 0 ≤ q := hV.dotProduct_mulVec_nonneg w.ofLp
  rcases eq_or_lt_of_le hq_nonneg with hq0 | hq_pos
  · have hq0' : q = 0 := hq0.symm
    have hdirac : (ProbabilityTheory.gaussianReal 0 q.toNNReal).real {t : ℝ | |t| ≤ α} = 1 := by
      rw [hq0', Real.toNNReal_zero, ProbabilityTheory.gaussianReal_zero_var,
        Measure.real, Measure.dirac_apply' _ hmeas, Set.indicator_of_mem (by simp [hα]),
        Pi.one_apply, ENNReal.toReal_one]
    rw [hdirac, hq0', Real.sqrt_zero, mul_zero]
    exact ⟨fun _ ↦ hα, fun _ ↦ hβ.2.le⟩
  · have hv : q.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hq_pos).ne'
    have hcoe : ((q.toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal q hq_nonneg
    have hset : {t : ℝ | |t| ≤ α} = Set.Icc (-α) α := by
      ext t
      simp [abs_le]
    rw [hset, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hv
      (neg_le_self hα) Set.Ioo_subset_Icc_self Subset.rfl, hcoe]
    simp only [sub_zero, neg_div]
    change β ≤ stdNormalCdf (α / Real.sqrt q) - stdNormalCdf (-(α / Real.sqrt q)) ↔ _
    rw [stdNormalCdf_neg]
    have hiff : β ≤ stdNormalCdf (α / Real.sqrt q) - (1 - stdNormalCdf (α / Real.sqrt q)) ↔
        (β + 1) / 2 ≤ stdNormalCdf (α / Real.sqrt q) := by
      constructor <;> intro h <;> linarith
    rw [hiff, ← stdNormalQuantile_le_iff (half_add_mem_Ioo_zero_one hβ),
      le_div_iff₀ (Real.sqrt_pos.mpr hq_pos)]

/-- Unconditional deterministic equivalence between $(P_1)$ and the cleared-denominator SOCP
formulation for Gaussian covariates with positive-semidefinite covariance matrices. Holds for all
$(w, \varepsilon)$, including $w = 0$ and singular covariance matrices. -/
theorem mem_feasibleSetP1_iff_mem_feasibleSetSOCP
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N d : ℕ} {xBar : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {V : Fin N → Matrix (Fin d) (Fin d) ℝ} {m : Fin N → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i, ProbabilityTheory.HasLaw (xBar i)
      (ProbabilityTheory.multivariateGaussian (m i) (V i)) P)
    (hV : ∀ i, (V i).PosSemidef)
    {α β : Fin N → ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, β i ∈ Set.Ioo (0 : ℝ) 1)
    (w : EuclideanSpace ℝ (Fin d)) (ε : Fin N → ℝ) :
    (w, ε) ∈ feasibleSetP1 P xBar α β ↔ (w, ε) ∈ feasibleSetSOCP V m α β :=
  forall_congr' fun i ↦ p1_single_iff_socp (hX i) (hV i) (hα i) (hβ i) w (ε i)

/-- Equivalence between $(P_3)$ and the cleared-denominator SOCP formulation on the positive
quadratic-form locus $w^T V_i w > 0$. -/
theorem mem_feasibleSetP3_iff_mem_feasibleSetSOCP_of_pos
    {N d : ℕ} {V : Fin N → Matrix (Fin d) (Fin d) ℝ}
    (m : Fin N → EuclideanSpace ℝ (Fin d))
    (α : Fin N → ℝ) {β : Fin N → ℝ} (hβ : ∀ i, β i ∈ Set.Ioo (0 : ℝ) 1)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ∀ i, 0 < w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp)
    (ε : Fin N → ℝ) :
    (w, ε) ∈ feasibleSetP3 V m α β ↔ (w, ε) ∈ feasibleSetSOCP V m α β := by
  dsimp only [feasibleSetP3, feasibleSetSOCP, Set.mem_ofPred_eq]
  refine forall_congr' fun i ↦ ?_
  have hσ : 0 < Real.sqrt (w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp) := Real.sqrt_pos.mpr (hw i)
  have h1m : (1 - β i) / 2 = 1 - (β i + 1) / 2 := by ring
  rw [h1m, stdNormalQuantile_one_sub (half_add_mem_Ioo_zero_one (hβ i)), neg_div, sub_neg_eq_add,
    sub_nonpos, le_div_iff₀ hσ]
  constructor
  · rintro ⟨h1, _, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    have hq : stdNormalQuantile ((β i + 1) / 2) ≤
        α i / Real.sqrt (w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp) :=
      (le_div_iff₀ hσ).mpr h1
    have hneg : (-α i) / Real.sqrt (w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp) =
        -(α i / Real.sqrt (w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp)) := by ring
    exact ⟨h1, by linarith, h3⟩

/-- Equivalence between $(P_2)$ and $(P_3)$ on the positive quadratic-form locus $w^T V_i w > 0$. -/
theorem mem_feasibleSetP2_iff_mem_feasibleSetP3_of_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N d : ℕ} {xBar : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {V : Fin N → Matrix (Fin d) (Fin d) ℝ} {m : Fin N → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i, ProbabilityTheory.HasLaw (xBar i)
      (ProbabilityTheory.multivariateGaussian (m i) (V i)) P)
    (hV : ∀ i, (V i).PosSemidef)
    (α : Fin N → ℝ) {β : Fin N → ℝ} (hβ : ∀ i, β i ∈ Set.Ioo (0 : ℝ) 1)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ∀ i, 0 < w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp)
    (ε : Fin N → ℝ) :
    (w, ε) ∈ feasibleSetP2 P xBar α β ↔ (w, ε) ∈ feasibleSetP3 V m α β := by
  dsimp only [feasibleSetP2, feasibleSetP3, Set.mem_ofPred_eq]
  refine forall_congr' fun i ↦ ?_
  rw [integral_inner_sub_eq_iff (hX i) w (ε i)]
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩
    have hlaw := hasLaw_inner_sub_of_eq (hX i) (hV i) w h3
    have hv : (w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (hw i)).ne'
    have hcoe : (((w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp).toNNReal : ℝ≥0) : ℝ) =
        w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp := Real.coe_toNNReal _ (hw i).le
    rw [hlaw.measureReal_eq (measurableSet_Iic (a := α i))] at h1
    rw [hlaw.measureReal_eq (measurableSet_Iic (a := -α i))] at h2
    change (β i + 1) / 2 ≤
      (ProbabilityTheory.gaussianReal 0 (w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp).toNNReal).real
        (Set.Iic (α i)) at h1
    change (ProbabilityTheory.gaussianReal 0 (w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp).toNNReal).real
      (Set.Iic (-α i)) ≤ (1 - β i) / 2 at h2
    rw [← ProbabilityTheory.cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv, hcoe, sub_zero] at h1 h2
    have h1' : (β i + 1) / 2 ≤ stdNormalCdf (α i / Real.sqrt (w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp)) := h1
    have h2' : stdNormalCdf ((-α i) / Real.sqrt (w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp)) ≤ (1 - β i) / 2 := h2
    have h1m : (1 - β i) / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [(hβ i).2], by linarith [(hβ i).1]⟩
    rw [← stdNormalQuantile_le_iff (half_add_mem_Ioo_zero_one (hβ i))] at h1'
    rw [← le_stdNormalQuantile_iff h1m] at h2'
    exact ⟨sub_nonpos.mpr h1', sub_nonpos.mpr h2', h3⟩
  · rintro ⟨h1, h2, h3⟩
    have hlaw := hasLaw_inner_sub_of_eq (hX i) (hV i) w h3
    have hv : (w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (hw i)).ne'
    have hcoe : (((w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp).toNNReal : ℝ≥0) : ℝ) =
        w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp := Real.coe_toNNReal _ (hw i).le
    rw [hlaw.measureReal_eq (measurableSet_Iic (a := α i)),
      hlaw.measureReal_eq (measurableSet_Iic (a := -α i))]
    change (β i + 1) / 2 ≤
      (ProbabilityTheory.gaussianReal 0 (w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp).toNNReal).real
        (Set.Iic (α i)) ∧
      (ProbabilityTheory.gaussianReal 0 (w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp).toNNReal).real
        (Set.Iic (-α i)) ≤ (1 - β i) / 2 ∧
      inner ℝ w (m i) - ε i = 0
    rw [← ProbabilityTheory.cdf_eq_real, ← ProbabilityTheory.cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv, hcoe, sub_zero, sub_zero]
    have h1m : (1 - β i) / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [(hβ i).2], by linarith [(hβ i).1]⟩
    exact ⟨(stdNormalQuantile_le_iff (half_add_mem_Ioo_zero_one (hβ i))).mp (sub_nonpos.mp h1),
      (le_stdNormalQuantile_iff h1m).mp (sub_nonpos.mp h2), h3⟩

/-- Equivalence between $(P_1)$ and $(P_3)$ on the positive quadratic-form locus $w^T V_i w > 0$. -/
theorem mem_feasibleSetP1_iff_mem_feasibleSetP3_of_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N d : ℕ} {xBar : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {V : Fin N → Matrix (Fin d) (Fin d) ℝ} {m : Fin N → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i, ProbabilityTheory.HasLaw (xBar i)
      (ProbabilityTheory.multivariateGaussian (m i) (V i)) P)
    (hV : ∀ i, (V i).PosSemidef)
    {α β : Fin N → ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, β i ∈ Set.Ioo (0 : ℝ) 1)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ∀ i, 0 < w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp)
    (ε : Fin N → ℝ) :
    (w, ε) ∈ feasibleSetP1 P xBar α β ↔ (w, ε) ∈ feasibleSetP3 V m α β :=
  (mem_feasibleSetP1_iff_mem_feasibleSetSOCP hX hV hα hβ w ε).trans
    (mem_feasibleSetP3_iff_mem_feasibleSetSOCP_of_pos m α hβ hw ε).symm

/-- Equivalence between $(P_1)$ and $(P_2)$ on the positive quadratic-form locus $w^T V_i w > 0$. -/
theorem mem_feasibleSetP1_iff_mem_feasibleSetP2_of_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N d : ℕ} {xBar : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {V : Fin N → Matrix (Fin d) (Fin d) ℝ} {m : Fin N → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i, ProbabilityTheory.HasLaw (xBar i)
      (ProbabilityTheory.multivariateGaussian (m i) (V i)) P)
    (hV : ∀ i, (V i).PosSemidef)
    {α β : Fin N → ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, β i ∈ Set.Ioo (0 : ℝ) 1)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ∀ i, 0 < w.ofLp ⬝ᵥ (V i) *ᵥ w.ofLp)
    (ε : Fin N → ℝ) :
    (w, ε) ∈ feasibleSetP1 P xBar α β ↔ (w, ε) ∈ feasibleSetP2 P xBar α β :=
  (mem_feasibleSetP1_iff_mem_feasibleSetP3_of_pos hX hV hα hβ hw ε).trans
    (mem_feasibleSetP2_iff_mem_feasibleSetP3_of_pos hX hV α hβ hw ε).symm

end GaussianEquivalences

end FormulationsP1ToP3

/-! ### Block-Vector Formulation $(P_4)$ -/

section FormulationP4

/-- Split a joint decision vector $Z = (w, \varepsilon) \in \mathbb{R}^{d + N}$ into its weight
component $w \in \mathbb{R}^d$ and auxiliary predictor vector $\varepsilon \in \mathbb{R}^N$. -/
def splitZ {d N : ℕ} (Z : EuclideanSpace ℝ (Fin (d + N))) :
    EuclideanSpace ℝ (Fin d) × (Fin N → ℝ) :=
  (WithLp.toLp 2 (fun j : Fin d ↦ Z.ofLp (finSumFinEquiv (Sum.inl j))),
    fun i : Fin N ↦ Z.ofLp (finSumFinEquiv (Sum.inr i)))

/-- Join a weight vector $w \in \mathbb{R}^d$ and auxiliary predictor vector
$\varepsilon \in \mathbb{R}^N$ into a single block vector $Z \in \mathbb{R}^{d + N}$. -/
def joinZ {d N : ℕ} (w : EuclideanSpace ℝ (Fin d)) (ε : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin (d + N)) :=
  WithLp.toLp 2 (fun k : Fin (d + N) ↦ Sum.elim w.ofLp ε (finSumFinEquiv.symm k))

/-- Splitting a joined block vector recovers $(w, \varepsilon)$. -/
@[simp]
theorem splitZ_joinZ {d N : ℕ} (w : EuclideanSpace ℝ (Fin d)) (ε : Fin N → ℝ) :
    splitZ (joinZ w ε) = (w, ε) := by
  refine Prod.ext (PiLp.ext fun j ↦ ?_) (funext fun i ↦ ?_)
  · simp [splitZ, joinZ]
  · simp [splitZ, joinZ]

/-- Joining the components of a split block vector recovers $Z$. -/
@[simp]
theorem joinZ_splitZ {d N : ℕ} (Z : EuclideanSpace ℝ (Fin (d + N))) :
    joinZ (splitZ Z).1 (splitZ Z).2 = Z := by
  refine PiLp.ext fun k ↦ ?_
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  cases s <;> simp [splitZ, joinZ]

/-- Splitting the zero block vector yields $(0, 0)$. -/
@[simp]
theorem splitZ_zero {d N : ℕ} :
    splitZ (0 : EuclideanSpace ℝ (Fin (d + N))) = (0, 0) := by
  refine Prod.ext (PiLp.ext fun j ↦ ?_) (funext fun i ↦ ?_) <;> simp [splitZ]

/-- Joining zero components yields the zero block vector. -/
@[simp]
theorem joinZ_zero {d N : ℕ} :
    joinZ (0 : EuclideanSpace ℝ (Fin d)) (0 : Fin N → ℝ) = 0 := by
  refine PiLp.ext fun k ↦ ?_
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  cases s <;> simp [joinZ]

/-- A joined block vector vanishes if and only if both components vanish. -/
@[simp]
theorem joinZ_eq_zero_iff {d N : ℕ} (w : EuclideanSpace ℝ (Fin d)) (ε : Fin N → ℝ) :
    joinZ w ε = 0 ↔ w = 0 ∧ ε = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hw, hε⟩ ↦ by rw [hw, hε, joinZ_zero]⟩
  have h' := congrArg splitZ h
  rw [splitZ_joinZ, splitZ_zero] at h'
  exact Prod.mk.inj h'

/-- A block vector vanishes if and only if its split pair vanishes. -/
@[simp]
theorem splitZ_eq_zero_iff {d N : ℕ} (Z : EuclideanSpace ℝ (Fin (d + N))) :
    splitZ Z = 0 ↔ Z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← joinZ_splitZ Z, h]
  exact joinZ_zero

/-- Inner product of two joined block vectors decomposes into the weight inner product plus the
auxiliary dot product. -/
theorem inner_joinZ {d N : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin d)) (ε₁ ε₂ : Fin N → ℝ) :
    inner ℝ (joinZ w₁ ε₁) (joinZ w₂ ε₂) = inner ℝ w₁ w₂ + ∑ i : Fin N, ε₁ i * ε₂ i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp [joinZ, mul_comm]

/-- Augmented $(d + N) \times (d + N)$ block covariance matrix with top-left block $V$ and zero
off-diagonal and bottom-right blocks. -/
def augCovMatrix {d : ℕ} (N : ℕ) (V : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d + N)) (Fin (d + N)) ℝ :=
  (Matrix.fromBlocks V 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional unfolding of `augCovMatrix`. -/
theorem augCovMatrix_def {d : ℕ} (N : ℕ) (V : Matrix (Fin d) (Fin d) ℝ) :
    augCovMatrix N V =
      (Matrix.fromBlocks V 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
  rfl

/-- Top-left block entry of `augCovMatrix N V`. -/
@[simp]
theorem augCovMatrix_apply_inl_inl {d N : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (j₁ j₂ : Fin d) :
    augCovMatrix N V (Fin.castAdd N j₁) (Fin.castAdd N j₂) = V j₁ j₂ := by
  rw [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_left]
  simp [augCovMatrix]

/-- Top-right block entry of `augCovMatrix N V`. -/
@[simp]
theorem augCovMatrix_apply_inl_inr {d N : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (j : Fin d)
    (i : Fin N) :
    augCovMatrix N V (Fin.castAdd N j) (Fin.natAdd d i) = 0 := by
  rw [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
  simp [augCovMatrix]

/-- Bottom-left block entry of `augCovMatrix N V`. -/
@[simp]
theorem augCovMatrix_apply_inr_inl {d N : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (i : Fin N)
    (j : Fin d) :
    augCovMatrix N V (Fin.natAdd d i) (Fin.castAdd N j) = 0 := by
  rw [← finSumFinEquiv_apply_right, ← finSumFinEquiv_apply_left]
  simp [augCovMatrix]

/-- Bottom-right block entry of `augCovMatrix N V`. -/
@[simp]
theorem augCovMatrix_apply_inr_inr {d N : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (i₁ i₂ : Fin N) :
    augCovMatrix N V (Fin.natAdd d i₁) (Fin.natAdd d i₂) = 0 := by
  rw [← finSumFinEquiv_apply_right, ← finSumFinEquiv_apply_right]
  simp [augCovMatrix]

/-- The quadratic form of `augCovMatrix N V` on a block vector $Z = (w, \varepsilon)$ reduces to
$w^T V w$. -/
theorem quadForm_augCovMatrix {d N : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (Z : EuclideanSpace ℝ (Fin (d + N))) :
    Z.ofLp ⬝ᵥ (augCovMatrix N V) *ᵥ Z.ofLp = (splitZ Z).1.ofLp ⬝ᵥ V *ᵥ (splitZ Z).1.ofLp := by
  classical
  simp only [dotProduct, Matrix.mulVec, augCovMatrix, Matrix.submatrix_apply, splitZ]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply]
  have h1 :
      ∑ j : Fin d, Z.ofLp (finSumFinEquiv (Sum.inl j)) *
        ∑ k : Fin (d + N),
          Matrix.fromBlocks V (0 : Matrix (Fin d) (Fin N) ℝ)
            (0 : Matrix (Fin N) (Fin d) ℝ) (0 : Matrix (Fin N) (Fin N) ℝ) (Sum.inl j)
            (finSumFinEquiv.symm k) * Z.ofLp k =
      ∑ j : Fin d, Z.ofLp (finSumFinEquiv (Sum.inl j)) *
        ∑ j' : Fin d, V j j' * Z.ofLp (finSumFinEquiv (Sum.inl j')) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp
  have h2 :
      ∑ i : Fin N, Z.ofLp (finSumFinEquiv (Sum.inr i)) *
        ∑ k : Fin (d + N),
          Matrix.fromBlocks V (0 : Matrix (Fin d) (Fin N) ℝ)
            (0 : Matrix (Fin N) (Fin d) ℝ) (0 : Matrix (Fin N) (Fin N) ℝ) (Sum.inr i)
            (finSumFinEquiv.symm k) * Z.ofLp k = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hinner :
        ∑ k : Fin (d + N),
          Matrix.fromBlocks V (0 : Matrix (Fin d) (Fin N) ℝ)
            (0 : Matrix (Fin N) (Fin d) ℝ) (0 : Matrix (Fin N) (Fin N) ℝ) (Sum.inr i)
            (finSumFinEquiv.symm k) * Z.ofLp k = 0 := by
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp
    rw [hinner, mul_zero]
  rw [h1, h2, add_zero]

/-- Positive semidefiniteness of `V` lifts to `augCovMatrix N V`. -/
theorem posSemidef_augCovMatrix {d N : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef) :
    (augCovMatrix N V).PosSemidef := by
  rw [augCovMatrix_def, Matrix.posSemidef_submatrix_equiv finSumFinEquiv.symm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose, hV.1.isSymm]
    simp [Matrix.transpose_zero]
  · let Z : EuclideanSpace ℝ (Fin (d + N)) := WithLp.toLp 2 (u ∘ finSumFinEquiv.symm)
    have hZ : Z.ofLp ⬝ᵥ augCovMatrix N V *ᵥ Z.ofLp =
        (splitZ Z).1.ofLp ⬝ᵥ V *ᵥ (splitZ Z).1.ofLp :=
      quadForm_augCovMatrix V Z
    have hlhs : Z.ofLp ⬝ᵥ augCovMatrix N V *ᵥ Z.ofLp =
        star u ⬝ᵥ Matrix.fromBlocks V 0 0 0 *ᵥ u := by
      simp only [Z, dotProduct, Matrix.mulVec, augCovMatrix, Matrix.submatrix_apply, star_trivial]
      rw [← finSumFinEquiv.sum_comp]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      congr 1
      rw [← finSumFinEquiv.sum_comp]
      simp
    rw [← hlhs, hZ]
    simpa only [star_trivial] using hV.dotProduct_mulVec_nonneg (splitZ Z).1.ofLp

/-- Augmented linear constraint vector
$P_i = [m_i, 0, \dots, -1_{d+i}, \dots, 0] \in \mathbb{R}^{d + N}$
representing the mean-consistency constraint $\langle m_i, w \rangle - \varepsilon_i = 0$. -/
def augCoeffVec {d N : ℕ} (m : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin (d + N)) :=
  joinZ (m i) (Pi.single i (-1 : ℝ))

/-- Definitional unfolding of `augCoeffVec`. -/
theorem augCoeffVec_def {d N : ℕ} (m : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    augCoeffVec m i = joinZ (m i) (Pi.single i (-1 : ℝ)) :=
  rfl

/-- First $d$ coordinates of `augCoeffVec m i` equal $m_i$. -/
@[simp]
theorem augCoeffVec_apply_inl {d N : ℕ} (m : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (j : Fin d) :
    (augCoeffVec m i).ofLp (Fin.castAdd N j) = (m i).ofLp j := by
  rw [← finSumFinEquiv_apply_left]
  simp [augCoeffVec, joinZ]

/-- Last $N$ coordinates of `augCoeffVec m i` equal $-1$ at $i$ and $0$ elsewhere. -/
@[simp]
theorem augCoeffVec_apply_inr {d N : ℕ} (m : Fin N → EuclideanSpace ℝ (Fin d))
    (i k : Fin N) :
    (augCoeffVec m i).ofLp (Fin.natAdd d k) = if k = i then -1 else 0 := by
  rw [← finSumFinEquiv_apply_right]
  simp [augCoeffVec, joinZ, Pi.single_apply]

/-- Inner product with `augCoeffVec m i` evaluates to $\langle m_i, w \rangle - \varepsilon_i$. -/
theorem inner_augCoeffVec {d N : ℕ} (m : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N)
    (Z : EuclideanSpace ℝ (Fin (d + N))) :
    inner ℝ (augCoeffVec m i) Z = inner ℝ (m i) (splitZ Z).1 - (splitZ Z).2 i := by
  classical
  conv_lhs => rw [← joinZ_splitZ Z]
  rw [augCoeffVec_def, inner_joinZ, Finset.sum_eq_single i]
  · simp [sub_eq_add_neg]
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Objective function $J(Z) = -\sum_{i=1}^N \bigl(y_i Z_{d+i} - \log(e^{Z_{d+i}} + 1)\bigr)$ of
problem $(P_4)$. -/
noncomputable def objectiveP4 {N d : ℕ} (y : Fin N → ℝ) (Z : EuclideanSpace ℝ (Fin (d + N))) : ℝ :=
  -∑ i : Fin N, (y i * (splitZ Z).2 i - Real.log (Real.exp ((splitZ Z).2 i) + 1))

/-- Definitional unfolding of `objectiveP4`. -/
theorem objectiveP4_def {N d : ℕ} (y : Fin N → ℝ) (Z : EuclideanSpace ℝ (Fin (d + N))) :
    objectiveP4 y Z =
      -∑ i : Fin N, (y i * (splitZ Z).2 i - Real.log (Real.exp ((splitZ Z).2 i) + 1)) :=
  rfl

/-- `objectiveP4` coincides with `slrObjective` applied to the $\varepsilon$-block of $Z$. -/
theorem objectiveP4_eq_slrObjective {N d : ℕ} (y : Fin N → ℝ)
    (Z : EuclideanSpace ℝ (Fin (d + N))) :
    objectiveP4 y Z = slrObjective y (splitZ Z).2 :=
  rfl

/-- Evaluating `objectiveP4` on `joinZ w ε` recovers `slrObjective y ε`. -/
@[simp]
theorem objectiveP4_joinZ {N d : ℕ} (y : Fin N → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ε : Fin N → ℝ) :
    objectiveP4 y (joinZ w ε) = slrObjective y ε := by
  rw [objectiveP4_eq_slrObjective, splitZ_joinZ]

/-- `objectiveP4` equals the sum of `PaperLib.ProbabilityTheory.bernoulliNLL` terms in the
$\varepsilon$-coordinates. -/
theorem objectiveP4_eq_sum_bernoulliNLL {N d : ℕ} (y : Fin N → ℝ)
    (Z : EuclideanSpace ℝ (Fin (d + N))) :
    objectiveP4 y Z = ∑ i : Fin N, PaperLib.ProbabilityTheory.bernoulliNLL (y i) ((splitZ Z).2 i) :=
  slrObjective_eq_sum_bernoulliNLL y (splitZ Z).2

/-- First divided-form constraint function $G_i^{(1)}(Z)$ of problem $(P_4)$. -/
noncomputable def constraintG1 {d N : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (α β : Fin N → ℝ) (i : Fin N) (Z : EuclideanSpace ℝ (Fin (d + N))) : ℝ :=
  stdNormalQuantile ((1 + β i) / 2) -
    α i / Real.sqrt (Z.ofLp ⬝ᵥ augCovMatrix N (V i) *ᵥ Z.ofLp)

/-- Definitional unfolding of `constraintG1`. -/
theorem constraintG1_def {d N : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (α β : Fin N → ℝ) (i : Fin N) (Z : EuclideanSpace ℝ (Fin (d + N))) :
    constraintG1 V α β i Z =
      stdNormalQuantile ((1 + β i) / 2) -
        α i / Real.sqrt (Z.ofLp ⬝ᵥ augCovMatrix N (V i) *ᵥ Z.ofLp) :=
  rfl

/-- Second divided-form constraint function $G_i^{(2)}(Z)$ of problem $(P_4)$. -/
noncomputable def constraintG2 {d N : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (α β : Fin N → ℝ) (i : Fin N) (Z : EuclideanSpace ℝ (Fin (d + N))) : ℝ :=
  (-α i) / Real.sqrt (Z.ofLp ⬝ᵥ augCovMatrix N (V i) *ᵥ Z.ofLp) -
    stdNormalQuantile ((1 - β i) / 2)

/-- Definitional unfolding of `constraintG2`. -/
theorem constraintG2_def {d N : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (α β : Fin N → ℝ) (i : Fin N) (Z : EuclideanSpace ℝ (Fin (d + N))) :
    constraintG2 V α β i Z =
      (-α i) / Real.sqrt (Z.ofLp ⬝ᵥ augCovMatrix N (V i) *ᵥ Z.ofLp) -
        stdNormalQuantile ((1 - β i) / 2) :=
  rfl

/-- Third constraint function $G_i^{(3)}(Z) = \langle P_i, Z \rangle$ of problem $(P_4)$. -/
noncomputable def constraintG3 {d N : ℕ} (m : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (Z : EuclideanSpace ℝ (Fin (d + N))) : ℝ :=
  inner ℝ (augCoeffVec m i) Z

/-- Definitional unfolding of `constraintG3`. -/
theorem constraintG3_def {d N : ℕ} (m : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (Z : EuclideanSpace ℝ (Fin (d + N))) :
    constraintG3 m i Z = inner ℝ (augCoeffVec m i) Z :=
  rfl

/-- Fourth constraint function $G_i^{(4)}(Z) = -\langle P_i, Z \rangle$ of problem $(P_4)$. -/
noncomputable def constraintG4 {d N : ℕ} (m : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (Z : EuclideanSpace ℝ (Fin (d + N))) : ℝ :=
  -inner ℝ (augCoeffVec m i) Z

/-- Definitional unfolding of `constraintG4`. -/
theorem constraintG4_def {d N : ℕ} (m : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (Z : EuclideanSpace ℝ (Fin (d + N))) :
    constraintG4 m i Z = -inner ℝ (augCoeffVec m i) Z :=
  rfl

/-- Raw feasible region of problem $(P_4)$, consisting of nonzero block vectors $Z \neq 0$
satisfying $G_i^{(k)}(Z) \le 0$ for $k = 1, 2, 3, 4$ and all $i$. -/
noncomputable def feasibleSetP4 {d N : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + N))) :=
  {Z | Z ≠ 0 ∧ ∀ i : Fin N,
    constraintG1 V α β i Z ≤ 0 ∧
    constraintG2 V α β i Z ≤ 0 ∧
    constraintG3 m i Z ≤ 0 ∧
    constraintG4 m i Z ≤ 0}

/-- Membership characterization for `feasibleSetP4`. -/
theorem mem_feasibleSetP4_iff {d N : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ)
    (Z : EuclideanSpace ℝ (Fin (d + N))) :
    Z ∈ feasibleSetP4 V m α β ↔
      Z ≠ 0 ∧ ∀ i : Fin N,
        constraintG1 V α β i Z ≤ 0 ∧
        constraintG2 V α β i Z ≤ 0 ∧
        constraintG3 m i Z ≤ 0 ∧
        constraintG4 m i Z ≤ 0 :=
  Iff.rfl

/-- Equivalence between `feasibleSetP4` and `feasibleSetP3` under coordinate splitting. -/
theorem mem_feasibleSetP4_iff_splitZ {d N : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ)
    (Z : EuclideanSpace ℝ (Fin (d + N))) :
    Z ∈ feasibleSetP4 V m α β ↔ Z ≠ 0 ∧ splitZ Z ∈ feasibleSetP3 V m α β := by
  rw [mem_feasibleSetP4_iff, mem_feasibleSetP3_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [constraintG1_def, constraintG2_def, constraintG3_def, constraintG4_def,
    quadForm_augCovMatrix (V i) Z, inner_augCoeffVec, add_comm 1 (β i),
    real_inner_comm (m i) (splitZ Z).1]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨h3, h4⟩
    linarith
  · intro h
    exact ⟨le_of_eq h, by linarith⟩

/-- Membership of `joinZ w ε` in `feasibleSetP4` in terms of `feasibleSetP3`. -/
theorem joinZ_mem_feasibleSetP4_iff {d N : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ε : Fin N → ℝ) :
    joinZ w ε ∈ feasibleSetP4 V m α β ↔
      (w ≠ 0 ∨ ε ≠ 0) ∧ (w, ε) ∈ feasibleSetP3 V m α β := by
  rw [mem_feasibleSetP4_iff_splitZ, splitZ_joinZ, ne_eq, joinZ_eq_zero_iff, not_and_or]

/-- Cleared-denominator second-order cone feasible set in block-vector coordinates
$Z \in \mathbb{R}^{d + N}$ (retaining the origin $Z = 0$ and avoiding division by zero). -/
noncomputable def feasibleSetSOCP_p4 {d N : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + N))) :=
  {Z | ∀ i : Fin N,
    stdNormalQuantile ((β i + 1) / 2) *
      Real.sqrt (Z.ofLp ⬝ᵥ augCovMatrix N (V i) *ᵥ Z.ofLp) ≤ α i ∧
    inner ℝ (augCoeffVec m i) Z = 0}

/-- Membership characterization for `feasibleSetSOCP_p4`. -/
theorem mem_feasibleSetSOCP_p4_iff {d N : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ)
    (Z : EuclideanSpace ℝ (Fin (d + N))) :
    Z ∈ feasibleSetSOCP_p4 V m α β ↔
      ∀ i : Fin N,
        stdNormalQuantile ((β i + 1) / 2) *
          Real.sqrt (Z.ofLp ⬝ᵥ augCovMatrix N (V i) *ᵥ Z.ofLp) ≤ α i ∧
        inner ℝ (augCoeffVec m i) Z = 0 :=
  Iff.rfl

/-- Exact equivalence between `feasibleSetSOCP_p4` and `feasibleSetSOCP` under `splitZ`. -/
theorem mem_feasibleSetSOCP_p4_iff_splitZ {d N : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ)
    (Z : EuclideanSpace ℝ (Fin (d + N))) :
    Z ∈ feasibleSetSOCP_p4 V m α β ↔ splitZ Z ∈ feasibleSetSOCP V m α β := by
  rw [mem_feasibleSetSOCP_p4_iff, mem_feasibleSetSOCP_iff]
  refine forall_congr' fun i ↦ ?_
  rw [quadForm_augCovMatrix (V i) Z, inner_augCoeffVec, real_inner_comm (m i) (splitZ Z).1]

/-- Membership of `joinZ w ε` in `feasibleSetSOCP_p4` in terms of `feasibleSetSOCP`. -/
@[simp]
theorem joinZ_mem_feasibleSetSOCP_p4_iff {d N : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α β : Fin N → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ε : Fin N → ℝ) :
    joinZ w ε ∈ feasibleSetSOCP_p4 V m α β ↔ (w, ε) ∈ feasibleSetSOCP V m α β := by
  rw [mem_feasibleSetSOCP_p4_iff_splitZ, splitZ_joinZ]

/-- Whenever `0 < N` and all augmented quadratic forms are strictly positive at $Z$,
`feasibleSetP4` and `feasibleSetSOCP_p4` coincide at $Z$. -/
theorem mem_feasibleSetP4_iff_mem_feasibleSetSOCP_p4_of_pos {d N : ℕ} (hN : 0 < N)
    {V : Fin N → Matrix (Fin d) (Fin d) ℝ}
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α : Fin N → ℝ)
    {β : Fin N → ℝ} (hβ : ∀ i, β i ∈ Set.Ioo (0 : ℝ) 1)
    {Z : EuclideanSpace ℝ (Fin (d + N))}
    (hZ : ∀ i : Fin N, 0 < Z.ofLp ⬝ᵥ augCovMatrix N (V i) *ᵥ Z.ofLp) :
    Z ∈ feasibleSetP4 V m α β ↔ Z ∈ feasibleSetSOCP_p4 V m α β := by
  have hne : Z ≠ 0 := by
    intro h0
    have hi := hZ ⟨0, hN⟩
    simp [h0] at hi
  have hw : ∀ i : Fin N, 0 < (splitZ Z).1.ofLp ⬝ᵥ V i *ᵥ (splitZ Z).1.ofLp := by
    intro i
    simpa only [quadForm_augCovMatrix] using hZ i
  rw [mem_feasibleSetP4_iff_splitZ, mem_feasibleSetSOCP_p4_iff_splitZ,
    mem_feasibleSetP3_iff_mem_feasibleSetSOCP_of_pos m α hβ hw]
  exact and_iff_right hne

end FormulationP4

/-! ### Positive-Semidefinite Characterization of Covariance Matrices -/

section CovarianceCharacterization

/-- A real $d \times d$ matrix $V$ is the covariance matrix of some square-integrable probability
measure on `EuclideanSpace ℝ (Fin d)` if and only if $V$ is positive semidefinite. -/
theorem exists_probMeasure_covMatrix_eq_iff_posSemidef {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) :
    (∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ TauCeti.covMatrix μ = V) ↔ V.PosSemidef := by
  refine ⟨?_, fun hV ↦ ?_⟩
  · rintro ⟨μ, _, hmem, rfl⟩
    exact TauCeti.posSemidef_covMatrix μ hmem
  · exact ⟨ProbabilityTheory.multivariateGaussian 0 V, inferInstance,
      ProbabilityTheory.IsGaussian.memLp_two_id,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hV⟩

/-- A real $d \times d$ matrix $V$ is the covariance matrix of some square-integrable random
vector taking values in `EuclideanSpace ℝ (Fin d)` if and only if $V$ is positive semidefinite. -/
theorem exists_randomVec_covMatrix_eq_iff_posSemidef {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → EuclideanSpace ℝ (Fin d)), MemLp X 2 P ∧ TauCeti.covMatrix (P.map X) = V) ↔
      V.PosSemidef := by
  refine ⟨?_, fun hV ↦ ?_⟩
  · rintro ⟨Ω, _, P, hP, X, hX, rfl⟩
    have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
    have hmap : MemLp id 2 (P.map X) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hXm).2 hX
    exact TauCeti.posSemidef_covMatrix (P.map X) hmap
  · refine ⟨EuclideanSpace ℝ (Fin d), inferInstance, ProbabilityTheory.multivariateGaussian 0 V,
      inferInstance, id, ProbabilityTheory.IsGaussian.memLp_two_id, ?_⟩
    rw [Measure.map_id]
    exact TauCeti.Probability.covMatrix_multivariateGaussian 0 hV

end CovarianceCharacterization

/-! ### Convexity of the Cleared-Denominator SOCP and $(P_4)$ -/

section Convexity

/-- For any positive-semidefinite matrix $V$, the quadratic-form seminorm
$w \mapsto \sqrt{w^T V w}$ is globally convex on `EuclideanSpace ℝ (Fin d)`. -/
theorem seminorm_quadForm_convex {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef) :
    ConvexOn ℝ Set.univ
      (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (w.ofLp ⬝ᵥ V *ᵥ w.ofLp)) := by
  set S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt V
  have hSS : S * S = V := CFC.sqrt_mul_sqrt_self V hV.nonneg
  have hS_herm : S.IsHermitian := (CFC.sqrt_nonneg V).isSelfAdjoint
  have hS_symm : Sᵀ = S := by simpa [Matrix.IsHermitian] using hS_herm
  let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := S.toEuclideanLin
  have hnorm : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖T w‖ = Real.sqrt (w.ofLp ⬝ᵥ V *ᵥ w.ofLp) := by
    intro w
    rw [EuclideanSpace.norm_eq]
    congr 1
    have hsum : ∑ i : Fin d, ‖(T w) i‖ ^ 2 = (S *ᵥ w.ofLp) ⬝ᵥ (S *ᵥ w.ofLp) := by
      simp only [T, Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
        Real.norm_eq_abs, sq, abs_mul_abs_self, dotProduct]
    rw [hsum, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm,
      Matrix.mulVec_mulVec, hSS, dotProduct_comm]
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simp only [← hnorm, smul_eq_mul, map_add, map_smul]
  calc
    ‖a • T u + b • T v‖ ≤ ‖a • T u‖ + ‖b • T v‖ := norm_add_le _ _
    _ = a * ‖T u‖ + b * ‖T v‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Whenever $\alpha_i \ge 0$ for all $i$, the origin $0 \in \mathbb{R}^{d + N}$ belongs to
`feasibleSetSOCP_p4 V m α β`. -/
theorem zero_mem_feasibleSetSOCP_p4 {d N : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) {α : Fin N → ℝ} (hα : ∀ i, 0 ≤ α i)
    (β : Fin N → ℝ) :
    (0 : EuclideanSpace ℝ (Fin (d + N))) ∈ feasibleSetSOCP_p4 V m α β := by
  intro i
  simp [hα i]

/-- For positive-semidefinite covariance matrices $V_i$ and probability levels $\beta_i \in (0, 1)$,
the cleared-denominator SOCP feasible set `feasibleSetSOCP_p4 V m α β` is convex. -/
theorem convex_feasibleSetSOCP_p4 {d N : ℕ}
    {V : Fin N → Matrix (Fin d) (Fin d) ℝ} (hV : ∀ i, (V i).PosSemidef)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α : Fin N → ℝ)
    {β : Fin N → ℝ} (hβ : ∀ i, β i ∈ Set.Ioo (0 : ℝ) 1) :
    Convex ℝ (feasibleSetSOCP_p4 V m α β) := by
  intro Z₁ hZ₁ Z₂ hZ₂ a b ha hb hab i
  have hq_nonneg : 0 ≤ stdNormalQuantile ((β i + 1) / 2) :=
    (stdNormalQuantile_pos_of_mem_Ioo (half_add_mem_Ioo_half_one (hβ i))).le
  have hsemi :=
    (seminorm_quadForm_convex (posSemidef_augCovMatrix (hV i))).2
      (Set.mem_univ Z₁) (Set.mem_univ Z₂) ha hb hab
  simp only [smul_eq_mul] at hsemi
  refine ⟨?_, ?_⟩
  · calc
      stdNormalQuantile ((β i + 1) / 2) *
          Real.sqrt ((a • Z₁ + b • Z₂).ofLp ⬝ᵥ augCovMatrix N (V i) *ᵥ (a • Z₁ + b • Z₂).ofLp)
        ≤ stdNormalQuantile ((β i + 1) / 2) *
            (a * Real.sqrt (Z₁.ofLp ⬝ᵥ augCovMatrix N (V i) *ᵥ Z₁.ofLp) +
              b * Real.sqrt (Z₂.ofLp ⬝ᵥ augCovMatrix N (V i) *ᵥ Z₂.ofLp)) :=
          mul_le_mul_of_nonneg_left hsemi hq_nonneg
      _ = a * (stdNormalQuantile ((β i + 1) / 2) *
              Real.sqrt (Z₁.ofLp ⬝ᵥ augCovMatrix N (V i) *ᵥ Z₁.ofLp)) +
            b * (stdNormalQuantile ((β i + 1) / 2) *
              Real.sqrt (Z₂.ofLp ⬝ᵥ augCovMatrix N (V i) *ᵥ Z₂.ofLp)) := by ring
      _ ≤ a * α i + b * α i :=
          add_le_add (mul_le_mul_of_nonneg_left (hZ₁ i).1 ha)
            (mul_le_mul_of_nonneg_left (hZ₂ i).1 hb)
      _ = α i := by linear_combination α i * hab
  · rw [inner_add_right, inner_smul_right, inner_smul_right, (hZ₁ i).2, (hZ₂ i).2]
    ring

/-- On any convex set $C \subseteq \mathbb{R}^{d + N}$ where all augmented quadratic forms
$Z^T \mathrm{augCov}(V_i) Z$ are strictly positive (with $0 < N$), the intersection
$C \cap \mathrm{feasibleSetP4}$ equals $C \cap \mathrm{feasibleSetSOCP\_p4}$ and is convex. -/
theorem convex_feasibleSetP4_inter_of_pos {d N : ℕ} (hN : 0 < N)
    {V : Fin N → Matrix (Fin d) (Fin d) ℝ} (hV : ∀ i, (V i).PosSemidef)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α : Fin N → ℝ)
    {β : Fin N → ℝ} (hβ : ∀ i, β i ∈ Set.Ioo (0 : ℝ) 1)
    {C : Set (EuclideanSpace ℝ (Fin (d + N)))} (hC : Convex ℝ C)
    (hpos : ∀ Z ∈ C, ∀ i : Fin N, 0 < Z.ofLp ⬝ᵥ augCovMatrix N (V i) *ᵥ Z.ofLp) :
    C ∩ feasibleSetP4 V m α β = C ∩ feasibleSetSOCP_p4 V m α β ∧
      Convex ℝ (C ∩ feasibleSetP4 V m α β) := by
  have heq : C ∩ feasibleSetP4 V m α β = C ∩ feasibleSetSOCP_p4 V m α β := by
    ext Z
    simp only [Set.mem_inter_iff]
    refine and_congr_right fun hZC ↦ ?_
    exact mem_feasibleSetP4_iff_mem_feasibleSetSOCP_p4_of_pos hN m α hβ (hpos Z hZC)
  refine ⟨heq, ?_⟩
  rw [heq]
  exact hC.inter (convex_feasibleSetSOCP_p4 hV m α hβ)

/-- The block-vector objective `objectiveP4 y` is globally convex on
`EuclideanSpace ℝ (Fin (d + N))`. -/
theorem convexOn_univ_objectiveP4 {N : ℕ} (d : ℕ) (y : Fin N → ℝ) :
    ConvexOn ℝ Set.univ (objectiveP4 (d := d) y) := by
  have hsum :
      ConvexOn ℝ Set.univ
        (fun Z : EuclideanSpace ℝ (Fin (d + N)) ↦
          ∑ i : Fin N, PaperLib.ProbabilityTheory.bernoulliNLL (y i) ((splitZ Z).2 i)) := by
    suffices h : ∀ s : Finset (Fin N),
        ConvexOn ℝ Set.univ
          (fun Z : EuclideanSpace ℝ (Fin (d + N)) ↦
            ∑ i ∈ s, PaperLib.ProbabilityTheory.bernoulliNLL (y i) ((splitZ Z).2 i))
        from h Finset.univ
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      simpa only [Finset.sum_empty] using
        convexOn_const (0 : ℝ) (convex_univ (E := EuclideanSpace ℝ (Fin (d + N))))
    | insert i t hi ih =>
      have hterm :
          ConvexOn ℝ Set.univ
            (fun Z : EuclideanSpace ℝ (Fin (d + N)) ↦
              PaperLib.ProbabilityTheory.bernoulliNLL (y i) ((splitZ Z).2 i)) := by
        refine ⟨convex_univ, fun Z₁ _ Z₂ _ a b ha hb hab ↦ ?_⟩
        exact (PaperLib.ProbabilityTheory.convexOn_univ_bernoulliNLL (y i)).2
          (Set.mem_univ _) (Set.mem_univ _) ha hb hab
      have heq :
          (fun Z : EuclideanSpace ℝ (Fin (d + N)) ↦
              ∑ j ∈ insert i t,
                PaperLib.ProbabilityTheory.bernoulliNLL (y j) ((splitZ Z).2 j)) =
            (fun Z ↦ PaperLib.ProbabilityTheory.bernoulliNLL (y i) ((splitZ Z).2 i)) +
              fun Z ↦ ∑ j ∈ t,
                PaperLib.ProbabilityTheory.bernoulliNLL (y j) ((splitZ Z).2 j) := by
        ext Z
        simp [Finset.sum_insert hi]
      rw [heq]
      exact hterm.add ih
  have heq :
      objectiveP4 (d := d) y =
        fun Z ↦ ∑ i : Fin N, PaperLib.ProbabilityTheory.bernoulliNLL (y i) ((splitZ Z).2 i) :=
    funext (objectiveP4_eq_sum_bernoulliNLL y)
  rw [heq]
  exact hsum

/-- The block-vector objective `objectiveP4 y` is convex on the cleared-denominator SOCP
feasible set `feasibleSetSOCP_p4 V m α β`. -/
theorem convexOn_feasibleSetSOCP_p4_objectiveP4 {d N : ℕ}
    {V : Fin N → Matrix (Fin d) (Fin d) ℝ} (hV : ∀ i, (V i).PosSemidef)
    (m : Fin N → EuclideanSpace ℝ (Fin d)) (α : Fin N → ℝ)
    {β : Fin N → ℝ} (hβ : ∀ i, β i ∈ Set.Ioo (0 : ℝ) 1) (y : Fin N → ℝ) :
    ConvexOn ℝ (feasibleSetSOCP_p4 V m α β) (objectiveP4 y) :=
  (convexOn_univ_objectiveP4 d y).subset (Set.subset_univ _)
    (convex_feasibleSetSOCP_p4 hV m α hβ)

end Convexity

end Papers.arxiv_2401_08488
