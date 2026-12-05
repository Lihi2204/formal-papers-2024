# A Distributionally Robust Approach to Shannon Limits using the Wasserstein Distance

This directory contains a Lean 4 formalization of:

- **Authors**: Vikrant Malik, Taylan Kargin, Victoria Kostina, Babak Hassibi
- **Title**: *A Distributionally Robust Approach to Shannon Limits using the Wasserstein Distance*
- **Source**: `arXiv:2405.06528v1` (2024 IEEE International Symposium on Information Theory, ISIT)

This formalization establishes the sound single-letter theory of the paper under standard Lean axioms (`Theorem II.3`, `Lemma II.4`, `Lemma III.1`, `Lemma A.1`, `Lemma B.1`, `Lemma B.2`, scalar $d = 1$ compound rate-distortion and capacity formulas, and the dual formulations of `Lemma II.2` and `Theorem II.1`), and proves a **formal refutation** of the primal-dual minimax equality claimed in `Lemma II.2` and `Theorem II.1` for the primal (Sakrison) compound rate-distortion function in vector dimension $d \ge 2$ (see `## Refuted Key Results` and `## Formalization Notes`).

## Source & Attribution

- **Title**: *A Distributionally Robust Approach to Shannon Limits using the Wasserstein Distance*
- **Author(s)**: Vikrant Malik, Taylan Kargin, Victoria Kostina, Babak Hassibi
- **Copyright**: Copyright © 2024 Vikrant Malik, Taylan Kargin, Victoria Kostina, Babak Hassibi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.06528 (`arXiv:2405.06528v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Two closely linked rate-distortion claims in `arXiv:2405.06528v1` are **irreparably false** in dimension $d \ge 2$ when $R_{P_\circ}(D, r)$ denotes the primal (Sakrison) compound rate-distortion function (Eq. `(2)` / Eq. `(4)`):

1. **Lemma II.2 (`sections/preliminaries.tex:82-90`, Eq. `(8)`, `arXiv:2405.06528v1`) — Strong Duality Failure for Primal Compound RDF in $d \ge 2$**: States that the primal compound RDF `primalCompoundRDF` (Eq. `(2)`) equals the Markov-kernel transport dual `markovDualCompoundRDF` (Eq. `(8)`). While the equivalence between the two *dual* formulations `markovDualCompoundRDF` (Eq. `(8)`) and `dualCompoundRDF` (Eq. `(27)`) holds unconditionally (`Papers.arxiv_2405_06528.markovDualCompoundRDF_eq_dualCompoundRDF` in [`RateDistortion.lean`](Papers/arxiv_2405_06528/RateDistortion.lean)), strong minimax equality with `primalCompoundRDF` fails for $d \ge 2$ because a single reconstruction Markov kernel $\kappa$ in `primalCompoundRDF` must satisfy $\mathbb{E}_{P_X \otimes_m \kappa}[\|X - \widehat{X}\|^2] \le D$ simultaneously across all $P_X \in \mathcal{W}_r(P_\circ) \cap \mathcal{P}_{2+\varepsilon}(\mathbb{R}^d)$, whereas `dualCompoundRDF` allows $\kappa$ to depend on $P_X$. Refuted by `Papers.arxiv_2405_06528.lemma_II_2_primal_gt_dual_counterexample` and `Papers.arxiv_2405_06528.lemma_II_2_primal_gt_markovDual_counterexample` in [`RateDistortionMinimaxGap.lean`](Papers/arxiv_2405_06528/RateDistortionMinimaxGap.lean), which prove `dualCompoundRDF P₀ ε 1 1 < primalCompoundRDF P₀ ε 1 1` and `markovDualCompoundRDF P₀ ε 1 1 < primalCompoundRDF P₀ ε 1 1` on `Fin 2` for $S_\circ = \mathrm{diag}(4, 1)$, $P_\circ = \mathcal{N}(0, S_\circ)$, $r = 1$, $D = 1$, and every $\varepsilon > 0$; non-vacuity and finiteness of all standing hypotheses are witnessed by `Papers.arxiv_2405_06528.rateDistortion_counterexample_nonvacuous` in [`RateDistortionGapStructure.lean`](Papers/arxiv_2405_06528/RateDistortionGapStructure.lean).

2. **Theorem II.1 (`sections/preliminaries.tex:66-77`, Eq. `(7)`, `arXiv:2405.06528v1`) — Primal vs. Dual Bures–Wasserstein Characterization in $d \ge 2$**: States Eq. `(7)` for $R_{P_\circ}(D, r)$ defined via Eq. `(2)` (`primalCompoundRDF`). For the *dual* compound RDF (`dualCompoundRDF`), both the Bures–Wasserstein supremum characterization and Gaussian attainment hold unconditionally (`Papers.arxiv_2405_06528.dualCompoundRDF_multivariateGaussian_eq` and `Papers.arxiv_2405_06528.exists_gaussian_attains_dualCompoundRDF` in [`GaussianRateDistortion.lean`](Papers/arxiv_2405_06528/GaussianRateDistortion.lean), as well as `Papers.arxiv_2405_06528.compoundLinearGaussianRDF_multivariateGaussian_eq` in [`RateDistortion.lean`](Papers/arxiv_2405_06528/RateDistortion.lean)), and in scalar dimension $d = 1$ (`Fin 1`) both the primal and dual compound RDFs coincide and equal $\frac{1}{2}\log^+\frac{(\sigma_\circ + r)^2}{D}$ (`Papers.arxiv_2405_06528.primalCompoundRDF_fin_one_eq` and `Papers.arxiv_2405_06528.dualCompoundRDF_fin_one_eq` in [`GaussianRateDistortion.lean`](Papers/arxiv_2405_06528/GaussianRateDistortion.lean)). In dimension $d \ge 2$, however, `primalCompoundRDF` is strictly larger than the Bures–Wasserstein Gaussian supremum: refuted by `Papers.arxiv_2405_06528.theorem_II_1_primal_gt_bures_iSup_counterexample` in [`RateDistortionMinimaxGap.lean`](Papers/arxiv_2405_06528/RateDistortionMinimaxGap.lean), which proves `(⨆ (S : Matrix (Fin 2) (Fin 2) ℝ) (_ : S.PosSemidef) (_ : buresWasserstein S S₀ ≤ 1), gaussianRDF S 1) < primalCompoundRDF P₀ ε 1 1`.

False downstream dependents excluded (depend on refuted Lemma II.2): The primal minimax equality `primalCompoundRDF P₀ ε r D = markovDualCompoundRDF P₀ ε r D` (Eq. `(8)`) and the primal equality `primalCompoundRDF (multivariateGaussian 0 S₀) ε r D = ⨆ S, gaussianRDF S D` (Eq. `(7)`) in general vector dimension $d \ge 2$ fail as proved by `Papers.arxiv_2405_06528.lemma_II_2_primal_gt_dual_counterexample`, `Papers.arxiv_2405_06528.lemma_II_2_primal_gt_markovDual_counterexample`, and `Papers.arxiv_2405_06528.theorem_II_1_primal_gt_bures_iSup_counterexample`, and are excluded with zero conditional wrappers. All dual-formulation counterparts, all scalar `Fin 1` primal/dual results, and all channel-coding minimax theorems (`Lemma II.4` and `Theorem II.3`) are proved unconditionally.

## Formalization Notes

The notes below record the mathematical divergences and minor formula/subscript discrepancies identified in the compiled LaTeX source of **Vikrant Malik, Taylan Kargin, Victoria Kostina, Babak Hassibi**, *"A Distributionally Robust Approach to Shannon Limits using the Wasserstein Distance"*, `arXiv:2405.06528v1`, together with their compiling Lean 4 counterexamples and amended statements.

---

### 1. Primal–Dual Minimax Gap for Vector Compound Rate-Distortion in $d \ge 2$ (Eqs. `(2)`, `(7)`, `(8)`)

- **Location in `arXiv:2405.06528v1`**: Section II.A, Theorem II.1 (`sections/preliminaries.tex:66-77`, Eq. `(7)`) and Lemma II.2 (`sections/preliminaries.tex:82-90`, Eq. `(8)`).
- **Summary**: As detailed under `## Refuted Key Results`, Lemma II.2's minimax equality between `primalCompoundRDF` (Eq. `(2)`) and `markovDualCompoundRDF` (Eq. `(8)`) fails for $d = 2$ (`Fin 2`) at $S_\circ = \mathrm{diag}(4, 1)$, $r = 1$, $D = 1$, and any $\varepsilon > 0$ (`Papers.arxiv_2405_06528.lemma_II_2_primal_gt_dual_counterexample`, `Papers.arxiv_2405_06528.lemma_II_2_primal_gt_markovDual_counterexample`, `Papers.arxiv_2405_06528.theorem_II_1_primal_gt_bures_iSup_counterexample` in [`RateDistortionMinimaxGap.lean`](Papers/arxiv_2405_06528/RateDistortionMinimaxGap.lean); standing-hypothesis and finiteness non-vacuity witness `Papers.arxiv_2405_06528.rateDistortion_counterexample_nonvacuous` in [`RateDistortionGapStructure.lean`](Papers/arxiv_2405_06528/RateDistortionGapStructure.lean)), because any sequence of uniformly admissible test channels approaching the dual optimal value at $P^*$ converges weakly to the unique reverse-waterfilling Gaussian test channel of $P^*$ (`RateDistortionGapStructure.lean`, `RateDistortionGapLimit.lean`), which violates the $\mathrm{MSE} \le 1$ constraint on nearby compactly supported truncated-Gaussian perturbations $Q_R$ inside the $\mathrm{W}_2$-ball (`RateDistortionGapPerturbation.lean`). The dual formulation `dualCompoundRDF` satisfies Theorem II.1 and Gaussian attainment in full (`GaussianRateDistortion.lean`), and both primal and dual agree in $d = 1$.

---

### 2. Missing Outer Square Root $^{1/2}$ in the Bures–Wasserstein Definition (Eq. `(5)`)

- **Location in `arXiv:2405.06528v1`**: Section II.A, Eq. `(5)` (`sections/preliminaries.tex:50`).
- **Compiled statement**:
  $$\mathrm{BW}(\Sigma, \Sigma_\circ) =
    \sqrt{\mathrm{tr}(\Sigma) + \mathrm{tr}(\Sigma_\circ) -
      2\,\mathrm{tr}\!\left(\Sigma^{1/2} \Sigma_\circ \Sigma^{1/2}\right)}.$$
- **Note**: The cross-covariance trace term omits the outer matrix square root $^{1/2}$, i.e., $\mathrm{tr}((\Sigma^{1/2} \Sigma_\circ \Sigma^{1/2})^{1/2})$. Without the outer $^{1/2}$, the last term is homogeneous of degree $2$ rather than $1$; for $d = 1$ with $\Sigma = \Sigma_\circ = \sigma^2 I_1$ ($\sigma > 1$), the expression inside the square root is $2\sigma^2 - 2\sigma^4 < 0$, whereas the true Bures–Wasserstein distance used in Eq. `(10)` ($|\sigma - \sigma_\circ|$) vanishes on the diagonal.
- **Lean counterexample and amended statement**:
  - `Papers.arxiv_2405_06528.buresWasserstein_literal_typo_counterexample` (`d = 1`, $S_0 = 4 I_1$ evaluates the literal expression to $-24 < 0$ while $\mathrm{BW}(S_0, S_0) = 0$) and amended `buresWasserstein`, `buresWasserstein_sq`, `wassersteinEDist_multivariateGaussian_zero_eq_buresWasserstein`, `buresWasserstein_fin_one` in [`GaussianChannel.lean`](Papers/arxiv_2405_06528/GaussianChannel.lean).

---

### 3. Fixed Center Subscript $\Sigma_\circ$ Instead of Optimization Variable $\Sigma$ in Theorem II.1 (Eq. `(7)`)

- **Location in `arXiv:2405.06528v1`**: Section II.A, Theorem II.1, Eq. `(7)` (`sections/preliminaries.tex:72`).
- **Compiled statement**:
  $$R_{P_\circ}(D, r) =
    \sup_{\substack{\Sigma \succeq 0 \colon \\ \mathrm{BW}(\Sigma, \Sigma_\circ) \le r}}
    R_{\mathcal{N}(0, \Sigma_\circ)}(D).$$
- **Note**: The supremand is printed with fixed subscript $\Sigma_\circ$ rather than the optimization variable $\Sigma$ used in Eq. `(31)` (`sections/proof.tex:54`) and Eq. `(11)` (`sections/preliminaries.tex:117`).
- **Lean counterexample and amended statement**:
  - `Papers.arxiv_2405_06528.theorem_II_1_literal_subscript_typo_counterexample` (`d = 1`, $\sigma_\circ = 1$, $r = 1$, $D = 1$) in [`RateDistortion.lean`](Papers/arxiv_2405_06528/RateDistortion.lean), paired with `compoundLinearGaussianRDF_multivariateGaussian_eq` ([`RateDistortion.lean`](Papers/arxiv_2405_06528/RateDistortion.lean)) and `dualCompoundRDF_multivariateGaussian_eq` ([`GaussianRateDistortion.lean`](Papers/arxiv_2405_06528/GaussianRateDistortion.lean)).

---

### 4. Omitted Factor $\frac{1}{2}$ in the Vector Gaussian Channel Capacity Formula (Eqs. `(17)` and `(45)–(47)`)

- **Location in `arXiv:2405.06528v1`**: Section II.B (`sections/preliminaries.tex:171`) and Appendix B, Lemma B.1 (`sections/appendix.tex:69, 76, 80`).
- **Compiled statement**:
  $$C_{\mathcal{N}(0, \Sigma_Z)}(B) =
    \sup_{\substack{\Sigma \succeq 0 \colon \\ \mathrm{tr}(\Sigma) \le B}}
    \log \frac{|\Sigma_Z + H \Sigma H^T|}{|\Sigma_Z|}.$$
- **Note**: For a real $d$-dimensional vector AWGN channel, the mutual information prefactor $\frac{1}{2}$ before $\log$ (present in Appendix A Eq. `(40)` and scalar capacity Eq. `(20)`) is omitted in `preliminaries.tex:171` and `appendix.tex:69, 76, 80`. Figure 1 (`preliminaries.tex:128-130`) likewise plots $\log(1 + B / (1 + r)^2)$ without the $\frac{1}{2}$ factor, and its caption states `"for r = 0"` while displaying curves for $r = 0$, $r = 0.5$, and $r = 3$.
- **Lean counterexample and amended statement**:
  - `Papers.arxiv_2405_06528.lemma_B_1_missing_half_factor_counterexample` (`d = 1`, $H = I_1$, $S_Z = I_1$, $B = 1$: true capacity $\frac{1}{2} \log 2 \ne \log 2$) and amended `gaussianChannelCapacity`, `additiveChannelCapacity_multivariateGaussian`, `additiveChannelCapacityMoment_multivariateGaussian` in [`ChannelCapacity.lean`](Papers/arxiv_2405_06528/ChannelCapacity.lean).

---

### 5. Subscript Discrepancies ($\sigma_\circ^2$ vs $\sigma^2$ and $\sigma$ vs $\sigma_\circ$) in the Scalar Channel Capacity Display (Eqs. `(20)–(23)`, `sections/preliminaries.tex:208-215`)

- **Location in `arXiv:2405.06528v1`**: Section II.B, Eqs. `(20)–(23)` (`sections/preliminaries.tex:208, 213-215`).
- **Note**: In `preliminaries.tex:208, 213`, the left-hand subscript is printed as $\sigma_\circ^2$ rather than the free variable $\sigma^2$ on the right-hand side; and in `preliminaries.tex:215`, the denominator contains $(\sigma + r)^2$ instead of $(\sigma_\circ + r)^2$ (cf. Figure 1 caption `preliminaries.tex:129`, $\mathcal{N}(0, (1 + r)^2)$ for $\sigma_\circ = 1$).
- **Lean counterexample and amended statement**:
  - `Papers.arxiv_2405_06528.scalar_capacity_literal_subscript_typo_counterexample` ($\sigma_\circ = 1$, $r = 1$, $B = 3$) and amended `scalarCompoundCapacity_inf_eq`, `dualCompoundCapacity_fin_one_eq`, `primalCompoundCapacity_fin_one_eq` in [`ChannelCapacity.lean`](Papers/arxiv_2405_06528/ChannelCapacity.lean).

---

### 6. Un-squared Radius $r$ in the Squared 2-Wasserstein Transport Constraint Eq. `(26)` (`sections/proof.tex:27`)

- **Location in `arXiv:2405.06528v1`**: Section III.A, Eq. `(26)` (`sections/proof.tex:27`).
- **Note**: Writes $\mathrm{W}_2(P, P_\circ)^2 \le r$ instead of $\mathrm{W}_2(P, P_\circ)^2 \le r^2$ corresponding to the $\mathrm{W}_2(P, P_\circ) \le r$ ball.
- **Lean counterexample and amended statement**:
  - `Papers.arxiv_2405_06528.wasserstein_sq_literal_typo_counterexample` (`d = 1`, $P_\circ = \mathcal{N}(0, I_1)$, $P = \mathcal{N}(0, 9 I_1)$, $r = 2$) and repaired `wassersteinEDist_le_iff_exists_markovKernel` in [`RateDistortion.lean`](Papers/arxiv_2405_06528/RateDistortion.lean).

---

### 7. Gaussian Attainment Remark in Lemma II.4 Requires Gaussian Nominal $P_\circ$ (`sections/preliminaries.tex:199`)

- **Location in `arXiv:2405.06528v1`**: Section II.B, Lemma II.4 (`sections/preliminaries.tex:199`).
- **Note**: Lemma II.4 states strong minimax duality for an arbitrary nominal distribution $P_\circ \in \mathcal{P}_2(\mathbb{R}^d)$ and adds *"where the $\inf$ is achieved by a Gaussian noise distribution."* While strong minimax duality (`primalCompoundCapacity_eq_dualCompoundCapacity` and `primalCompoundCapacity_eq_markovDualCompoundCapacity` in [`ChannelCapacityMinimax.lean`](Papers/arxiv_2405_06528/ChannelCapacityMinimax.lean)) holds for every $P_\circ \in \mathcal{P}_2(\mathbb{R}^d)$, Gaussian attainment of the $\inf$ holds when $P_\circ$ is Gaussian (`exists_gaussian_attains_dualCompoundCapacity` and `exists_gaussian_attains_primalCompoundCapacity` in [`ChannelCapacityMinimax.lean`](Papers/arxiv_2405_06528/ChannelCapacityMinimax.lean)), and fails for general non-Gaussian centers: `Papers.arxiv_2405_06528.lemma_II_4_non_gaussian_center_no_gaussian_in_ball` in [`ChannelCapacity.lean`](Papers/arxiv_2405_06528/ChannelCapacity.lean) shows that for $P_\circ = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$ and $r = 0$, the ambiguity ball $\{P_\circ\}$ contains no Gaussian distribution.

---

### 8. Sakrison Compactness and Bounded vs. Finite $(2 + \varepsilon)$-th Moments (`sections/preliminaries.tex:16-21`)

- **Location in `arXiv:2405.06528v1`**: Section II.A (`sections/preliminaries.tex:16-21`, Eq. `(3)`).
- **Note**: `isSakrisonCompact_of_bdd_moment` in [`RateDistortion.lean`](Papers/arxiv_2405_06528/RateDistortion.lean) proves that any class with a *uniform* bound $\sup_{P \in \mathcal{S}} \mathbb{E}_P[\|X\|^{2+\varepsilon}] \le M$ ($\varepsilon > 0$) satisfies Sakrison's compactness condition Eq. `(3)`, whereas `not_isSakrisonCompact_wassersteinBall` in [`RateDistortion.lean`](Papers/arxiv_2405_06528/RateDistortion.lean) shows that $\{P \in \mathcal{P}_{2+\varepsilon}(\mathbb{R}^d) \mid \mathrm{W}_2(P, P_\circ) \le r\}$ ($r > 0$, $d \ge 1$) without a uniform moment bound is not Sakrison-compact.

## Overview and Scope

The paper investigates distributionally robust source coding (rate-distortion theory) and channel coding (compound channel capacity) on $\mathbb{R}^d$ (`EuclideanSpace ℝ ι`) when the unknown source or additive noise distribution belongs to a 2-Wasserstein ambiguity ball
$$\mathcal{W}_r(P_\circ) = \{P \in \mathcal{P}_2(\mathbb{R}^d) \mid \mathrm{W}_2(P, P_\circ) \le r\}$$
centered at a nominal distribution $P_\circ$:

1. **Bures–Wasserstein Metric, Gelbrich Bound, and Vector AWGN Channels**:
   - Positive-semidefinite multivariate Gaussian $\mathrm{W}_2$ formula and Gelbrich lower bound proved unconditionally from `TauCeti` via positive-definite regularization $S + \delta I$ ($\delta \downarrow 0^+$) ([`BuresGelbrich.lean`](Papers/arxiv_2405_06528/BuresGelbrich.lean), [`GaussianChannel.lean`](Papers/arxiv_2405_06528/GaussianChannel.lean)).
   - Lemma A.1 proved for both positive-definite (`GaussianChannel.lean`) and general positive-semidefinite (`additiveChannelMutualInfo_le_multivariateGaussian_of_posSemidef` in [`GaussianChannelExt.lean`](Papers/arxiv_2405_06528/GaussianChannelExt.lean)) noise covariance, along with Diggavi–Cover worst-case additive noise inequalities, weak compactness of $\mathrm{W}_2$ balls, convexity and compactness of Bures–Wasserstein balls, and LMMSE Schur-complement residual bounds.
2. **Compound Rate-Distortion Theory (Section II.A, Section III, Appendix A)**:
   - Single-source and compound rate-distortion functionals over $\mathcal{W}_r(P_\circ) \cap \mathcal{P}_{2+\varepsilon}(\mathbb{R}^d)$, Sakrison compactness, Lemma III.1 (`sourceRDF_multivariateGaussian_eq_gaussianRDF` for all $S \succeq 0$, $D > 0$), reverse-waterfilling eigenvalue formula (`gaussianRDF_eq_reverseWaterfilling`), dual equivalence `markovDualCompoundRDF_eq_dualCompoundRDF`, full dual Theorem II.1 (`dualCompoundRDF_multivariateGaussian_eq`, `exists_gaussian_attains_dualCompoundRDF`), and scalar $d = 1$ primal and dual closed forms (`RateDistortion.lean`, `GaussianRateDistortion.lean`).
   - Formal counterexample refutation in dimension $d = 2$ (`Fin 2`) demonstrating `dualCompoundRDF P₀ ε 1 1 < primalCompoundRDF P₀ ε 1 1`, `markovDualCompoundRDF P₀ ε 1 1 < primalCompoundRDF P₀ ε 1 1`, and a strict gap below `primalCompoundRDF` via dual-maximizer structure and interior covariance witness (`RateDistortionGapStructure.lean`), KL–RDF Pythagorean tightness and weak Gaussian limit uniqueness (`RateDistortionGapLimit.lean`), compactly supported continuous-density truncated-Gaussian perturbations $Q_R$ (`RateDistortionGapPerturbation.lean`), and the final minimax-gap contradiction (`RateDistortionMinimaxGap.lean`).
3. **Compound Channel Capacity (Section II.B, Appendix B)**:
   - Regularized vector Gaussian capacity-cost function `gaussianChannelCapacity` (handling both $S_Z \succ 0$ and singular $S_Z \succeq 0$), Lemma B.1, Lemma B.2, dual Theorem II.3, scalar $d = 1$ primal/dual closed forms and Figure 1 properties (`ChannelCapacity.lean`).
   - Full **Lemma II.4** strong minimax duality (`primalCompoundCapacity_eq_dualCompoundCapacity`, `primalCompoundCapacity_eq_markovDualCompoundCapacity`) for arbitrary $P_\circ \in \mathcal{P}_2(\mathbb{R}^d)$ via Kneser's minimax theorem, **Theorem II.3** primal strong minimax duality and Gaussian attainment (`primalCompoundCapacity_multivariateGaussian_eq`, `exists_gaussian_attains_primalCompoundCapacity`), and non-vacuity witness in dimension `Fin 2` (`ChannelCapacityMinimax.lean`).

All declarations are proved inside `namespace Papers.arxiv_2405_06528` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorems. Following the paper's mathematical development — which takes Sakrison's single-letter compound rate-distortion functional (Eq. `(2)`) and Blackwell's / Csiszár's single-letter compound capacity-cost functional (Eq. `(14)`) as its starting definitions — this formalization models the single-letter variational problems directly on `Measure (EuclideanSpace ℝ ι)` and `Kernel`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| General PSD Bures–Wasserstein & Gelbrich bound (Eqs. `(28)–(29)`) | [`BuresGelbrich.lean`](Papers/arxiv_2405_06528/BuresGelbrich.lean) | `tendsto_cfc_sqrt_add_smul_one`, `wassersteinEDist_two_multivariateGaussian_of_posSemidef`, `gelbrich_sqrt_le_wassersteinEDist`, `gelbrich_le_wassersteinEDist_toReal_sq` |
| Section II (Eqs. `(5)`, `(10)`), Section III (Eqs. `(28)–(29)`), Appendix A Lemma A.1 (Eqs. `(32)–(35)`, `(40)`, `(43)–(44)`), Appendix B (Eqs. `(49)–(50)`) | [`GaussianChannel.lean`](Papers/arxiv_2405_06528/GaussianChannel.lean) | `buresWasserstein`, `buresWasserstein_fin_one`, `buresWasserstein_literal_typo_counterexample`, `additiveChannelKernel`, `additiveChannelMutualInfo_multivariateGaussian`, `additiveChannelMutualInfo_le_multivariateGaussian`, `ofReal_half_log_det_div_cov_sub_le_mutualInfo`, `multivariateGaussian_le_additiveChannelMutualInfo`, `additiveChannelMutualInfo_saddle_point` |
| Extended BW convexity/compactness, weak compactness of $\mathrm{W}_2$-balls (`Yue et al.`), regularized Diggavi–Cover, PSD Lemma A.1, LMMSE Schur bounds | [`GaussianChannelExt.lean`](Papers/arxiv_2405_06528/GaussianChannelExt.lean) | `memLp_two_add_of_isGaussian`, `buresWasserstein_sq_add_norm_sub_sq_eq_wassersteinEDist_sq_multivariateGaussian`, `convex_buresWasserstein_ball`, `isCompact_buresWasserstein_ball`, `isCompact_wassersteinBall_prob`, `det_add_delta_div_anti`, `multivariateGaussian_le_additiveChannelMutualInfo_add_delta`, `additiveChannelMutualInfo_le_multivariateGaussian_of_posSemidef`, `lmmse_residual_posDef_and_trace` |
| Section II.A (Eqs. `(2)–(4)`, `(6)`, Lemma II.2 dual equiv.), Section III (Lemma III.1, Eqs. `(25)–(31)`), Appendix A (Eqs. `(37)–(44)`), Scalar RDF (Eqs. `(9)–(13)`) | [`RateDistortion.lean`](Papers/arxiv_2405_06528/RateDistortion.lean) | `sourceRDF`, `linearGaussianRDF`, `gaussianRDF`, `IsSakrisonCompact`, `isSakrisonCompact_of_bdd_moment`, `not_isSakrisonCompact_wassersteinBall`, `primalCompoundRDF`, `dualCompoundRDF`, `markovDualCompoundRDF`, `sourceRDF_le_gaussianRDF`, `markovDualCompoundRDF_eq_dualCompoundRDF`, `compoundLinearGaussianRDF_multivariateGaussian_eq`, `wasserstein_sq_literal_typo_counterexample`, `theorem_II_1_literal_subscript_typo_counterexample` |
| Full Lemma III.1 equality ($S \succeq 0$), reverse-waterfilling (`[tc, Thm. 10.3.3]`), full dual Theorem II.1 & Gaussian attainment (Eq. `(7)`), scalar primal/dual closed forms (Eqs. `(11)–(13)`) | [`GaussianRateDistortion.lean`](Papers/arxiv_2405_06528/GaussianRateDistortion.lean) | `sourceRDF_multivariateGaussian_eq_gaussianRDF`, `upperSemicontinuousOn_gaussianRDF`, `dualCompoundRDF_multivariateGaussian_eq`, `exists_gaussian_attains_dualCompoundRDF`, `gaussianRDF_eq_reverseWaterfilling`, `dualCompoundRDF_fin_one_eq`, `primalCompoundRDF_fin_one_eq` |
| Rate-distortion minimax gap: `Fin 2` non-vacuity, unit-ball moment bound, diagonal BW/RDF formulas, dual maximizer diagonality & interior covariance witness | [`RateDistortionGapStructure.lean`](Papers/arxiv_2405_06528/RateDistortionGapStructure.lean) | `S0_posDef`, `S0_trace`, `rateDistortion_counterexample_nonvacuous`, `buresWasserstein_diagonal_sq`, `eigenvalues_diagonal_fin2`, `gaussianRDF_fin2_eq_of_eigenvalues_gt_half`, `integral_norm_sq_le_of_wassersteinEDist_le`, `maximizer_diagonal`, `maximizer_interior_witness` |
| Rate-distortion minimax gap: backward-channel reference law, KL–RDF Pythagorean identity, tightness, weak continuity & Gaussian limit uniqueness | [`RateDistortionGapLimit.lean`](Papers/arxiv_2405_06528/RateDistortionGapLimit.lean) | `nuLaw`, `klDiv_nuLaw_add_le_mutualInfo`, `isTightMeasureSet_of_bounded_second_moment`, `tendsto_nuLaw_of_tendsto_snd`, `gaussian_limit_from_klDiv_zero` |
| Rate-distortion minimax gap: compactly supported normalized continuous-density truncated-Gaussian perturbations $Q_R$, $\mathrm{W}_2$ convergence, Radon–Nikodym Fatou transfer & limiting distortion $> 1$ | [`RateDistortionGapPerturbation.lean`](Papers/arxiv_2405_06528/RateDistortionGapPerturbation.lean) | `perturbedMeasure`, `isProbabilityMeasure_perturbedMeasure`, `memLp_perturbedMeasure`, `perturbedMeasure_wassersteinEDist_tendsto_zero`, `wFn`, `integral_wFn_mul_dist_sq_le_one`, `integral_wFn_on_gaussian_joint_eq_and_tendsto` |
| Refutation of Lemma II.2 (Eq. `(8)`) and Theorem II.1 (Eq. `(7)`) for `primalCompoundRDF` in $d = 2$ | [`RateDistortionMinimaxGap.lean`](Papers/arxiv_2405_06528/RateDistortionMinimaxGap.lean) | `lemma_II_2_primal_gt_dual_counterexample`, `lemma_II_2_primal_gt_markovDual_counterexample`, `theorem_II_1_primal_gt_bures_iSup_counterexample` |
| Section II.B (Eqs. `(14)–(19)`), Appendix B Lemma B.1 & B.2 (Eqs. `(45)–(54)`), Scalar Capacity (Eqs. `(20)–(23)`) & Figure 1 | [`ChannelCapacity.lean`](Papers/arxiv_2405_06528/ChannelCapacity.lean) | `additiveChannelCapacity`, `gaussianChannelCapacity`, `additiveChannelCapacity_multivariateGaussian`, `gaussianChannelCapacity_le_additiveChannelCapacity`, `markovDualCompoundCapacity_eq_dualCompoundCapacity`, `dualCompoundCapacity_multivariateGaussian_eq`, `lemma_II_4_non_gaussian_center_no_gaussian_in_ball`, `dualCompoundCapacity_fin_one_eq`, `primalCompoundCapacity_fin_one_eq`, `lemma_B_1_missing_half_factor_counterexample`, `scalar_capacity_literal_subscript_typo_counterexample` |
| Full Lemma II.4 strong minimax duality (Eqs. `(14)`, `(19)`, `(52)`), full Theorem II.3 strong minimax duality & Gaussian attainment (Eq. `(18)`), `Fin 2` non-vacuity witness | [`ChannelCapacityMinimax.lean`](Papers/arxiv_2405_06528/ChannelCapacityMinimax.lean) | `primalCompoundCapacity_eq_dualCompoundCapacity`, `primalCompoundCapacity_eq_markovDualCompoundCapacity`, `primalCompoundCapacity_multivariateGaussian_eq`, `exists_gaussian_attains_dualCompoundCapacity`, `exists_gaussian_attains_primalCompoundCapacity`, `compoundChannelCapacity_nonvacuity_fin_two` |
| Top-level entry point re-exporting all 11 formalization modules | [`Papers/arxiv-2405.06528.lean`](Papers/arxiv_2405_06528/) | Re-exports all 11 modules of `Papers.arxiv_2405_06528` |
