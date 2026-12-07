# Detecting adversarial attacks on random samples (`arXiv:2408.06166v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three minor statement/proof discrepancies in Gleb Smirnov, *Detecting adversarial attacks on random samples*, `arXiv:2408.06166v2` (`main.tex`), together with the compiling counterexamples and adjusted formulations in this formalization (all proved under standard Lean axioms).

### 1. Unrefined Section 2 Sphere Attack Equality on $B_{R/2}$ (`main.tex` lines 346–369)

- **Source location**: Section 2 ($\ell_2$-attacks), Proposition 3 (Sphere, lines 346–355) and its proof (lines 356–369), plus Section 1, Corollary 2 (lines 300–314), in `arXiv:2408.06166v2`.
- **Statement vs. proof construction**: Proposition 3 claims a strict lower bound
  $$P(\text{accept } H_0 \mid H_1) + P(\text{accept } H_1 \mid H_0) > 1 - P(B_{R/2})$$
  for every Borel test $\Omega \subset \mathbb{R}^n$. However, the proof on lines 363–368 sets $\boldsymbol{X}' = \boldsymbol{Y}$ (norm-preserving on $S_{\|\boldsymbol{X}\|}$) outside $B_{R/2}$, chooses $\boldsymbol{X}'$ at distance $R$ from $\boldsymbol{X}$ inside $B_{R/2}$, and bounds the error sum via the non-strict Fréchet inequality $\ge 1 - P(B_{R/2})$. By the reverse triangle inequality, **regardless of how $\boldsymbol{X}'$ is chosen at distance $R$ from $\boldsymbol{X}$ inside $B_{R/2}$**, every $\|\boldsymbol{X}\| \le R/2$ satisfies $\|\boldsymbol{X}'\| \ge R - \|\boldsymbol{X}\| \ge R/2$; hence the open Borel acceptance region $\Omega = \{x \in \mathbb{R}^n : \|x\| < R/2\}$ forces $P(\boldsymbol{X}' \in \Omega) = 0$ and $P(\boldsymbol{X} \notin \Omega) = 1 - P(\Omega) = 1 - P(B_{R/2})$, attaining exact equality $1 - P(B_{R/2})$ rather than strict inequality $>$. Likewise, for the outward fallback inside $B_{R/2}$, $\Omega = B_{R/2}$ also attains exact equality $1 - P(B_{R/2})$.
- **Verified counterexamples**: `Papers.arxiv_2408_06166.section2_sphere_attack_ball_eq` (for every Section 2 kernel at $\Omega = \mathrm{ball}(0, R/2)$) and `Papers.arxiv_2408_06166.unrefined_sphere_attack_closedBall_eq` (together with `unrefinedSphereAttackKernel_apply_sphere_eq_one`, at $\Omega = B_{R/2}$) in [Main.lean](Papers/arxiv_2408_06166/Main.lean).
- **Formalization**: Proposition 3 (`exists_sphere_attack` / `exists_sphere_attack_of_two_le`) and Corollary 2 (`add_measureReal_sphere_gt` / `add_measureReal_sphere_gt_of_two_le`) hold with the stated strict inequality `>` without changing their statements by mixing `sphereIntersectionKernel` on the outer shell $\{9R/8 \le \|x\| \le 11R/8\}$ with a small inward radial step (`refinedSphereAttackKernel` in [SphereAttack.lean](Papers/arxiv_2408_06166/SphereAttack.lean)).

### 2. Dimension $n = 1$ Intersection Empty Locus in Section 2 (`main.tex` line 357)

- **Source location**: Section 2 ($\ell_2$-attacks), proof of Proposition 3 (Sphere, line 357), in `arXiv:2408.06166v2`.
- **Proof construction**: For $\|\boldsymbol{X}\| > R/2$, line 357 takes the intersection $S_{\|\boldsymbol{X}\|} \cap C_R$ of the sphere of radius $\|\boldsymbol{X}\|$ at the origin with the sphere of radius $R$ at $\boldsymbol{X}$ and endows this $(n - 2)$-dimensional sphere with its uniform probability measure. In dimension $n = 1$ (`n ≥ 1`), $n - 2 = -1$ and $\{\pm \|\boldsymbol{X}\|\} \cap \{\boldsymbol{X} \pm R\} = \emptyset$ whenever $\|\boldsymbol{X}\| \ne R/2$.
- **Counterexample**: `Papers.arxiv_2408_06166.section2_one_dim_sphere_intersection_empty` in [Main.lean](Papers/arxiv_2408_06166/Main.lean) ($n = 1$, $R = 2$, $x = 3$).
- **Formalization**: In [SphereAttackOne.lean](Papers/arxiv_2408_06166/SphereAttackOne.lean), we construct an explicit $1$-dimensional Markov kernel `sphereAttackKernelOne R` using the stationary step weights of Section 5 (`sphereOneLeftWeight R t = stepDownProb R t + stayProb R t / 2`), whose total-variation deficit $G(R) < \gamma_1([-R/2, R/2])$ (`thresholdG_lt_gaussianReal_closedBall`) establishes both Proposition 3 (`exists_sphere_attack_of_one`) and Corollary 2 (`add_measureReal_sphere_gt_of_one`) strictly for $n = 1$, unified for all $1 \le n$ in `exists_sphere_attack` and `add_measureReal_sphere_gt` in [Main.lean](Papers/arxiv_2408_06166/Main.lean).

### 3. Subcritical Exponent Typo in Section 5, Eq. (5.3) (`main.tex` line 664)

- **Source location**: Section 5 (Proof of (2) of Propositions 1 and 2), display (5.3) (`main.tex` lines 647–665, specifically line 664), in `arXiv:2408.06166v2`.
- **Statement**: For $a = c / \sqrt{\ln n}$ and $0 < c < \pi / \sqrt{2}$, line 664 writes
  $$\left(1 - \frac{4}{\pi} n^{-\pi^2 / (2 c^2)}\right)^n = 1 - O\left(n^{-\pi^2 / (2 c^2)}\right),$$
  omitting $+1$ in the exponent on the right-hand side. Letting $\alpha := \pi^2 / (2 c^2) > 1$, we have $(1 - \frac{4}{\pi} n^{-\alpha})^n = 1 - \frac{4}{\pi} n^{1 - \alpha} + o(n^{1 - \alpha})$, and because $n^{1 - \alpha} / n^{-\alpha} = n \to \infty$, for every $C > 0$ (indeed every $C \in \mathbb{R}$) and all sufficiently large $n \ge 2$,
  $$\left(1 - \frac{4}{\pi} n^{-\alpha}\right)^n < 1 - C n^{-\alpha} \qquad\text{and}\qquad (1 - G(a))^n < 1 - C n^{-\alpha}.$$
- **Verified counterexamples**: `Papers.arxiv_2408_06166.eventually_subcritical_cube_O_lt`, `Papers.arxiv_2408_06166.subcritical_hypercube_cube_O_counterexample`, and `Papers.arxiv_2408_06166.not_cube_O_asymptotic` in [Main.lean](Papers/arxiv_2408_06166/Main.lean).
- **Formalization**: [ThetaAsymptotics.lean](Papers/arxiv_2408_06166/ThetaAsymptotics.lean) (`one_sub_four_div_pi_mul_rpow_lt_one_sub_thresholdG_pow`) proves the sharp bound $1 - \frac{4}{\pi} n^{1 - \pi^2 / (2 c^2)} < (1 - G(c / \sqrt{\ln n}))^n$ for all $0 < c < \pi / \sqrt{2}$ and $n \ge 2$, which matches the exponent $1 - \pi^2 / (2 c^2)$ stated in Proposition 2(2) (`main.tex` line 268) and Corollary 1(2) (`main.tex` line 294).

## Source & Attribution

- **Title**: *Detecting adversarial attacks on random samples*
- **Author(s)**: Gleb Smirnov
- **Copyright**: Copyright © 2024 Gleb Smirnov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.06166 (`arXiv:2408.06166v2`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, constructions, intermediate lemmas, propositions, and corollaries of Gleb Smirnov, *Detecting adversarial attacks on random samples* (`arXiv:2408.06166v2`, compiled source `main.tex`). All definitions, theorems, and proofs verify strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry` placeholders. No claim of generality beyond the cited results is made; three minor statement/display discrepancies in `arXiv:2408.06166v2` (strict inequality on `B_{R/2}` for the unrefined Section 2 kernel, the `n = 1` `(n - 2)`-sphere intersection degeneracy, and the omitted `+ 1` exponent in Section 5, Eq. (5.3)) are repaired and documented with explicit counterexamples in `## Formalization Notes`.

## Module Map

- [Papers/arxiv-2408.06166.lean](Papers/arxiv_2408_06166/) — Root umbrella exporting all formalization modules.
- [Defs.lean](Papers/arxiv_2408_06166/Defs.lean) — Adversarial testing error rates (`falseAlarmRate`, `falseNegativeRate`), Minkowski-difference bounds without measurability of `Ω - Θ`, piecewise invariant-coupling attack kernels, coordinate sparsity ratio, `sparsePerturbationSet`, `hypercubePerturbationSet`, Euclidean spheres/balls, and `stdGaussian` coordinate bridges.
- [NonAdaptiveHypercube.lean](Papers/arxiv_2408_06166/NonAdaptiveHypercube.lean) — Non-adaptive hypercube signal-in-noise moment, variance, Chebyshev concentration, and `n⁻¹/⁴` norm-test detection rate (Section 1, lines 315–334).
- [CoinTesting.lean](Papers/arxiv_2408_06166/CoinTesting.lean) — Biased `{-1, 1}` Bernoulli testing, Hoeffding concentration, and consistent Borel tests against partial and full sign flips (Section 3, Lemmas 1 and 2).
- [AlternatingGaussian.lean](Papers/arxiv_2408_06166/AlternatingGaussian.lean) — Alternating Gaussian lattice series $g_a(x)$, `jacobiTheta₂` factorization, Poisson summation series, zero-free strip, strict positivity, and Gaussian domination on $(-a/2, a/2)$.
- [ThetaThreshold.lean](Papers/arxiv_2408_06166/ThetaThreshold.lean) — Sparsity threshold $G(a)$, alternating bin-probability identity, Poisson series representation (Lemma 3), and alternating-series truncation bounds.
- [ThetaAsymptotics.lean](Papers/arxiv_2408_06166/ThetaAsymptotics.lean) — $C^\infty$ regularity, strict monotonicity, boundary limits at $0^+$ and $+\infty$, and supercritical/subcritical scaling asymptotics along $a = c / \sqrt{\ln n}$ (Section 5, Eq. (5.3)).
- [GaussianTesting.lean](Papers/arxiv_2408_06166/GaussianTesting.lean) — Alternating bin-parity reduction (`binParitySign`, `binParityVec`) and positive detectability halves of Proposition 1 (part 1), Proposition 2 (part 1), and Corollary 1 (part 1) (Section 4).
- [StepKernel1D.lean](Papers/arxiv_2408_06166/StepKernel1D.lean) — One-dimensional reversible Markov step kernel `gaussianStepKernel` preserving $N(0, 1)$, stay probability `stayProb`, detailed balance, and stationary density identity (Section 5).
- [MarkovGenerator.lean](Papers/arxiv_2408_06166/MarkovGenerator.lean) — `n`-dimensional coordinatewise stationary Markov kernel `gaussianVecStepKernel`, Hoeffding tail on unchanged coordinates, zero-stay probability `(1 - G(a))^n`, and adaptive attack lower bounds for Proposition 1 (part 2), Proposition 2 (part 2), and Corollary 1 (part 2).
- [HouseholderFrame.lean](Papers/arxiv_2408_06166/HouseholderFrame.lean) — Householder frames, orthogonal sphere-measure uniqueness, and spherical-cap invariance on `S^{n-1} × S^{n-2}` (`2 ≤ n`).
- [SphereCoupling.lean](Papers/arxiv_2408_06166/SphereCoupling.lean) — Geometric sphere-intersection step map and stationary Markov kernel `sphereIntersectionKernel` (`2 ≤ n`, Section 2).
- [SphereAttack.lean](Papers/arxiv_2408_06166/SphereAttack.lean) — Radially refined adaptive sphere attack kernel and strict undetectability / Minkowski-sum bounds for `2 ≤ n` (Proposition 3 and Corollary 2).
- [SphereAttackOne.lean](Papers/arxiv_2408_06166/SphereAttackOne.lean) — Explicit `1`-dimensional adaptive sphere attack kernel built from `StepKernel1D` weights and strict undetectability / Minkowski-sum bounds for `n = 1` (Proposition 3 and Corollary 2).
- [Main.lean](Papers/arxiv_2408_06166/Main.lean) — Unified Proposition 1, Proposition 2, Corollary 1, Proposition 3 (all `n ≥ 1`), Corollary 2 (all `n ≥ 1`), random-variable bridges, Section 2 counterexamples, and joint intended-domain inhabitation check (`joint_main_theorems_nonvacuous`).
- `## Formalization Notes` — Statement discrepancies in `arXiv:2408.06166v2` and their verified repairs.

## Source Mapping

| Source Location (`main.tex`, `arXiv:2408.06166v2`) | Lean Module(s) | Main Declarations |
|:--- |:--- |:--- |
| §1 (Introduction): setup, sparsity ratio, Minkowski sets | `Defs` | `falseAlarmRate`, `falseNegativeRate`, `sparsityRatio`, `sparsePerturbationSet`, `hypercubePerturbationSet` |
| §1 (Introduction, lines 315–334): non-adaptive comparison | `NonAdaptiveHypercube` | `integral_sq_add_gaussianReal`, `variance_sq_add_gaussianReal`, `exists_nonadaptive_hypercube_test_of_rpow_atTop` |
| §1 (Eqs. (1.1)–(1.3)) & §4 (Lemma 3): $g_a(x)$ and $G(a)$ | `AlternatingGaussian`, `ThetaThreshold`, `ThetaAsymptotics` | `alternatingGaussian`, `thresholdG`, `thresholdG_eq_tsum_exp`, `strictMonoOn_thresholdG`, `tendsto_thresholdG_nhdsGT_zero`, `tendsto_thresholdG_atTop` |
| §1 Proposition 1 (Sparse attacks) | `GaussianTesting`, `MarkovGenerator`, `Main` | `exists_test_sparse_of_lt_thresholdG_sub`, `exists_sparse_attack_gt_one_sub_bigO`, `proposition_sparse_attacks` |
| §1 Proposition 2 (Hypercube) | `GaussianTesting`, `MarkovGenerator`, `Main` | `exists_test_hypercube_of_pi_lt`, `exists_hypercube_attack_gt_one_sub_rpow`, `proposition_hypercube` |
| §1 Corollary 1 (Hypercube Minkowski sum) | `GaussianTesting`, `MarkovGenerator`, `Main` | `exists_borel_test_hypercubePerturbationSet`, `add_measureReal_hypercubePerturbationSet_gt`, `corollary_hypercube_minkowski` |
| §1 Corollary 2 (Sphere Minkowski sum) | `SphereAttack`, `SphereAttackOne`, `Main` | `add_measureReal_sphere_gt_of_one`, `add_measureReal_sphere_gt_of_two_le`, `add_measureReal_sphere_gt` |
| §2 Proposition 3 (Sphere, $\ell_2$-attacks) | `HouseholderFrame`, `SphereCoupling`, `SphereAttack`, `SphereAttackOne`, `Main` | `sphereIntersectionKernel`, `refinedSphereAttackKernel`, `sphereAttackKernelOne`, `exists_sphere_attack`, `exists_sphere_attack_rv` |
| §3 (Coin testing): Lemma 1 & Lemma 2 | `CoinTesting` | `biasedSignMeasure`, `measureReal_sampleMean_sub_le_exp_of_iIndepFun`, `exists_coin_test_of_partial_flip`, `exists_coin_test_of_full_flip` |
| §4 (Bin-parity reduction) | `GaussianTesting` | `binParitySign`, `hasLaw_binParitySign_gaussianReal`, `binParityVec`, `hasLaw_binParityVec_stdGaussian` |
| §5 (Markov generator & Eq. (5.3)) | `StepKernel1D`, `MarkovGenerator`, `ThetaAsymptotics` | `stayProb`, `stepUpProb`, `stepDownProb`, `gaussianStepKernel`, `gaussianVecStepKernel`, `one_sub_four_div_pi_mul_rpow_lt_one_sub_thresholdG_pow` |
