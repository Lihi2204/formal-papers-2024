# Radii for Sections of Functions Convex in One Direction (`arXiv:2406.13328v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Radii for sections of functions convex in one direction*
- **Author(s)**: Prachi Prajna Dash, Jugal Kishore Prajapat, Naveen Kumari
- **Copyright**: Copyright © 2024 Prachi Prajna Dash, Jugal Kishore Prajapat, Naveen Kumari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.13328 (`arXiv:2406.13328v2`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization proves all mathematical results of Dash, Prajapat, and Kumari (`arXiv:2406.13328v2`, compiled source `maing.tex`) in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. All objects and statements are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (including `Complex.IsNormalizedAnalytic`, `Complex.taylorCoeffZero`, `Complex.IsSubordinate`, `Complex.IsCaratheodoryOnDisc`, `Complex.IsStarlikeOfOrder`, `Complex.IsConvexAnalytic`, `Complex.IsConvexOfOrder`, `Complex.IsCloseToConvex`, and `PaperLib.Analysis.UnivalentFunctions.Rogosinski`).

Every theorem in Section 2 (`Lemma 2.1`–`Lemma 2.6`) and Section 3 (`Theorem 3.1`–`Theorem 3.6` and `Corollary 3.1`–`Corollary 3.3`) is formalized under its sharp or repaired mathematical hypotheses, with source discrepancies, missing parameter bounds (`α ≤ 2` in Lemmas 2.1, 2.2(c), and 2.4; `α ≤ 1` in Lemma 2.2(d)), `β = 0` vs. `β > 0` unit-disk distinctions for $n = 2, 3$, and formula corrections (such as $\psi_2(\alpha, \beta)$) backed by explicit compiling counterexamples in [Formalization Notes](#formalization-notes).

## Module Map

### Shared Library Extension (`PaperLib/`)

- [`PaperLib/Analysis/UnivalentFunctions/Rogosinski.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/UnivalentFunctions/Rogosinski.lean): paper-independent proofs under standard Lean axioms of Jack's boundary lemma (`Complex.exists_real_ge_one_mul_deriv_eq_of_isMaxOn_norm`), circle mean-square integrals and finite Parseval bounds (`Complex.circleSquareMean`, `Complex.sum_norm_taylorCoeffZero_sq_mul_pow_le_circleSquareMean`), Littlewood's polynomial $L^2$ subordination lemma, and Rogosinski's partial-sum coefficient inequality (`Complex.IsSubordinate.sum_norm_taylorCoeffZero_sq_le`, `Complex.IsSubordinate.sum_Icc_norm_taylorCoeffZero_sq_le`), with sharpness witnesses.

### Paper Formalization (`Papers/arxiv_2406_13328/`)

- [`Papers/arxiv_2406_13328.lean`](Papers/arxiv_2406_13328/): paper root module exporting all public paper modules under `Papers.arxiv_2406_13328`.
- [`Defs.lean`](Papers/arxiv_2406_13328/Defs.lean): disk classes (`IsConvexOfOrderOn`, `IsStarlikeOfOrderOn`, `IsStarlikeOnClosed`, `IsCloseToConvexOfOrderOn`), the class $\mathcal{G}(\alpha)$ (`InClassGAlpha`, `InClassG`), extremal map `extremalTwo`, Taylor partial sums `sectionPoly`, and tail remainders `tailRemainder`.
- [`CharacteristicRoots.lean`](Papers/arxiv_2406_13328/CharacteristicRoots.lean): two-parameter characteristic functions `funcI`, `funcJ`, `funcK`, least positive roots `radiusConvex`, `radiusStarlike`, `radiusCloseToConvex`, and root/sign specifications (`radiusConvex_spec`, `radiusStarlike_spec`, `radiusCloseToConvex_spec`).
- [`SingleParamRoots.lean`](Papers/arxiv_2406_13328/SingleParamRoots.lean): single-parameter functions `funcI1`, `funcJ1`, `funcK1`, uniqueness on `[0, 1)` for `funcI1` and `funcK1`, closed form `radiusCloseToConvex_one_zero` ($1 - e^{-1}$), strict `(0, 1)` uniqueness for `funcJ1` (with `[0, 1)` disproof), and 4-decimal rational enclosures around `0.3578`, `0.5698`, and `0.6321`.
- [`CoeffBounds.lean`](Papers/arxiv_2406_13328/CoeffBounds.lean): Clunie–Parseval proof of Lemma 2.1 (`norm_taylorCoeffZero_le` for `α ≤ 2`), radial-integral extremal functions `extremalN` achieving equality (`exists_inClassGAlpha_norm_taylorCoeffZero_eq`), and `α = 3` counterexample (`not_norm_taylorCoeffZero_le_extremalTwo_three`).
- [`SubordinationBounds.lean`](Papers/arxiv_2406_13328/SubordinationBounds.lean): Lemma 2.2(a)–(b) (`norm_mul_deriv_deriv_div_add_le`, `isSubordinate_deriv_one_sub_cpow`), derivative/growth lower bounds (`one_sub_norm_rpow_le_norm_deriv`, `one_sub_norm_rpow_le_re_deriv`, `norm_ge_of_inClassGAlpha`), and univalence (`InClassGAlpha.isSchlicht` for `α ≤ 1`).
- [`QuotientSubordination.lean`](Papers/arxiv_2406_13328/QuotientSubordination.lean): Lemma 2.2(c) (`isSubordinate_dslope_extremalTwo` for `0 < α ≤ 2`, combining Hallenbeck–Ruscheweyh for `α ≤ 1` with Noshiro–Warschawski and the Miller–Mocanu boundary-ray argument for `1 < α ≤ 2`) and the `α = 100` disproof (`not_isSubordinate_dslope_extremalTwo_hundred`, `not_isSubordinate_dslope_extremalTwo_unrestricted`), supported by internal helper modules [`QuotientSubordinationMidpoint.lean`](Papers/arxiv_2406_13328/QuotientSubordinationMidpoint.lean), [`QuotientSubordinationPoly.lean`](Papers/arxiv_2406_13328/QuotientSubordinationPoly.lean), [`QuotientSubordinationNumerator.lean`](Papers/arxiv_2406_13328/QuotientSubordinationNumerator.lean), [`QuotientSubordinationRayLower.lean`](Papers/arxiv_2406_13328/QuotientSubordinationRayLower.lean), and [`QuotientSubordinationBoundary.lean`](Papers/arxiv_2406_13328/QuotientSubordinationBoundary.lean).
- [`LogDerivSubordination.lean`](Papers/arxiv_2406_13328/LogDerivSubordination.lean): Lemma 2.2(d) (`isSubordinate_logDerivNormalized` for `0 < α ≤ 1`), radial logarithmic derivative bounds (`one_add_alpha_mul_one_sub_norm_div_le_re_logDerivNormalized`, `norm_logDerivNormalized_le`), and `α = 2` counterexample (`not_isSubordinate_logDerivNormalized_extremalTwo_two`).
- [`TailAndSectionBounds.lean`](Papers/arxiv_2406_13328/TailAndSectionBounds.lean): Lemma 2.3 monotonicity of $S_1, S_2$ (`strictAntiOn_tailSeriesS1`, `strictAntiOn_tailSeriesS2`), Lemma 2.4 tail estimates (`norm_tailRemainder_le`, `norm_deriv_tailRemainder_le`, `norm_deriv_deriv_tailRemainder_le` for `α ≤ 2` + `α = 4` disproof), Lemma 2.5 Rogosinski bound (`rogosinski_sum_norm_taylorCoeffZero_sq_le`), and Lemma 2.6 derivative-ratio bound (`norm_deriv_sectionPoly_div_deriv_sub_one_le`).
- [`SmallSectionRadii.lean`](Papers/arxiv_2406_13328/SmallSectionRadii.lean): explicit $n = 2, 3$ radii ($\psi_1, \psi_2, \psi_5, \psi_6, \psi_9, \psi_{10}$), unit-disk (`β = 0`) theorems, corrected $\psi_2$ (`psi2True`), and compiling counterexamples for the $n = 2, 3$ statement discrepancies.
- [`RadiiTheorems.lean`](Papers/arxiv_2406_13328/RadiiTheorems.lean): Theorem 3.1 & Corollary 3.1 (`isConvexOfOrderOn_sectionPoly`, `isConvexOn_sectionPoly`), Theorem 3.2 & Corollary 3.2 (`isStarlikeOfOrderOn_sectionPoly`, `isStarlikeOn_sectionPoly`), Theorem 3.3 & Corollary 3.3 (`isCloseToConvexOfOrderOn_sectionPoly`, `isCloseToConvexOn_sectionPoly`), joint non-vacuity witnesses (`extremalTwo_half_radii_nonvacuous`, `extremalTwo_one_joint_radii_nonvacuous`), and Section 1 close-to-convexity quantifier counterexample.
- [`SectionInequalities.lean`](Papers/arxiv_2406_13328/SectionInequalities.lean): Theorem 3.4 (`norm_dslope_sectionPoly_div_dslope_sub_one_le`, `norm_sectionPoly_div_sub_one_le`), Theorem 3.5 (`re_deriv_sectionPoly_pos_of_le`, `isCloseToConvexOn_sectionPoly_of_ge_seventeen` for $n \ge 17$), Theorem 3.6 (`isStarlikeOnClosed_sectionPoly_of_ge_ten`, `isStarlikeOn_sectionPoly_of_ge_ten` for $n \ge 10$), joint witness `extremalTwo_one_sectionInequalities_witness`, and Theorem 3.4 proof-typo counterexample.

## Main Source-to-Lean Correspondence

| Paper Item | Compiled Location (`maing.tex`) | Primary Lean Declarations (`Papers.arxiv_2406_13328.*`) |
| :--- | :--- | :--- |
| Definitions ($\mathcal{G}(\alpha)$, $s_n$, $\sigma_n$) | Section 1, Eqs. (1.4), (1.5) (`L55-90`) | `IsConvexOfOrderOn`, `IsStarlikeOfOrderOn`, `IsCloseToConvexOfOrderOn`, `InClassGAlpha`, `sectionPoly`, `tailRemainder` |
| Lemma 2.1 | Section 2, Lemma 2.1 (`L100-105`) | `norm_taylorCoeffZero_le`, `exists_inClassGAlpha_norm_taylorCoeffZero_eq` |
| Lemma 2.2(a)--(d) | Section 2, Lemma 2.2, Eqs. (2.6)–(2.9) (`L107-115`) | `norm_mul_deriv_deriv_div_add_le`, `isSubordinate_deriv_one_sub_cpow`, `isSubordinate_dslope_extremalTwo`, `not_isSubordinate_dslope_extremalTwo_hundred`, `isSubordinate_logDerivNormalized` |
| Lemma 2.3 | Section 2, Lemma 2.3 (`L117-131`) | `antitoneOn_tailSeriesS1`, `strictAntiOn_tailSeriesS1`, `antitoneOn_tailSeriesS2`, `strictAntiOn_tailSeriesS2` |
| Lemma 2.4 | Section 2, Lemma 2.4, Eqs. (2.10)–(2.12) (`L133-148`) | `norm_tailRemainder_le`, `norm_deriv_tailRemainder_le`, `norm_deriv_deriv_tailRemainder_le` |
| Lemma 2.5 | Section 2, Lemma 2.5 (`L150-153`) | `rogosinski_sum_norm_taylorCoeffZero_sq_le` |
| Lemma 2.6 | Section 2, Lemma 2.6 (`L156-159`) | `norm_deriv_sectionPoly_div_deriv_sub_one_le` |
| Theorem 3.1 & Corollary 3.1 | Section 3.1, Theorem 3.1 & Corollary 3.1 (`L168-256`) | `isConvexOfOrderOn_sectionPoly`, `isConvexOn_sectionPoly`, `isConvexOfOrderOn_sectionPoly_two`, `isConvexOfOrderOn_sectionPoly_three`, `existsUnique_root_funcI1_Ico`, `radiusConvex_one_zero_bounds` |
| Theorem 3.2 & Corollary 3.2 | Section 3.1, Theorem 3.2 & Corollary 3.2 (`L262-369`) | `isStarlikeOfOrderOn_sectionPoly`, `isStarlikeOn_sectionPoly`, `isStarlikeOfOrderOn_sectionPoly_two`, `isStarlikeOfOrderOn_sectionPoly_three`, `existsUnique_root_funcJ1_Ioo`, `radiusStarlike_one_zero_bounds` |
| Theorem 3.3 & Corollary 3.3 | Section 3.1, Theorem 3.3 & Corollary 3.3 (`L373-422`) | `isCloseToConvexOfOrderOn_sectionPoly`, `isCloseToConvexOn_sectionPoly`, `isCloseToConvexOfOrderOn_sectionPoly_two`, `isCloseToConvexOfOrderOn_sectionPoly_three`, `radiusCloseToConvex_one_zero`, `radiusCloseToConvex_one_zero_bounds` |
| Theorem 3.4 | Section 3.2, Theorem 3.4, Eq. (3.29) (`L426-494`) | `norm_dslope_sectionPoly_div_dslope_sub_one_le`, `norm_sectionPoly_div_sub_one_le` |
| Theorem 3.5 | Section 3.2, Theorem 3.5 (`L511-531`) | `re_deriv_sectionPoly_pos_of_le`, `isCloseToConvexOn_sectionPoly_of_ge_seventeen` |
| Theorem 3.6 | Section 3.2, Theorem 3.6 (`L546-576`) | `isStarlikeOnClosed_sectionPoly_of_ge_ten`, `isStarlikeOn_sectionPoly_of_ge_ten` |

## Verification

On frozen `HEAD` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build PaperLib.Analysis.UnivalentFunctions.Rogosinski
lake exe runLinter --no-build PaperLib.Analysis.UnivalentFunctions.Rogosinski
lake exe module-system Papers.arxiv_2406_13328 PaperLib.Analysis.UnivalentFunctions.Rogosinski
lake exe axioms --module Papers.arxiv_2406_13328
lake exe axioms --module PaperLib.Analysis.UnivalentFunctions.Rogosinski
```

## Formalization Notes

All references below cite the compiled LaTeX source `maing.tex` of `arXiv:2406.13328v2` (Prachi Prajna Dash, Jugal Kishore Prajapat, Naveen Kumari, *"Radii for sections of functions convex in one direction"*). Every discrepancy listed below is paired with a compiling counterexample and a sharp repair in Lean 4 under standard Lean axioms.

### 1. Universal vs. Existential Quantifiers in the Close-to-Convexity Prose (`maing.tex:61`)

- **Compiled statement**: In Section 1 (`maing.tex:61`), the text writes that *"For every convex function $\psi$, a close-to-convex function $f \in \mathcal{A}$ satisfies the inequality $\Re(e^{i\theta} f'(z)/\psi'(z)) > 0$ for all $\theta \in \mathbb{R}$"*, and similarly for order $\beta$: *"$\Re(e^{i\theta} f'(z)/\psi'(z)) > \beta$ for all $\theta \in \mathbb{R}$"*.
- **Counterexample**: Even for $f = \mathrm{id}$, choosing $\psi = \mathrm{id}$, $\theta = \pi$, and $z = 0$ gives $\Re(e^{i\pi} f'(0)/\psi'(0)) = -1 < 0$, proved in `Papers.arxiv_2406_13328.not_forall_theta_re_exp_I_mul_deriv_div_pos` ([`RadiiTheorems.lean`](Papers/arxiv_2406_13328/RadiiTheorems.lean)).
- **Formalization**: `IsCloseToConvexOfOrderOn` in [`Defs.lean`](Papers/arxiv_2406_13328/Defs.lean) uses the standard existential condition (`∃ ψ θ, IsConvexOn ψ r ∧ ...`), matching the rest of the paper.

### 2. Omitted Upper Parameter Bounds in Section 2 (`maing.tex:100-148`)

- **Lemma 2.1 (`maing.tex:100-105`)**: States $|a_n| \le \alpha / (n(n-1))$ ($n \ge 2$) for $f \in \mathcal{G}(\alpha)$ without restricting $\alpha \le 2$ (which is required in Obradović–Ponnusamy–Wirths [11]). For $\alpha = 3$, $f_{2,3}(z) = (1 - (1 - z)^4)/4 \in \mathcal{G}(3)$ has $|a_3| = 1 > 1/2 = 3/(3 \cdot 2)$, proved in `not_norm_taylorCoeffZero_le_extremalTwo_three` ([`CoeffBounds.lean`](Papers/arxiv_2406_13328/CoeffBounds.lean)). Repaired in `norm_taylorCoeffZero_le` under `α ≤ 2`.
- **Lemma 2.2(c) (Eq. (2.8), `maing.tex:112`)**: States the quotient subordination $f(z)/z \prec q_\alpha(z) = (1 - (1 - z)^{1+\alpha})/((1+\alpha)z)$ for $f \in \mathcal{G}(\alpha)$ without an upper parameter bound on $\alpha > 0$. While the subordination holds for $0 < \alpha \le 2$ (using Hallenbeck–Ruscheweyh for $0 < \alpha \le 1$, and Noshiro–Warschawski univalence together with the Miller–Mocanu boundary-ray estimate for $1 < \alpha \le 2$; Section 3 uses $\alpha = 1$ in Theorem 3.4), it fails for large $\alpha$. At $\alpha = 100$, the polynomial $f \in \mathcal{G}(100)$ with $f'(z) = (1 - z)^{95}(1 + z)^5$ forces any witnessing Schwarz map $\omega$ with $f(z)/z = q_{100}(\omega(z))$ to satisfy $\sum_{k=1}^3 |\omega_k|^2 = 37755049/36000000 > 1$, contradicting Rogosinski's inequality; this is proved in `not_isSubordinate_dslope_extremalTwo_hundred` and `not_isSubordinate_dslope_extremalTwo_unrestricted` ([`QuotientSubordination.lean`](Papers/arxiv_2406_13328/QuotientSubordination.lean)). Repaired in `isSubordinate_dslope_extremalTwo` under `0 < α ≤ 2`.
- **Lemma 2.2(d) (Eq. (2.9), `maing.tex:113`)**: States the logarithmic-derivative subordination $z f'(z)/f(z) \prec (1 + \alpha)(1 - z)/(1 + \alpha - z)$ without explicitly displaying $\alpha \in (0, 1]$ (all theorems in Section 3 assume $\alpha \in (0, 1]$). At $\alpha = 2$, $f_{2,2} \in \mathcal{G}(2)$ has $\Re(z f_{2,2}'(z)/f_{2,2}(z)) < 0$ at $z = 4/5 + i/2 \in \mathbb{D}$, whereas $\Re(3(1 - w)/(3 - w)) > 0$ on $\mathbb{D}$, proved in `not_isSubordinate_logDerivNormalized_extremalTwo_two` ([`LogDerivSubordination.lean`](Papers/arxiv_2406_13328/LogDerivSubordination.lean)). Repaired in `isSubordinate_logDerivNormalized` under `0 < α ≤ 1`.
- **Lemma 2.4 (Eqs. (2.10)–(2.12), `maing.tex:133-140`)**: Derives the tail bounds from Lemma 2.1 without restricting $\alpha \le 2$. At $\alpha = 4$, $n = 2$, and $z = 1/10$, $f_{2,4} \in \mathcal{G}(4)$ violates all three inequalities (2.10)–(2.12), proved in `not_tailRemainder_bounds_extremalTwo_four` ([`TailAndSectionBounds.lean`](Papers/arxiv_2406_13328/TailAndSectionBounds.lean)). Repaired in `norm_tailRemainder_le`, `norm_deriv_tailRemainder_le`, and `norm_deriv_deriv_tailRemainder_le` under `α ≤ 2`. (In addition, Lemma 2.5 at `maing.tex:152` prints the dummy summation index $\sum_{n=1}^n |c_n|^2$ in place of $\sum_{k=1}^n |c_k|^2$, formalized cleanly in `rogosinski_sum_norm_taylorCoeffZero_sq_le`.)

### 3. Section 3.1 Proof Formula for $\psi_2$ and $n = 2, 3$ Unit-Disk Claims (`maing.tex:188-398`, Figs. 1–2)

- **Formula for $\psi_2(\alpha, \beta)$ and $\alpha$-threshold (`maing.tex:195, 205, 207`, Figure 1)**: The displayed formula for $\psi_2(\alpha, \beta)$ omits the factor $\alpha^2$ inside the first term under the square root, printing $(2-\beta)^2$ instead of $\alpha^2(2-\beta)^2$ (`psi2Paper` vs. `psi2True`), and consequently prints the threshold $\alpha \le 0.5376$ (marked `(0.5376, 1)` on Figure 1) instead of $\alpha \le 2/7$ (`rho2True_lt_one_iff`). At $\alpha = 1/2$, $f_{2,1/2} \in \mathcal{G}(1/2)$ satisfies $\psi_{2,\mathrm{paper}}(1/2, 0) > 1$, yet $\psi_{2,\mathrm{true}}(1/2, 0) = 2/3 < 1$ and $s_3(z; f_{2,1/2})$ fails convexity on $\mathbb{D}$ at $z = 9/10$ (`not_isConvexOn_sectionPoly_three_ball_one_extremalTwo_half` in [`SmallSectionRadii.lean`](Papers/arxiv_2406_13328/SmallSectionRadii.lean)). Repaired via `psi2True`, `isConvexOfOrderOn_sectionPoly_three`, and `isConvexOn_sectionPoly_three_ball_one` (`α ≤ 2 / 7`).
- **Unit-disk claims of order $\beta > 0$ for $s_2$ and $s_3$ (`maing.tex:188, 280, 299, 389, 397`, Figure 2)**: The proofs of Theorems 3.1–3.3 specialize $\psi_1, \psi_5, \psi_6, \psi_9, \psi_{10}$ at $\beta = 0$ to obtain $\rho_1 = 1/(2\alpha)$, $\rho_5 = 1/\alpha$, $\rho_6 = \sqrt{1 + 2/\alpha} - 1$, $\rho_9 = 1/\alpha$, and $\rho_{10} = \sqrt{1 + 2/\alpha} - 1$, and then conclude that $s_2$ or $s_3$ has the property *of order $\beta$* on $\mathbb{D}$ (when $\alpha \le 1/2$, $\alpha \le 1$, or $\alpha \le 2/3$, respectively). As also visible in Figure 2 where the $\beta > 0$ curves lie strictly below $\beta = 0$, the unit-disk conclusions hold for $\beta = 0$ (`isConvexOn_sectionPoly_two_ball_one`, `isStarlikeOn_sectionPoly_two_ball_one`, `isStarlikeOn_sectionPoly_three_ball_one`, `isCloseToConvexOn_sectionPoly_two_ball_one`, `isCloseToConvexOn_sectionPoly_three_ball_one`), while failing on $\mathbb{D}$ for $\beta > 0$:
  - $s_2$ convexity of order $1/2$ at $\alpha = 1/2$, $z = 9/10$: `not_isConvexOfOrderOn_sectionPoly_two_ball_one`.
  - $s_2$ starlikeness of order $1/2$ at $\alpha = 1$, $z = 9/10$: `not_isStarlikeOfOrderOn_sectionPoly_two_ball_one`.
  - $s_3$ starlikeness of order $1/2$ at $\alpha = 2/3$, $z = 19/20$: `not_isStarlikeOfOrderOn_sectionPoly_three_ball_one`.
  - $s_2$ close-to-convexity of order $1/2$ at $\alpha = 1$, $z = 9/10$: `not_isCloseToConvexOfOrderOn_sectionPoly_two_ball_one`.
  - $s_3$ close-to-convexity of order $19/20$ at $\alpha = 2/3$, $z = 99/100$: `not_isCloseToConvexOfOrderOn_sectionPoly_three_ball_one`.
  The sharp order-$\beta$ results on the $\beta$-dependent disks of radius $\psi_1, \psi_5, \psi_6, \psi_9, \psi_{10}$ are proved in [`SmallSectionRadii.lean`](Papers/arxiv_2406_13328/SmallSectionRadii.lean).
- **Auxiliary $\alpha$-monotonicity in Theorems 3.1 and 3.2 (`maing.tex:241-249, 343-362`)**: The general-$n$ proofs of Theorems 3.1 and 3.2 are completed in [`RadiiTheorems.lean`](Papers/arxiv_2406_13328/RadiiTheorems.lean) directly via the algebraic identities relating $\psi_4 - \beta$ to $-I_{\alpha,\beta}$ and $\psi_8 - \beta$ to $J_{\alpha,\beta}$, avoiding the unproved intermediate monotonicity claims for $\partial\psi_4/\partial\alpha$ and $\partial\psi_8/\partial\alpha$.

### 4. Corollary 3.2 Root Uniqueness Interval (`maing.tex:367`)

- **Compiled statement**: Corollary 3.2 describes $\rho_{\mathcal{S}_1^*} \approx 0.5698$ as the unique root of $J(\rho) = \rho - \rho^2 + (2 - 3\rho)\ln(1 - \rho) = 0$ in $[0, 1)$.
- **Counterexample**: Since $J(0) = 0$ (`funcJ1_zero`), the interval $[0, 1)$ contains both $0$ and `radiusStarlike 1 0` (`not_existsUnique_root_funcJ1_Ico` in [`SingleParamRoots.lean`](Papers/arxiv_2406_13328/SingleParamRoots.lean)).
- **Formalization**: Root uniqueness holds strictly on `(0, 1)`, proved in `existsUnique_root_funcJ1_Ioo` ([`SingleParamRoots.lean`](Papers/arxiv_2406_13328/SingleParamRoots.lean)).

### 5. Section 3.2 Proof Identities in Theorem 3.4 (`maing.tex:435, 461`)

- **Compiled statement**: In the proof of Theorem 3.4, the expansion of $z/f(z) = 1 + b_1 z + b_2 z^2 + \dots$ prints $b_2 = a_2^2 + a_3$ (`maing.tex:435`) instead of $b_2 = a_2^2 - a_3$, and Eq. (3.33) (`maing.tex:461`) prints $|e_n| = (n + 1)|a_{n+1}|$ instead of $|e_n| = |a_{n+1}|$.
- **Counterexample**: For $f = f_{2, 1/2} \in \mathcal{G}$ and $n = 2$, the Lean proof `extremalTwo_half_quotient_coeff_counterexample` ([`SectionInequalities.lean`](Papers/arxiv_2406_13328/SectionInequalities.lean)) verifies $b_2 = 5/48 \ne 1/48 = a_2^2 + a_3$ and $|e_2| = 1/24 \ne 1/8 = 3|a_3|$. Theorem 3.4 itself (`norm_dslope_sectionPoly_div_dslope_sub_one_le`, `norm_sectionPoly_div_sub_one_le`) holds as stated and is proved cleanly. (In the surrounding prose, `maing.tex:470` prints $|d_m|$ for $|b_m|$, and `maing.tex:560, 575` round $\sin^{-1}(0.5698/(2 - 0.5698^2)) \approx 19.883729^\circ$ vs. $70.116271^\circ$; our proofs in Theorem 3.6 verify the exact rational circle bounds directly.)
