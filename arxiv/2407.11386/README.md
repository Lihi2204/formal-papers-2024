# Exponential Tilting of Sub-Weibull Distributions (`arXiv:2407.11386v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source `exp_tilt.tex` of
F. William Townes, *"Exponential tilting of subweibull distributions"*, `arXiv:2407.11386v1`.

1. **Open-interval finiteness hypothesis in two-sided Laplace uniqueness (`exp_tilt.tex`, Section 2,
   Lemma 1, lines 52–55, `arXiv:2407.11386v1`)**:
   - *Statement discrepancy*: The display of Lemma 1 states that if
     $\mathcal{L}_X(t) = \mathcal{L}_Y(t)$ for all $t$ in a nonempty open interval
     $(a, b) \subset \mathbb{R}$, then $X \overset{d}{=} Y$, without explicitly assuming
     $\mathcal{L}_X(t) < \infty$ on $(a, b)$ (although the following sentence notes that the lemma
     characterizes distributions with at least one light tail).
   - *Counterexample*: Taking $X \sim \mathrm{Exp}(1)$ and $Y \sim \mathrm{Exp}(2)$ on
     $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$, both extended two-sided Laplace transforms equal
     $+\infty$ (`⊤`)—and both Bochner two-sided Laplace transforms evaluate to `0`—for every
     $t \in (-3, -2)$, whereas $\mathrm{Exp}(1)$ and $\mathrm{Exp}(2)$ are not identically
     distributed (`Papers.arxiv_2407_11386.eLaplaceTransform_expMeasure_eq_top` and
     `Papers.arxiv_2407_11386.laplace_unique_counterexample` in
     [`Papers/arxiv_2407_11386/Laplace.lean`](Papers/arxiv_2407_11386/Laplace.lean)).
   - *Repaired formalization*: Adding finiteness $\mathcal{L}_X(t) < \infty$ (equivalently
     integrability of $\omega \mapsto \exp(-t X(\omega))$) on $(a, b)$ yields $X \overset{d}{=} Y$
     (`Papers.arxiv_2407_11386.identDistrib_of_eLaplaceTransform_eqOn` and
     `Papers.arxiv_2407_11386.identDistrib_of_laplaceTransform_eqOn` in
     [`Papers/arxiv_2407_11386/Laplace.lean`](Papers/arxiv_2407_11386/Laplace.lean)).

2. **Laplace-domain existence condition $\mathcal{L}_X(-\theta) < \infty$ in non-sub-Weibull tail
   preservation (`exp_tilt.tex`, Section 4, Theorem 4.1 part (3),
   lines 371–383 and 411, `arXiv:2407.11386v1`)**:
   - *Statement discrepancy*: Theorem 4.1 begins with "Let $\theta$ be
     any real number" and states in part (3) that if $X \sim F$ is not $q$-sub-Weibull ($q > 1$),
     then $Z \sim F_\theta$ is also not $q$-sub-Weibull, with proof note "(3) This is a direct
     corollary of (1) obtained in the case of $R_q = 0$." Unlike parts (1) and (2)—where $X$ is
     $q$-sub-Weibull ($q > 1$) or strictly $q$-sub-Weibull ($q \ge 1$), which forces
     $\mathcal{L}_X(-\theta) < \infty$ for all $\theta \in \mathbb{R}$—a non-$q$-sub-Weibull
     random variable $X$ need not have $\mathcal{L}_X(-\theta) < \infty$ for every $\theta \in
     \mathbb{R}$. Furthermore, part (1) requires $R_q > 0$, so part (3) does not follow by
     setting $R_q = 0$ in part (1).
   - *Counterexample*: For $X \sim \mathrm{Exp}(1)$ and $q = 2$, $X$ is not $2$-sub-Weibull
     ($R_2 = 0$), and at $\theta = 2$ we have $\mathcal{L}_X(-2) = \infty$
     (`Papers.arxiv_2407_11386.expMeasure_one_not_subweibull_two_and_tilt_undef` in
     [`Papers/arxiv_2407_11386/ExponentialTilting.lean`](Papers/arxiv_2407_11386/ExponentialTilting.lean)), so no
     exponentially tilted probability distribution $F_2$ exists (and totalized tilting collapses to
     the zero measure, `Papers.arxiv_2407_11386.tiltedMeasure_expMeasure_one_two_eq_zero_and_isSubweibull`).
   - *Repaired formalization*: Under the Definition 4.1 existence condition
     $\mathcal{L}_X(-\theta) < \infty$ (i.e., $\omega \mapsto \exp(\theta X(\omega))$ is
     $\mu$-integrable), tilting duality $(F_\theta)_{-\theta} = F$
     (`Papers.arxiv_2407_11386.tiltedMeasure_tiltedMeasure_neg`) combined with part (1) applied
     to $Z \sim F_\theta$ at parameter $-\theta$ proves that $Z$ is not $q$-sub-Weibull
     (`Papers.arxiv_2407_11386.not_isSubweibull_tiltedMeasure` and
     `Papers.arxiv_2407_11386.not_isSubweibull_expTiltedLaw` in
     [`Papers/arxiv_2407_11386/ExponentialTilting.lean`](Papers/arxiv_2407_11386/ExponentialTilting.lean)).

## Source & Attribution

- **Title**: *Exponential tilting of subweibull distributions*
- **Author(s)**: F. William Townes
- **Copyright**: Copyright © 2024 F. William Townes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.11386 (`arXiv:2407.11386v1`); *Transactions on Machine Learning Research* (2025) 2835–8856
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization covers all definitions, lemmas, propositions, corollaries, and theorems in the compiled LaTeX source `exp_tilt.tex` (`arXiv:2407.11386v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 — Two-Sided Laplace Transforms**: Extended (`ℝ≥0∞`-valued) and Bochner (`ℝ`-valued) two-sided Laplace transforms, open-interval law uniqueness (`identDistrib_of_eLaplaceTransform_eqOn`, `identDistrib_of_laplaceTransform_eqOn`, building on the general open-interval moment-generating function uniqueness theorem `ProbabilityTheory.identDistrib_of_mgf_eqOn_Ioo` in [`PaperLib/Probability/Moments/TwoSidedLaplace.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Moments/TwoSidedLaplace.lean)), and a heavy-tail uniqueness counterexample when finiteness on `(a, b)` is omitted.
- **Section 3 — Sub-Weibull Random Variables**: Sub-Weibull, strictly sub-Weibull, and broadly sub-Weibull random variables (`IsSubweibull`, `IsStrictlySubweibull`, `IsBroadlySubweibull`), extended nonnegative radius of convergence (`subweibullRadius`), conditional decomposition into negative and nonnegative parts (`isSubweibull_iff_cond_neg_and_nonneg`, `subweibullRadius_eq_min_cond_neg_nonneg`), equivalence of tail decay, absolute moment growth, and local exponential moment bounds (`isSubweibull_tfae`), asymptotic `limsup` tail and moment criteria (`cor_subweibull_tfae`), strictness at smaller exponents `r ∈ (0, q)`, bounded random variables, propagation of non-sub-Weibull tails, and complete classification of Poisson (`Po(ℝ, r)`) and exponential (`expMeasure r`) distributions.
- **Section 4 — Exponential Tilting**: Exponentially tilted measures and pushforward distributions (`tiltedMeasure`, `expTiltedLaw`) via `MeasureTheory.Measure.tilted`, cumulative distribution formula (`expTiltedLaw_Iic`), tilting duality under `θ ↦ -θ` (`tiltedMeasure_tiltedMeasure_neg`), light-tail tilting intervals `(-S, T)` with sub-exponentiality and shifted MGF formula (`expTiltedLaw_subexponential_and_mgf`), preservation of nonnegative sub-Weibull tails and radii for `q > 1` (`subweibullRadius_tiltedMeasure_nonneg`, `isSubweibull_tiltedMeasure_nonneg`), general preservation of sub-Weibull tails and radii for `q > 1` (`isSubweibull_tiltedMeasure`, `subweibullRadius_tiltedMeasure`), preservation of strict sub-Weibull tails for `q ≥ 1` (`isStrictlySubweibull_tiltedMeasure`), and preservation of non-sub-Weibull tails for `q > 1` under `ℒ_X(-θ) < ∞` (`not_isSubweibull_tiltedMeasure`).

## Section-to-Module Mapping

| Paper Section & Statements | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Definition 2.1, Lemma 1) | [`Papers/arxiv_2407_11386/Laplace.lean`](Papers/arxiv_2407_11386/Laplace.lean) & [`PaperLib/Probability/Moments/TwoSidedLaplace.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Moments/TwoSidedLaplace.lean) | `eLaplaceTransform`, `laplaceTransform`, `identDistrib_of_eLaplaceTransform_eqOn`, `identDistrib_of_laplaceTransform_eqOn`, `laplace_unique_counterexample` |
| Section 3 (Definitions 3.1–3.2, Lemma 2, Proposition 3.1) | [`Papers/arxiv_2407_11386/Subweibull.lean`](Papers/arxiv_2407_11386/Subweibull.lean) | `IsSubweibull`, `IsStrictlySubweibull`, `IsBroadlySubweibull`, `subweibullRadius`, `isSubweibull_iff_cond_neg_and_nonneg`, `subweibullRadius_eq_min_cond_neg_nonneg`, `isSubweibull_tfae` |
| Section 3 (Corollaries 1–4, Proposition 3.2) | [`Papers/arxiv_2407_11386/SubweibullHierarchy.lean`](Papers/arxiv_2407_11386/SubweibullHierarchy.lean) | `cor_subweibull_tfae`, `isStrictlySubweibull_of_isSubweibull_of_lt`, `isStrictlySubweibull_of_ae_bdd`, `not_isSubweibull_of_not_isStrictlySubweibull`, `isSubweibull_map_cast_poissonMeasure_iff`, `isBroadlySubweibull_expMeasure` |
| Section 4 (Definition 4.1, Proposition 4.1, Lemma 3, Theorem 4.1) | [`Papers/arxiv_2407_11386/ExponentialTilting.lean`](Papers/arxiv_2407_11386/ExponentialTilting.lean) | `tiltedMeasure`, `expTiltedLaw`, `tiltedMeasure_tiltedMeasure_neg`, `expTiltedLaw_subexponential_and_mgf`, `subweibullRadius_tiltedMeasure_nonneg`, `subweibullRadius_tiltedMeasure`, `isSubweibull_tiltedMeasure`, `isStrictlySubweibull_tiltedMeasure`, `not_isSubweibull_tiltedMeasure` |
| Umbrella export | [`Papers/arxiv_2407_11386.lean`](Papers/arxiv_2407_11386/) | Re-exports all modules in `Papers.arxiv_2407_11386` |
