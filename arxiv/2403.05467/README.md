# Formalization of arXiv:2403.05467

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
**On the Set of Possible Minimizers of a Sum of Convex Functions** (`arXiv:2403.05467`).

## Formalization Notes

All items below refer strictly to the compiled LaTeX source `main.tex`
(`arXiv:2403.05467v1`, submitted 2024-03-08) up to `\end{document}` (line 766).

### 1. Sign inversion in the geometric ball reformulation (Section 2, Eq. (4), line 276)

- **Source location**: `main.tex`, line 276 (Eq. (4), inside the proof of Lemma 2.2).
- **Note**: Eq. (4) prints the ball center as
  $\frac{L+\mu}{2}(x^\star - x)$, writing
  $\|g - \frac{L+\mu}{2}(x^\star - x)\| \le \frac{L-\mu}{2}\|x^\star - x\|$, whereas matching
  Eq. (3) requires $\|g - \frac{L+\mu}{2}(x - x^\star)\| \le \frac{L-\mu}{2}\|x - x^\star\|$.
  Notice that Propositions 3.1 and 3.2 (lines 312 and 377) already use $(x^\star - x_i^\star)$,
  matching the corrected formula.
- **Counterexample**: `Papers.arxiv_2403_05467.erratum_eq_geom_sign_counterexample`
  (`Papers/arxiv_2403_05467/Prelim.lean`) constructs $\mu = 1, L_0 = 3, x^\star = 0, x = 1,
  g = 2$, and $f(y) = \|y\|^2 \in \mathcal{M}_{1,3}(0)$ on `EuclideanSpace ℝ (Fin 1)` with
  $g \in \partial f(x)$, violating the printed center inequality.
- **Amended formalization**: `Papers.arxiv_2403_05467.lem_2_2_geom_ball`
  (`Optimization.interpolableMinCond_coe_iff_ball`).

### 2. Focal point subscript typo (Section 3, line 436)

- **Source location**: `main.tex`, line 436.
- **Note**: The focal point $x_f$ is printed as
  $x_f = \frac{\mu_1}{\mu_1+\mu_2} x_1^\star + \frac{\mu_1}{\mu_1+\mu_2} x_2^\star$ with $\mu_1$
  repeated in the second numerator; the minimizer of $\frac{\mu_1}{2}\|x - x_1^\star\|^2 +
  \frac{\mu_2}{2}\|x - x_2^\star\|^2$ is
  $x_f = \frac{\mu_1}{\mu_1+\mu_2} x_1^\star + \frac{\mu_2}{\mu_1+\mu_2} x_2^\star$.
- **Counterexample**: `Papers.arxiv_2403_05467.erratum_focal_point_typo_counterexample`
  (`Papers/arxiv_2403_05467/TwoNonsmooth.lean`) on `EuclideanSpace ℝ (Fin 1)` with
  $\mu_1 = 1, \mu_2 = 2, x_1^\star = 0, x_2^\star = 1, B = \frac{2}{3}$ shows the printed formula
  evaluates to $\frac{1}{3}$ and violates $\mu_2 \|x_f - x_2^\star\| \le B$, whereas the corrected
  weighted average $\frac{2}{3}$ achieves equality.
- **Amended formalization**: `Papers.arxiv_2403_05467.prop_3_3_nonempty_iff` and
  `Papers.arxiv_2403_05467.thm_3_4_focal_distance_bound_repaired`.

### 3. Missing $-g \in \partial f_2(x^\star)$ coupling in Proposition 3.3 and Theorem 3.4 (Section 3, lines 448–540)

- **Source location**: `main.tex`, Proposition 3.3 (lines 448–464) and Theorem 3.4 (lines 531–539).
- **Note**: Both statements ask for $f_1 \in \mathcal{M}_{\mu_1,\infty}(x_1^\star)$,
  $f_2 \in \mathcal{M}_{\mu_2,\infty}(x_2^\star)$ with $x^\star \in \argmin(f_1 + f_2)$ and
  $\|g\| \le B$ for *some* $g \in \partial f_1(x^\star)$, omitting the requirement
  $-g \in \partial f_2(x^\star)$. Because $\partial f_1(x^\star)$ can be multi-valued when $f_1$ is
  nonsmooth, $f_1$ may simultaneously possess an optimality subgradient $g' \in \partial f_1(x^\star)$
  with $-g' \in \partial f_2(x^\star)$ and $\|g'\| > B$, together with an unrelated smaller
  subgradient $g \in \partial f_1(x^\star)$ satisfying $\|g\| \le B$. Under the printed condition,
  both the characterization of Proposition 3.3 and the distance bound of Theorem 3.4 fail.
- **Counterexample**: `Papers.arxiv_2403_05467.erratum_prop3_and_thm1_missing_neg_subgrad_counterexample`
  (`Papers/arxiv_2403_05467/TwoNonsmooth.lean`) on `EuclideanSpace ℝ (Fin 1)` takes
  $\mu_1 = \mu_2 = 1, x_1^\star = 0, x_2^\star = 2, B = 1, x^\star = 0$,
  $f_1(x) = \frac{1}{2}\|x\|^2 + 2\max(0, x_0) \in \mathcal{M}_{1,\infty}(0)$, and
  $f_2(x) = \frac{1}{2}\|x - 2\|^2 \in \mathcal{M}_{1,\infty}(2)$. Then $x^\star = 0$ minimizes
  $f_1 + f_2$ (witnessed by $2 \in \partial f_1(0)$ and $-2 \in \partial f_2(0)$), and
  $0 \in \partial f_1(0)$ has $\|0\| \le 1$, yet $\mu_2\|x^\star - x_2^\star\| = 2 > 1 = B$ and
  $\|x^\star - x_f\|^2 = 1 > \min(0, 1/4)$ fail both Proposition 3.3 and Theorem 3.4.
- **Amended formalization**: `Papers.arxiv_2403_05467.prop_3_3_two_nonsmooth_repaired` and
  `Papers.arxiv_2403_05467.thm_3_4_focal_distance_bound_repaired` add `-g ∈ ∂f₂(xStar)`.

### 4. Sign inversion in ball expansion and sum-of-squares identities (Section 5, lines 710–750)

- **Source location**: `main.tex`, Section 5:
  - Proof of Theorem 5.1: Eq. (14) (line 710) and the subsequent sum-of-squares display (lines 714–715).
  - Proof of Theorem 5.2: Eq. (16) (line 740), Eq. (17) (line 744), and the subsequent sum-of-squares display (lines 748–750).
- **Note**: With $\bar{x} = 0$, expanding $\|x_i^\star\|^2 - 1 = \|x^\star - (x^\star - x_i^\star)\|^2 - 1 \le 0$
  gives $\|x^\star - x_i^\star\|^2 + \|x^\star\|^2 - 2\langle x^\star - x_i^\star, x^\star\rangle - 1 \le 0$.
  In the proof of Theorem 5.1, Eq. (14) instead prints $+2\langle x^\star - x_i^\star, x^\star\rangle$,
  and the subsequent sum-of-squares display (lines 714–715) flips the relative sign
  (`+ √α(κ+1) ∑(xStar - xᵢStar)` instead of `-`). Likewise, in the proof of Theorem 5.2, Eqs. (16)
  and (17) print $+2\langle x^\star - x_i^\star, x^\star\rangle$ and
  $+2\langle x^\star - x_m^\star, x^\star\rangle$, and the subsequent sum-of-squares display
  (lines 748–750) flips the relative sign
  (`+ 2κ xStar + (κ+1)(xStar - x_mStar) + (κ+1)(xStar - xᵢStar)` instead of `- 2κ xStar + ...`).
  Both Theorems 5.1 and 5.2 themselves remain true as stated (provided $m \ge 1$ in Theorem 5.1
  and $m \ge 2$ in Theorem 5.2) when proved using the corrected sign.
- **Counterexample**: `Papers.arxiv_2403_05467.erratum_ball_bound_sign_counterexample`
  (`Papers/arxiv_2403_05467/BallBounds.lean`) on `EuclideanSpace ℝ (Fin 1)` with $\mu = 1, L = 3,
  \bar{x} = 0, x_0^\star = 0, x_1^\star = 1, x^\star = \frac{3}{4}$ violates the printed
  ball-expansion inequality in Eq. (14) of Theorem 5.1 and Eqs. (16)–(17) of Theorem 5.2
  ($\frac{5}{4} > 0$), the printed sum-of-squares inequality in Theorem 5.1 ($\frac{1}{4} > 0$),
  and the printed sum-of-squares inequality in Theorem 5.2 ($\frac{1}{12} > 0$).
- **Amended formalization**: `Papers.arxiv_2403_05467.thm_5_1_ball_bound_smooth` and
  `Papers.arxiv_2403_05467.thm_5_2_ball_bound_one_nonsmooth` prove both bounds cleanly via the
  corrected expansion `norm_sub_ball_expand` and corrected sum-of-squares identities.

## Source & Attribution

- **Title**: *On the Set of Possible Minimizers of a Sum of Convex Functions*
- **Author(s)**: Moslem Zamani, François Glineur, Julien M. Hendrickx
- **Copyright**: Copyright © 2024 Moslem Zamani, François Glineur, Julien M. Hendrickx (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.05467 (`arXiv:2403.05467v1`); arXiv math.OC (2024, submitted 2024-03-08)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms & Dependencies**: Formalized entirely under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external
  megatheorems.
- **Canonical Carriers**: All theorems are stated over arbitrary real Hilbert spaces `H`
  (generalizing $\mathbb{R}^n$) using the shared extended-real function classes
  `Optimization.IsSmoothStronglyConvex` ($\mathcal{F}_{\mu, L}(H)$) and
  `Optimization.IsSmoothStronglyConvexMin` ($\mathcal{M}_{\mu, L}(x^\star)$), quadratic
  interpolation predicates `Optimization.thgInterpolable` and `Optimization.interpolableMinCond`,
  and Moreau–Rockafellar sum minimizer calculus from
  `PaperLib.Optimization.ConvexInterpolation.Classes` and
  `PaperLib.Optimization.ConvexInterpolation.Interpolation`, built on `TauCeti` subdifferentials
  and variational analysis.
- **Scope Disclosures**:
  - In Section 3 (`Proposition 3.3` and `Theorem 3.4`), the source preprint requires only
    `g ∈ ∂f₁(x^\star)` with `‖g‖ ≤ B`, which is insufficient for nonsmooth `f₁`; the formalization
    proves the amended statements requiring an optimality pair `g ∈ ∂f₁(x^\star)` and
    `-g ∈ ∂f₂(x^\star)` with `‖g‖ ≤ B`, and provides explicit 1D counterexamples to the un-repaired
    claims (see `## Formalization Notes`). Moreover, `thm_3_4_focal_distance_bound_repaired`
    slightly generalizes `Theorem 3.4` by holding even when $x_1^\star = x_2^\star$ (omitting the
    preprint's redundant $x_1^\star \neq x_2^\star$ hypothesis), and `prop_3_3_bounded` requires
    only $0 < \mu_1 + \mu_2$.
  - In Section 5 (`Theorem 5.1` and `Theorem 5.2`), the unit-ball norm bounds explicitly require at
    least one smooth strongly convex summand (`s.Nonempty` / `0 < m`), matching the paper's
    nonempty-sum setting and avoiding division by `0` in `Theorem 5.2`.

## Module & Theorem Correspondence

| Paper Section / Result | Lean Module | Declaration(s) |
|:--- |:--- |:--- |
| Sec. 2, Theorem 2.1 | `Prelim` | `thm_2_1_sscint` |
| Sec. 2, Lemma 2.2 | `Prelim` | `lem_2_2_minimizer_subgradient` |
| Sec. 2, Eq. (4) (amended sign) | `Prelim` | `lem_2_2_geom_ball`, `erratum_eq_geom_sign_counterexample` |
| Sec. 3, Proposition 3.1 | `TwoSmooth` | `prop_3_1_two_smooth`, `prop_3_1_bounded`, `prop_3_1_closed`, `prop_3_1_zero_mu`, `prop_3_1_focal_strict_and_nonempty_interior` |
| Sec. 3, Proposition 3.2 & $L_2 \to \infty$ | `TwoSmooth` | `prop_3_2_one_smooth`, `prop_3_2_bounded`, `prop_3_2_closed`, `prop_3_1_tendsto_prop_3_2` |
| Sec. 3, Eq. (7), Proposition 3.3, Theorem 3.4 | `TwoNonsmooth` | `prop_3_3_nonempty_iff`, `prop3Matrix`, `mul_sq_det_prop3Matrix`, `prop_3_3_two_nonsmooth_repaired`, `prop_3_3_bounded`, `prop_3_3_closed`, `thm_3_4_focal_distance_bound_repaired`, `erratum_focal_point_typo_counterexample`, `erratum_prop3_and_thm1_missing_neg_subgrad_counterexample` |
| Sec. 3, Figures 1–3 | `Benchmarks` | `benchmark_fig1_two_smooth`, `benchmark_fig2_one_smooth`, `benchmark_fig3_two_nonsmooth` |
| Sec. 4, Theorem 4.1 | `ManySmooth` | `thm_4_1_many_smooth`, `thm_4_1_many_smooth_fin`, `thm_4_1_closed`, `thm_4_1_bounded`, `thm_4_1_focal_strict_and_nonempty_interior` |
| Sec. 4, Eq. (12), Corollary 4.2 | `ManySmooth` | `eq_cor1_inq_iff_th1_inq`, `eq_cor1_inq_iff_th1_inq_fin`, `cor_4_2_one_nonsmooth`, `cor_4_2_one_nonsmooth_fin`, `cor1_inq_tendsto_cor_4_2` |
| Sec. 4, Proposition 4.3 & Corollary 4.4 | `KnownFunctions` | `isMinOn_known_diff_add_iff`, `prop_4_3_known_and_smooth`, `cor_4_4_known_smooth_and_one_nonsmooth` |
| Sec. 5, Theorem 5.1 & sharpness | `BallBounds` | `thm_5_1_ball_bound_smooth`, `thm_5_1_ball_bound_smooth_fin`, `thm_5_1_tight_euclidean2` |
| Sec. 5, Theorem 5.2 & sharpness | `BallBounds` | `thm_5_2_ball_bound_one_nonsmooth`, `thm_5_2_ball_bound_one_nonsmooth_fin`, `thm_5_2_tight_euclidean2`, `erratum_ball_bound_sign_counterexample` |
