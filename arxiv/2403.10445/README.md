# Formalization of *Boundedness properties of modified averaging operators and geometrically doubling metric spaces*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, `Quot.sound`) of the paper by J. M. Aldaz and A. Caldera.

## Formalization Notes

**Source**: `main.tex` (`arXiv:2403.10445v2`, compiled document lines 1–595 stopping at `\end{document}`)
**Authors**: J. M. Aldaz and A. Caldera (*Anal. Math.* 51 (2025), no. 1, 23–33)

---

### 1. Missing Uniformity in `Corollary \ref{doub}` (`main.tex`, lines 567–570)

#### Source Statement

At `main.tex`, Section 4, lines 567–570:

> **Corollary** (`\ref{doub}`). *Let $(X, d, \mu)$ be a metric measure space. Then the superaveraging operators $A_{t, r, \mu}$ are bounded on $L^{\infty}(\mu)$ for all $r > 0$ and all $t > 1$, if and only if $\mu$ is doubling almost everywhere.*

#### Note

Just before the corollary (lines 561–566), the exposition characterizes almost-everywhere doubling by the finiteness of the $L^\infty(\mu)$ norm of the pointwise supremum over all radii $r > 0$:

$$
  \Bigl\|\sup_{r > 0} \frac{\mu(B(\cdot, 2r))}{\mu(B(\cdot, r))}\Bigr\|_{L^\infty(\mu)} < \infty,
$$

and notes that `Theorem \ref{prop2}` gives $\lVert A_{t, r, \mu} \rVert_{L^\infty(\mu) \to L^\infty(\mu)} = \lVert \mu(B(\cdot, tr)) / \mu(B(\cdot, r)) \rVert_{L^\infty(\mu)}$ for each fixed $t, r > 0$. Because the essential supremum over $x$ commutes with $\sup_{r>0}$, the condition $\sup_{r>0} \lVert A_{t,r,\mu} \rVert_{L^\infty(\mu) \to L^\infty(\mu)} < \infty$ corresponds to almost-everywhere doubling, whereas pointwise boundedness at each individual $(t, r)$ without a uniform bound in $r > 0$ is strictly weaker.

#### Formal Counterexample (`LinftyAndSmallBalls.lean`)

On $X = \mathbb{R}$ with the standard Euclidean metric and Borel $\sigma$-algebra, define

$$
  \mu := \sum_{n=0}^{\infty} 2^{(n+1)^2} \delta_{3^{n+1}}
$$

(`expDiracMeasure` in [`LinftyAndSmallBalls.lean`](Papers/arxiv_2403_10445/LinftyAndSmallBalls.lean)). This space satisfies every standing and local assumption of the paper:

- $(\mathbb{R}, |\cdot|)$ is a nontrivial metric space, and $\mu \neq 0$ (`expDiracMeasure_ne_zero`).
- $\mu$ is $\tau$-additive (`isTauAdditive_expDiracMeasure`) and assigns finite measure to every bounded set (`isFiniteMeasureOnBounded_expDiracMeasure`).
- **Pointwise $L^\infty$ boundedness for all $t > 1$ and $r > 0$** (`expDiracMeasure_linfty_bounded`): for both open and closed balls, any fixed $t > 1$, and any fixed $r > 0$, whenever $3^n > tr / 2$ the ball $B(3^{n+1}, tr)$ meets the support $\{3^{k+1} : k \ge 0\}$ only at $3^{n+1}$, so $\mu(B(3^{n+1}, tr)) / \mu(B(3^{n+1}, r)) = 1$; since only finitely many $n$ violate $3^n > tr / 2$, `ballMeasureRatio` belongs to $L^\infty(\mu)$ and $A_{t,r,\mu}$ is bounded on $L^\infty(\mu)$.
- **Failure of almost-everywhere doubling** (`not_isDoublingMeasureAE_expDiracMeasure`): every point $3^{n+1}$ has positive $\mu$-mass and therefore lies outside every $\mu$-null set $A$. Taking $x = 3^{n+1}$ and $r = \frac{3}{2} \cdot 3^{n+1}$ gives $3^{n+2} \in B(x, 2r)$ while $B(x, r) \cap \mathrm{supp}\,\mu \subseteq \{3^1, \dots, 3^{n+1}\}$, so
  $$
    \frac{\mu(B(x, 2r))}{\mu(B(x, r))} \ge \frac{2^{(n+2)^2}}{(n+1) 2^{(n+1)^2}} = \frac{2^{2n+3}}{n+1} \xrightarrow{n \to \infty} \infty.
  $$

These two properties are combined in `erratum_corollary_doub_counterexample`.

#### Repaired Formalization

Adding uniformity of the $L^\infty(\mu)$ operator-norm bound with respect to $r > 0$ yields the exact equivalences proved in [`LinftyAndSmallBalls.lean`](Papers/arxiv_2403_10445/LinftyAndSmallBalls.lean):

- `corollary_doub_repaired`: $\mu$ is doubling almost everywhere if and only if for every $t > 1$ there exists $C \ge 0$ such that for all $r > 0$, $\lVert A_{t,r,\mu} \rVert_{L^\infty(\mu) \to L^\infty(\mu)} \le C$.
- `corollary_doub_repaired_exists`: equivalently, uniform $L^\infty(\mu)$ boundedness over $r > 0$ for a single $t > 1$ suffices.

## Source & Attribution

- **Title**: *Boundedness properties of modified averaging operators and geometrically doubling metric spaces*
- **Author(s)**: J. M. Aldaz, A. Caldera
- **Copyright**: Copyright © 2024 J. M. Aldaz, A. Caldera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.10445 (`arXiv:2403.10445`); Anal. Math. 51 (2025), no. 1, 23--33
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Formalization Notes

- **Compiled source coverage**: All definitions, remarks, lemmas, propositions, theorems, corollaries, and examples from the compiled body of `main.tex` (`arXiv:2403.10445`, Sections 1–4, lines 1–595 up to `\end{document}`) are formalized under standard Lean axioms inside `namespace Papers.arxiv_2403_10445`, exported through [`Papers/arxiv_2403_10445.lean`](Papers/arxiv_2403_10445/).
- **Statement discrepancy in `Corollary \ref{doub}`**: As detailed in `## Formalization Notes`, the literal $L^\infty$ characterization omits uniformity in the radius $r > 0$. The formalization provides both a standing-assumption-compliant counterexample on $\mathbb{R}$ (`erratum_corollary_doub_counterexample`) and the repaired uniform equivalences (`corollary_doub_repaired`, `corollary_doub_repaired_exists`) for both open and closed balls.
- **Indexing convention in `Example \ref{smallballs}`**: Following line 517 of `main.tex` (`"when n > 0"`), the second coordinate of $X = \{0, 1/2\} \times \mathbb{N}$ is formalized over positive integers (`ℕ+`) so the weight $\mu\{(0, n)\} = 1/n$ is strictly positive and finite everywhere.
- **Standing assumptions & non-vacuity**: All operator-theoretic results are formalized on canonical Mathlib metric measure types equipped with `IsTauAdditive` (`PaperLib.MeasureTheory.Measure.TauAdditive`) and `IsFiniteMeasureOnBounded`. Non-vacuity of the combined hypotheses is witnessed explicitly on $(\mathbb{R}^2, \ell^2, \lambda^2)$ by `intendedDomain_nonvacuous_euclidean_fin_two`.

---

## Module Structure & Source Correspondence

Foundational $\tau$-additivity and full-support infrastructure (Section 2, lines 181–221):
- `PaperLib.MeasureTheory.Measure.TauAdditive`: `IsTauAdditive`, `HasFullSupport`, `IsTauAdditive.measure_compl_support`, `instIsTauAdditiveOfHereditarilyLindelof`, `instIsTauAdditiveOfInnerRegular`, `IsTauAdditive.separableSpace_support`, `isTauAdditive_iff_hasFullSupport`, and positive/negative witnesses (`isTauAdditive_volume_real`, `exists_not_isTauAdditive_discrete_of_isTwoValuedMeasurable`).

Paper modules under [`Papers/arxiv_2403_10445/`](.):

1. **[`ModifiedAveraging.lean`](Papers/arxiv_2403_10445/ModifiedAveraging.lean)** (Sections 2–3, lines 170–310):
   - Ball parametrization and finite-on-bounded carrier: `BallKind`, `ballOfKind`, `IsFiniteMeasureOnBounded`, `separableSpace_support`, `sigmaFinite_comap_support`.
   - `Definition \ref{modaver}` & Remark: `modifiedAverage`, `notMem_support_of_measure_ballOfKind_eq_zero`, `ae_measure_ballOfKind_pos`.
   - `Definition \ref{conjugate}`: `conjugateFn`, `measurable_conjugateFn`, `lintegral_modifiedAverage_ennreal`, `integral_modifiedAverage_eq_integral_mul_conjugateFn`.
   - `Theorem \ref{Thrmconj}`: `modifiedAverageCLM`, `l1_bound_iff_conjugateFn_essSup_le`, `l1_bounded_iff_conjugateFn_essSup_lt_top`, `opNorm_modifiedAverageCLM_eq`.
   - `Corollary \ref{sub}`: `conjugateFn_le_one_of_le_half`, `modifiedAverageCLM_opNorm_le_one`, `memLp_and_eLpNorm_modifiedAverage_le_of_le_half`.

2. **[`GeometricallyDoubling.lean`](Papers/arxiv_2403_10445/GeometricallyDoubling.lean)** (Section 4 theory, lines 313–507):
   - Strict/non-strict $r$-nets & Zorn maximality: `IsStrictRNet`, `IsNonStrictRNet`, `IsRNetOfKind`, `exists_maximal_rNet_subset`, `subset_biUnion_ballOfKind_of_maximal_rNet`.
   - `Definition \ref{geomdoub}` & open/closed equivalence: `CanCoverBallWith`, `IsGeometricallyDoublingWith`, `IsGeometricallyDoubling`, `geomDoublingConst`, `isGeometricallyDoubling_subtype`, `isGeometricallyDoubling_openBall_iff_closedBall`.
   - `Remark \ref{rnetbounds}`: `maxRNetCard`, `maxRNetCard_one_le_geomDoublingConst`, `geomDoublingConst_le_maxRNetCard_two`.
   - `Lemma \ref{hyt}`: `hyt_one_imp_two`, `hyt_two_imp_three`, `hyt_three_imp_four`, `lemma_hyt`.
   - `Theorem \ref{geomdoubling}` & `Corollary \ref{extrapolation}`: `isTauAdditive_weightedDiracSum`, `geomdoubling_one_imp_two`, `geomdoubling_two_imp_three`, `geomdoubling_three_imp_four`, `theorem_geomdoubling`, `corollary_extrapolation`.

3. **[`DoublingExamples.lean`](Papers/arxiv_2403_10445/DoublingExamples.lean)** (Section 4 examples, lines 343–382):
   - Unlabeled open-ball example on $\mathbb{R}$ (`D^{\mathrm{o}} = 3 < M_2^{\mathrm{o}}`): `geomDoublingConst_real_openBall`, `real_openBall_geomDoublingConst_lt_maxRNetCard_two`.
   - `Example \ref{geomdoub}`: `two_le_geomDoublingConst`, `geomDoublingConst_real_closedBall`, `euclideanSpace_geomDoubling_bounds` ($2^d < D < 5^d$), `pi_real_closedBall_geomDoublingConst` ($2^d$), `pi_real_openBall_geomDoublingConst` ($3^d$).
   - Intended-domain joint non-vacuity witness: `intendedDomain_nonvacuous_euclidean_fin_two`.

4. **[`LinftyAndSmallBalls.lean`](Papers/arxiv_2403_10445/LinftyAndSmallBalls.lean)** (Section 4 remaining results, lines 511–570):
   - `Example \ref{smallballs}`: `smallBallsSet`, `SmallBallsSpace`, `isGeometricallyDoubling_smallBallsSpace`, `smallBallsMeasure`, `smallBallsTestFn`, `smallBalls_bounded_L1`, `smallBalls_unbounded_Linfty`, `smallBalls_unbounded_Lp`, `smallBalls_bounded_of_half_le`.
   - `Theorem \ref{prop2}`: `ballMeasureRatio`, `measurable_ballMeasureRatio`, `linfty_bound_iff_ballMeasureRatio_essSup_le`, `linfty_bounded_iff_ballMeasureRatio_essSup_lt_top`, `modifiedAverageTopCLM`, `opNorm_modifiedAverageTopCLM_eq`.
   - Doubling & doubling a.e. + witnesses: `IsDoublingMeasure`, `IsDoublingMeasureAE`, `isDoublingMeasureAE_iff_comap`, `isDoublingMeasureAE_dirac`, `not_isDoublingMeasure_dirac`, `xAxisMeasure`, `isDoublingMeasureAE_xAxisMeasure`, `not_isDoublingMeasure_xAxisMeasure`.
   - `Corollary \ref{doub}` & counterexample: `corollary_doub_repaired`, `corollary_doub_repaired_exists`, `expDiracMeasure`, `expDiracMeasure_linfty_bounded`, `not_isDoublingMeasureAE_expDiracMeasure`, `erratum_corollary_doub_counterexample`.
