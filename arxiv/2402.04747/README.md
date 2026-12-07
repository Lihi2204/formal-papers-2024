# Non-Uniformly Continuous Nearest Point Maps (`arxiv-2402.04747`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, standard Lean axioms Lean 4 (`v4.36.0`, `module` system) formalization of
R. Medina and A. Quilis, *Non-uniformly continuous nearest point maps*
(`Non_uniformly_continuous_NPM.tex`).

## Formalization Notes

This record documents formalization notes for `Non_uniformly_continuous_NPM.tex`
(*Non-uniformly continuous nearest point maps*, R. Medina and A. Quilis).

### Note 1: Missing nontriviality hypothesis in Section 1 Theorem A

1. **Exact source location**: `Non_uniformly_continuous_NPM.tex`,
   Theorem A, lines `267–272` (and `Abstract`, line `250`).
   Literal claim: *"There exists a locally uniformly convex separable Banach space $X$ such that the
   nearest point map in $X$ onto any compact and convex subset is continuous but not uniformly
   continuous."*
2. **Mathematical counterexample**: For any single-point subset $K = \{0\}$ (which is nonempty,
   compact, and convex in every real Banach space $Y$), the metric projection $R_K : Y \to K$ is
   identically the constant map $y \mapsto 0$, which is $0$-Lipschitz and hence uniformly continuous.
   Section 3 of the source paper (`lines 470, 506, 518, 539`) explicitly adds the missing
   *"non-trivial"* assumption ($K$ has at least two points / `K.Nontrivial`), which Theorem A
   and the abstract omitted.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2402_04747.uniformContinuous_chebyshevProj_zero_singleton`
     (`Papers/arxiv_2402_04747/TheoremA.lean`) proves `UniformContinuous (chebyshevProj hcheb)` for
     $K = \{0\}$ in every real normed space.
   - `Papers.arxiv_2402_04747.not_exists_all_compact_convex_not_uniformContinuous`
     (`Papers/arxiv_2402_04747/TheoremA.lean`) proves that no real normed space `Y` (and hence in
     particular no locally uniformly convex separable Banach space) can violate uniform continuity
     of `chebyshevProj` onto every nonempty compact convex subset `K`.
4. **Sharp amended Lean theorems**:
   - `Papers.arxiv_2402_04747.exists_banach_lur_not_uniformContinuous_chebyshevProj`
     (`Papers/arxiv_2402_04747/TheoremA.lean`): restores `K.Nontrivial` for the existential Banach
     space conclusion.
   - `Papers.arxiv_2402_04747.exists_banach_lur_one_add_isomorphic` (`Papers/arxiv_2402_04747/TheoremA.lean`):
     formalizes the $(1 + \varepsilon)$-isomorphism conclusion for all infinite-dimensional
     separable real Banach spaces `X` with `K.Nontrivial`.

### Note 2: Overstated unit-ball restriction in the post-main-theorem `Remark`

1. **Exact source location**: `Non_uniformly_continuous_NPM.tex`,
   post-Theorem 3.1 `Remark`, lines `531–534`.
   Literal claim: *"In Theorem 3.1 the uniform continuity is spoiled by means of a
   pair of bounded sequences in $X$. Hence, we deduce the seemingly stronger result that the nearest
   point maps considered in Theorem 3.1 are not uniformly continuous even when
   restricted to the unit ball."*
2. **Mathematical counterexample**: The bounded sequences $x^\pm_n$ in the proof of
   Theorem 3.1 (`line 518`) have norms bounded by a constant multiple of
   $(1 - \rho / 8)^{-1} (1 - \rho)^{-1} \mathrm{diam}(K) + \|c\|$ after translating and rescaling
   $K$ to satisfy $K \subseteq \frac{1}{4} B_{(X, \vertiii{\cdot}_\rho)}$, **not** necessarily inside
   $B_{(X, \vertiii{\cdot}_\rho)}$ itself for an arbitrary compact convex $K \subseteq X$.
   Explicitly, for any unit vector $u$ in $(X, \vertiii{\cdot}_\rho)$, the nontrivial compact convex
   segment $K = [3u, 4u]$ satisfies $\|y\| \ge 3$ for every $y \in K$, while for any $x$ with
   $\|x\| \le 1$ and $y = (3 + \theta)u \in K$ ($\theta \in [0, 1]$, $r = 3 + \theta$), the identity
   $x - 3u = \frac{3}{r}(x - y) + \frac{\theta}{r} x$ together with $\|x\| \le 1 \le 2 \le \|x - y\|$
   yields $\|x - 3u\| \le \|x - y\|$. Hence the Chebyshev projection onto $K$ is constantly $3u$
   on the entire closed unit ball $B_{(X, \vertiii{\cdot}_\rho)}$, and is therefore uniformly
   continuous on $B_{(X, \vertiii{\cdot}_\rho)}$.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2402_04747.uniformContinuousOn_closedBall_segment_three_four`
     (`Papers/arxiv_2402_04747/TheoremA.lean`) proves `UniformContinuousOn (chebyshevProj hcheb) (Metric.closedBall 0 1)` for `K = segment ℝ (3 • u) (4 • u)` in any normed space whenever `‖u‖ = 1` and `IsChebyshev K`.
   - `Papers.arxiv_2402_04747.exists_nontrivial_compact_convex_uniformContinuousOn_unitBall`
     (`Papers/arxiv_2402_04747/TheoremA.lean`) instantiates this counterexample inside the space
     `(finalRenorm hinf hρ0 hρ).NormedSpace _` of Section 3's main theorem.
4. **Sharp amended Lean theorems**:
   - `Papers.arxiv_2402_04747.not_uniformContinuousOn_closedBall_of_compact_convex`
     (`Papers/arxiv_2402_04747/Main.lean`): proves failure of uniform continuity of
     `chebyshevProj hcheb` on some bounded closed ball `Metric.closedBall 0 R` (`R > 0` depending
     on `K`, quantitatively $R = \|c\| + \frac{3}{2}\mathrm{diam}(K) + 1$ via
     `Papers.arxiv_2402_04747.exists_points_chebyshevProj_sep_of_compact_convex`).
   - `Papers.arxiv_2402_04747.not_uniformContinuousOn_unitBall_of_subset` (`Papers/arxiv_2402_04747/Main.lean`):
     proves failure of uniform continuity on the unit ball `Metric.closedBall 0 1` under the exact
     localization hypothesis `K ⊆ Metric.closedBall 0 (1 / 4)` (or equivalently up to translation
     and scaling of $K$ into $\frac{1}{4}B$).

### Non-statement clerical typos noted in proofs (for completeness)

- Section 2 (`lines 417, 456, 464`): proof prose writes $e^*(z) < 1 - \rho$ where claim (3) on
  `line 381` states $e^*(z) \le 1 - \rho$; `line 450` writes $\lambda = \rho / 100$ instead of
  $\lambda = 1 - \rho / 100$ from `line 369`; `line 465` lists $(1 + 2\eta) y^\pm_\alpha$ and omits
  $-(1 + 2\eta) y^\pm_\alpha$ (whose $e^*$ values already satisfy $e^*(-y^\pm_\alpha) \le 1 - \rho$).
- Section 3 (`line 486`): item (3) omits absolute values around $e^*_m(e_n)$; `line 516` writes
  $\|x\|_n, (1 - \rho / 8)^{-1}\|x\|$ inside the local max for $z \in U$; `line 522` writes strict
  inequality $\vertiii{y^\pm_{\alpha_{n_0}}}_\rho < 1 + \eta_{n_0}$ where `line 527` deduces $\le$;
  `line 529` writes strict `>` where Theorem 2.2 gives `≥`. None of these affect theorem statements.

## Source & Attribution

- **Title**: *Non-uniformly continuous nearest point maps*
- **Author(s)**: Rubén Medina, Andrés Quilis
- **Copyright**: Copyright © 2024 Rubén Medina, Andrés Quilis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.04747 (`arXiv:2402.04747v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Supporting `PaperLib` Infrastructure

General Banach-space results formalized in `PaperLib/` and reused here:

- `PaperLib.Geometry.Convex.MinkowskiNorm` (centered symmetric convex bodies and Minkowski
  gauge equivalence norms);
- `PaperLib.Analysis.Normed.CompactProjection` (`Metric.eModulusOfContinuity`,
  `NormedSpace.IsChebyshev`, `NormedSpace.chebyshevProj`, continuity of compact Chebyshev
  projections, affine equivariance, and chord-midpoint diameter segments);
- `PaperLib.Analysis.NormedSpace.KadecKlee` &
  `PaperLib.Analysis.NormedSpace.KadetsRenorming` (`Seminorm.NormedSpace`, Lovaglia's
  criterion, $\ell^2$-perturbation & finite-supremum permanence of local uniform convexity, and
  Kadets' $(1 + \varepsilon)$ LUR renorming theorem);
- `PaperLib.Analysis.NormedSpace.WeakStarAuerbach` (Day's theorem constructing weak-* null
  Auerbach systems in every infinite-dimensional separable Banach space).

## Module Map

- [`Papers.arxiv_2402_04747`](Papers/arxiv_2402_04747/): top-level umbrella module.
- [`Papers.arxiv_2402_04747.Blueprint`](Papers/arxiv_2402_04747/Blueprint.lean): Section 2 (lines
  318–467) single-slice norm $\|\cdot\|_\alpha$, separating hyperplanes $\varphi^\pm$
  (`Papers.arxiv_2402_04747.estimate_image_blueprintHyperplane`), LUR approximation theorem, and quantitative
  modulus-of-continuity lower bound (`Papers.arxiv_2402_04747.estimate_modulusOfContinuity_chebyshevProj`)
  together with an $\ell^2(\mathbb{N}; \mathbb{R})$ witness.
- [`Papers.arxiv_2402_04747.Main`](Papers/arxiv_2402_04747/Main.lean): Section 3 (lines 468–534)
  countable Auerbach blueprint family and final supremum renorming $\vertiii{\cdot}_\rho$
  (`Papers.arxiv_2402_04747.finalRenorm`), norm-equivalence bounds (`Papers.arxiv_2402_04747.finalRenorm_bounds`),
  local uniform convexity (`Papers.arxiv_2402_04747.isLocallyUniformlyConvex_finalRenorm`), bounded-ball
  non-uniform continuity (`Papers.arxiv_2402_04747.not_uniformContinuousOn_closedBall_of_compact_convex`,
  `Papers.arxiv_2402_04747.not_uniformContinuousOn_unitBall_of_subset`), and Section 3's main theorem
  (`Papers.arxiv_2402_04747.mainTheorem_finalRenorm`).
- [`Papers.arxiv_2402_04747.TheoremA`](Papers/arxiv_2402_04747/TheoremA.lean): Section 1 (Theorem A) and
  Section 3 final corollary (`Papers.arxiv_2402_04747.exists_banach_lur_one_add_isomorphic`,
  `Papers.arxiv_2402_04747.exists_banach_lur_not_uniformContinuous_chebyshevProj`), compiling Lean
  counterexamples for both formalization notes, and the joint intended-domain witness on
  $\ell^2(\mathbb{N}; \mathbb{R})$ (`Papers.arxiv_2402_04747.exists_mainTheorem_witness_lp_two`).
- `## Formalization Notes`: full 4-point formalization notes documentation for Theorem A (omitted
  nontriviality) and the post-Theorem 3.1 `Remark` (overstated unit-ball claim).
