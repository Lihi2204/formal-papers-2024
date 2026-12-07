# Infinite $(p, q)$-Theorem for Hyperplane Piercing (`arXiv:2402.10012`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Sutanoya Chakraborty, Arijit Ghosh, and Soumi Nandi, *A geometric proof of the infinite $(p,q)$-theorem for hyperplane piercing*, establishing both the monochromatic $(\aleph_0, d + 1)$-theorem and the colorful $(\aleph_0, d + 1)$-theorem for piercing compact connected sets in $\mathbb{R}^d$ ($d \geq 1$) with affine hyperplanes via geometric hyperplane separation, convergence-ray extraction, and Keller–Perles compactness.

## Source & Attribution

- **Title**: *A geometric proof of the infinite $(p,q)$-theorem for hyperplane piercing*
- **Author(s)**: Sutanoya Chakraborty, Arijit Ghosh, Soumi Nandi
- **Copyright**: Copyright © 2025 Sutanoya Chakraborty, Arijit Ghosh, Soumi Nandi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10012 (`arXiv:2402.10012v2`); DOI: https://doi.org/10.1556/012.2026.04357; Published (math.CO, DOI 10.1556/012.2026.04357) (staged from `main.tex`, publication date `2025-09-08`; `SOURCE_LICENSE.txt` does not record a specific `arXiv:vN` revision tag)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Dimension convention ($d \geq 1$)**: Throughout the source paper (`definitions.tex`, line 2), $\mathbb{N}$ denotes the positive integers $\{1, 2, \dots\}$. All ambient-dimension theorems make the standing assumption `0 < d` explicit (since $\mathbb{R}^0$ is a singleton with no affine hyperplanes, so `{ {0} }` has no infinite subsets while admitting no hyperplane transversal).
- **Compiled source coverage**: All definitions and results introduced or proved in Sections 1–4 of `main.tex` are formalized (`\label{thm:hyperplane}`, and `\label{cl:Q_r}`, together with the transversal and $(\aleph_0, q)$-property definitions from Section 1). The historical Keller–Perles near-ball theorem quoted in Section 1 (`intro.tex`, `[KellerP23]`) serves solely as background context and is not invoked in Sections 2–4.

## Mathematical Foundations & Module Structure

### General Geometric Foundations (`PaperLib/`)

- [`PaperLib/Geometry/Euclidean/DirectionalCone.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Euclidean/DirectionalCone.lean): orthogonal complement projections `orthComplProj`, directional cones `directionalCone`, transverse-slope cones `slopeCone`, Pythagorean decompositions, and cone equivalences (`directionalCone_eq_slopeCone`).
- [`PaperLib/Geometry/Euclidean/AffineFlat.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Euclidean/AffineFlat.lean): affine $k$-flats and affine hyperplanes (`AffineSubspace.IsKFlat`, `AffineSubspace.IsAffineHyperplane`, `AffineSubspace.hyperplaneOfNormal`), hyperplane separation of connected sets (`EuclideanGeometry.isConnected_subset_halfspace_of_disjoint_hyperplane`), and convex-hull piercing equivalence (`EuclideanGeometry.nonempty_inter_hyperplane_iff_convexHull`).
- [`PaperLib/Geometry/Euclidean/FlatTransversal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Euclidean/FlatTransversal.lean): $(\aleph_0, q)$-property (`Set.HasAlephZeroProperty`), $k$-transversals, hyperplane transversals (`IsHyperplaneTransversal`, `HasFiniteHyperplaneTransversal`), $k$-collections, tail hyperplane collections (`IsTailHyperplaneCollection`), $k$-independent sets and sequences (`IsKIndependent`, `IsKIndependentSeq`), and infinite-range extraction (`IsKIndependentSeq.infinite_range_of_nonempty`).
- [`PaperLib/Geometry/Euclidean/KellerPerlesCompactness.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Euclidean/KellerPerlesCompactness.lean): Keller–Perles compactness lemma (`hasFiniteKTransversal_card_le_of_finite_subsets`, `hasFiniteHyperplaneTransversal_card_le_of_finite_subsets`) via Stiefel manifolds, one-point compactification, and Tychonoff's theorem, together with a closed non-compact half-line sharpness witness in $\mathbb{R}$.

### Paper Formalization (`Papers/arxiv_2402_10012/`)

All paper-specific declarations live in `namespace Papers.arxiv_2402_10012` and are re-exported by [`Papers/arxiv_2402_10012.lean`](Papers/arxiv_2402_10012/).

| Module | Source correspondence | Main Lean declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2402_10012/Defs.lean) | `definitions.tex` (lines 17–36); `hyperplane_proof.tex` (`\label{cl:convergence_point}`, lines 14–52) | `raySet`, `posCone`, `unboundedCone`, `coneDisk`, `regionR`, `regionQ`, `unboundedCone_coneDisk_eq_slopeCone`, `tail_convergence_point`, `convergence_point`, literal erratum defs `coneDiskLiteral`, `regionRLiteral`, `regionQLiteral` |
| [`ZerothCase.lean`](Papers/arxiv_2402_10012/ZerothCase.lean) | `hyperplane_proof.tex` (`\label{cl:0th_case}`, lines 56–81) | `tail_zeroth_case`, `zeroth_case` |
| [`Convergence.lean`](Papers/arxiv_2402_10012/Convergence.lean) | `hyperplane_proof.tex` (`\label{cl:convergence_line}`, lines 83–114) | `tail_convergence_line`, `convergence_line` |
| [`ExteriorAvoidance.lean`](Papers/arxiv_2402_10012/ExteriorAvoidance.lean) | `hyperplane_proof.tex` (`\label{lem:KP}`, Steps I–II, lines 119–277) | `exists_orth_proj_equiv`, `build_keller_perles_tower`, `lift_seq_from_keller_perles_tower`, `no_hyperplane_inter_regionQ_of_not_parallel`, `no_hyperplane_inter_regionR_with_apex`, `no_hyperplane_inter_ball_of_not_mem` |
| [`TowerExtension.lean`](Papers/arxiv_2402_10012/TowerExtension.lean) | `hyperplane_proof.tex` (`\label{thm:infinite_pq_hyperplane_bdd}`, lines 125–251) | `isKIndependentSeq_tail_extend`, `isKIndependentSeq_tail_extend_with_apex` |
| [`BoundedAndUnbounded.lean`](Papers/arxiv_2402_10012/BoundedAndUnbounded.lean) | `hyperplane_proof.tex` (`\label{thm:infinite_pq_hyperplane_bdd}`, lines 125–251) | `tail_infinite_pq_hyperplane_bdd`, `infinite_pq_hyperplane_bdd`, `tail_infinite_pq_hyperplane_unbdd`, `infinite_pq_hyperplane_unbdd` |
| [`MainResults.lean`](Papers/arxiv_2402_10012/MainResults.lean) | `our_results.tex` (`\label{thm:hyperplane}`, lines 3–13); `definitions.tex` (lines 20–25) | `hyperplane_pq`, `hyperplane_pq_colorful`, `hyperplane_pq_colorful_distinct`, `unitDiskAt_hyperplane_pq_witness`, `unitDiskAt_hyperplane_pq_colorful_witness`, `all_singletons_no_finite_hyperplane_transversal`, `coneDiskLiteral_eq_empty_witness`, `regionRLiteral_eq_empty_witness`, `regionQLiteral_eq_empty_witness`, `regionQ_unbounded_witness` |

## Formalization Notes

See [Formalization Notes](#formalization-notes) for the tangent-disk centering discrepancy in `definitions.tex` lines 20–25 (writing $\|x - v\| \leq \frac{1}{n}$ inside the hyperplane through $p + v$), its compiling Lean counterexample on $p = (5, 0), v = (1, 0) \in \mathbb{R}^2$, and the centered formulation used in the proofs.

Source: Sutanoya Chakraborty, Arijit Ghosh, and Soumi Nandi, *A geometric proof of the infinite $(p,q)$-theorem for hyperplane piercing*, `arXiv:2402.10012` (staged from `main.tex`, publication date `2025-09-08`, DOI `10.1556/012.2026.04357`; note `SOURCE_LICENSE.txt` does not record a specific `vN` revision tag).

Only compiled LaTeX source reachable from `main.tex` through `\end{document}` is considered below.

### 1. Tangent-disk centering in $R(\vec{r}, n)$ and $Q(\vec{r}, n)$ (`definitions.tex`, lines 20–25)

### Source text

Given a ray $\vec{r} = \{p + tv \mid t \geq 0\}$ with $v \in \mathbb{S}^{d-1}$, Section 3 (`definitions.tex`, lines 20–25) defines:

> let $h$ be the hyperplane perpendicular to $\vec{r}$ that passes through $p+v$.
> let $U_n = \{x \in h \mid \|x - v\| \leq \frac{1}{n}\}$.
> We define $R(\vec{r}, n) := (p + \mathrm{pos}(U_n)) \cap B(p, \frac{1}{n})$ (see Figure~\ref{fig:R}), and $Q(\vec{r}, n) := (p + \mathrm{pos}(U_n)) \setminus B(p, n)$ (see Figure~\ref{fig:Q}).

### Discrepancy

The disk $U_n$ is meant to be centered at $v$ inside the hyperplane through $v$ perpendicular to $v$ — or equivalently, if $h$ passes through $p + v$, the condition must be $\|x - (p + v)\| \leq \frac{1}{n}$ so that $p + \mathrm{pos}(U_n - p)$ (the intended cone $\{p + t u \mid t \ge 0,\; \langle v, u - v \rangle = 0,\; \|u - v\| \le 1/n\}$) matches the geometric cone around the ray $\vec{r} = \{p + t v \mid t \ge 0\}$ drawn in Figures `R.pdf` and `Q.pdf`. With the literal text, $h = \{x \in \mathbb{R}^d \mid \langle v, x - (p + v) \rangle = 0\} = \{x \in \mathbb{R}^d \mid \langle v, x - v \rangle = \langle v, p \rangle\}$, so:
1. whenever $|\langle v, p \rangle| > \frac{1}{n}$, Cauchy–Schwarz gives $\|x - v\| \ge |\langle v, x - v \rangle| = |\langle v, p \rangle| > \frac{1}{n}$ for all $x \in h$, making $U_n$ empty and hence $R(\vec{r}, n) = Q(\vec{r}, n) = \emptyset$; and
2. whenever $0 < |\langle v, p \rangle| \le \frac{1}{n}$, decomposing $x - v = \langle v, x - v \rangle v + w$ with $w \perp v$ shows that $U_n$ is a $(d - 1)$-dimensional disk centered at $(1 + \langle v, p \rangle) v$ of shrunken radius $\sqrt{n^{-2} - \langle v, p \rangle^2}$ (in particular, for $n = 1$ and $\langle v, p \rangle = -1$, $U_1 = \{O\}$ collapses to the origin so $p + \mathrm{pos}(U_1) = \{p\}$ contains no ray), whereas only when $\langle v, p \rangle = 0$ does literal $U_n$ coincide with the intended centered disk.

### Compiling counterexample and repair

- **Literal definitions (`Papers/arxiv_2402_10012/Defs.lean`)**: `Papers.arxiv_2402_10012.coneDiskLiteral`, `Papers.arxiv_2402_10012.regionRLiteral`, and `Papers.arxiv_2402_10012.regionQLiteral` encode the verbatim text of `definitions.tex` lines 21–25.
- **Concrete counterexample (`Papers/arxiv_2402_10012/MainResults.lean`)**: On $p = (5, 0) \in \mathbb{R}^2$ and unit direction $v = (1, 0) \in \mathbb{S}^1$ (where $|\langle v, p \rangle| = 5 > 1/n$), theorems `coneDiskLiteral_eq_empty_witness`, `regionRLiteral_eq_empty_witness`, and `regionQLiteral_eq_empty_witness` prove in Lean that for every $n \geq 1$:
  $$\mathrm{coneDiskLiteral}(p, v, n) = \emptyset, \qquad \mathrm{regionRLiteral}(p, v, n) = \emptyset, \qquad \mathrm{regionQLiteral}(p, v, n) = \emptyset.$$
- **Intended repair**: Defining `coneDisk v n := {u | ⟪v, u - v⟫_ℝ = 0 ∧ ‖u - v‖ ≤ 1 / n}` (equivalently centering the tangent disk at $p + v$ and translating back by $-p$ before taking $p + \mathrm{pos}(\cdot)$) produces the genuine transverse-slope cone around the ray `raySet p v` (`unboundedCone_coneDisk_eq_slopeCone`, `raySet_subset_unboundedCone_coneDisk`), and `regionQ_unbounded_witness` verifies $p + (n + 1) v \in \mathrm{regionQ}(p, v, n)$ for all $n$. All convergence-ray and inductive avoidance proofs use these intended regions `regionR` and `regionQ`.

### 2. Harmless internal proof-prose index slips (no statement change)

- `hyperplane_proof.tex`, lines 157–158: in stating the induction hypothesis on the projected sequence $\{B'_n\}$, the proof prose writes $\{p\}, \pi(B'_{i_1}), \dots, \pi(B'_{i_{D-1}})$ for distinct indices $i_1, \dots, i_{D-2} \in \mathbb{N}$ (actually $D - 1$ distinct indices $i_1, \dots, i_{D-1} \in \mathbb{N}$, matching `\label{thm:infinite_pq_hyperplane_bdd}` part 1 at $d = D - 1$).
- `hyperplane_proof.tex`, line 229: refers to item `\ref{ite:point}` instead of `\ref{ite:R}` of Claim `\ref{cl:convergence_line}` (and on line 230 refers to `\ref{ite:hyp}` instead of `\ref{ite:Q}`).
- `definitions.tex`, lines 33–35: in the bullet defining `$k$-collection`, the prose repeats the phrase `$\mathcal{F}$ is $k$-independent if $\mathcal{F}$ does not have a finite $k$-transversal` (meaning `$k$-collection`, as used consistently on line 6 of `hyperplane_proof.tex`).

## Verification

```bash
lake build \
  PaperLib.Geometry.Euclidean.AffineFlat \
  PaperLib.Geometry.Euclidean.FlatTransversal \
  PaperLib.Geometry.Euclidean.KellerPerlesCompactness
lake exe runLinter --no-build \
  PaperLib.Geometry.Euclidean.AffineFlat \
  PaperLib.Geometry.Euclidean.FlatTransversal \
  PaperLib.Geometry.Euclidean.KellerPerlesCompactness
lake exe module-system 'Papers.arxiv_2402_10012' \
  PaperLib.Geometry.Euclidean.AffineFlat \
  PaperLib.Geometry.Euclidean.FlatTransversal \
  PaperLib.Geometry.Euclidean.KellerPerlesCompactness
lake exe axioms --module 'Papers.arxiv_2402_10012'
lake exe axioms --module PaperLib.Geometry.Euclidean.AffineFlat
lake exe axioms --module PaperLib.Geometry.Euclidean.FlatTransversal
lake exe axioms --module PaperLib.Geometry.Euclidean.KellerPerlesCompactness
```
