# Metrically Differentiable Set-Valued Functions and Their Local Linear Approximants (`arXiv:2403.02858v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Metrically differentiable set-valued functions and their local linear
approximants* by Nira Dyn, Elza Farkhi, and Alona Mokhov (`arXiv:2403.02858v1`).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Nira Dyn, Elza Farkhi,
and Alona Mokhov, *Metrically differentiable set-valued functions and their local linear
approximants*, `arXiv:2403.02858v1` (`main.tex`).

### 1. Example 3.8 (Section 3, `main.tex` lines 448–471, `arXiv:2403.02858v1`): Left Uniformity over Anchor Points

- **Source location**: Section 3, Example 3.8 (`main.tex`, lines 448–471; note that all theorem-like
  environments in `main.tex` share a single section-indexed counter).
- **Source statement**: For $F : [-1, 1] \to \mathcal{K}_1$ defined by $F(x) = [0, 1 + x]$ and
  $x_0 = 0$, the example computes $D^M_+ F(0)|_y = \{0\}$ for $y \in [0, 1)$ and
  $D^M_+ F(0)|_1 = [0, 1]$, notes that for each fixed $y \in [0, 1)$ and $0 < h < 1 - y$ one has
  $[0, -h]^M F|_y = \{0\}$ while $[0, -h]^M F|_1 = \{1\}$, and concludes on line 470:
  *"Note that this multifunction is metrically differentiable at $x = 0$ according to
  Definition 3.6."*
- **Note**: Definition 3.6(ii) (Section 3) requires convergence
  of the anchored metric divided differences $[x_0, x]^M F|_y$ as $x \to x_0^-$ **uniformly in
  $y \in F(x_0)$**. For $F(x) = [0, 1 + x]$ at $x_0 = 0$, $F(0) = [0, 1]$ and
  $F(-h) = [0, 1 - h]$ for every $h \in (0, 1)$. Whenever $y \in (1 - h, 1)$, the unique metric
  pair in $\Pi(F(0), F(-h))$ anchored at $y$ is $(y, 1 - h)$, giving
  $$[0, -h]^M F|_y = \left\{\frac{(1 - h) - y}{-h}\right\} = \left\{\frac{y - (1 - h)}{h}\right\}.$$
  Evaluating against the pointwise limit $D_{\mathrm{pt}}(y) = \{0\}$ on $[0, 1)$ and $\{1\}$ at
  $y = 1$ yields
  $$\sup_{y \in [0, 1]} \mathrm{haus}\big(D_{\mathrm{pt}}(y), [0, -h]^M F|_y\big) = 1$$
  for every $h \in (0, 1)$. More generally, no family of nonempty compact sets indexed by
  $y \in [0, 1]$ can satisfy the uniform left limit condition at $x_0 = 0$: for any $\delta > 0$,
  taking $h_1 = \min(\delta / 2, 1 / 2)$, $y_1 = 1 - h_1 / 4 \in (1 - h_1, 1)$, and
  $h_2 = h_1 / 8 < 1 - y_1$ produces $[0, -h_1]^M F|_{y_1} = \{3 / 4\}$ and
  $[0, -h_2]^M F|_{y_1} = \{0\}$ at the same anchor $y_1 \in F(0)$ (more generally, uniform
  metric differentiability forces the anchored derivative graph to be closed in
  $F(x_0) \times \mathbb{R}^n$, as proved in
  `SetValuedMap.isCompact_anchoredDerivGraph_of_hasLeftMetricDerivAt`).
- **Lean counterexamples** (`Papers/arxiv-2403.02858/DerivativeExamples.lean`):
  - `SetValuedMap.sSup_hausdorffDist_linearIntervalSVF_left_eq_one`
  - `SetValuedMap.not_isLeftMetricallyDiffAt_linearIntervalSVF_zero`
  - `SetValuedMap.not_isMetricallyDiffAt_linearIntervalSVF_zero`
  - `SetValuedMap.not_isLeftMetricallyDiffAt_linearIntervalEuclideanSVF_zero`
  - `SetValuedMap.not_isMetricallyDiffAt_linearIntervalEuclideanSVF_zero`
  - `SetValuedMap.not_isLeftMetricallyDiffAt_of_eqOn_linearIntervalEuclideanSVF` and
    `SetValuedMap.not_isMetricallyDiffAt_of_eqOn_linearIntervalEuclideanSVF` (certifying that no
    multifunction into $\mathcal{K}_1$ agreeing with $x \mapsto [0, 1 + x]$ on $[-1, 1]$ is left
    or two-sided metrically differentiable at $0$).
- **Sharp amended statements** (`Papers/arxiv-2403.02858/DerivativeExamples.lean`):
  1. Right metric differentiability at $0$ holds uniformly on $F(0) = [0, 1]$
     (`SetValuedMap.isRightMetricallyDiffAt_linearIntervalSVF_zero`,
     `SetValuedMap.isRightMetricallyDiffAt_linearIntervalEuclideanSVF_zero`).
  2. Left anchored divided differences of $F(x) = [0, 1 + x]$ converge **pointwise** for every
     $y \in [0, 1]$ (`SetValuedMap.tendsto_anchoredDividedDiffSet_linearIntervalSVF_left_of_lt_one`
     to $\{0\}$ for $y \in [0, 1)$ and
     `SetValuedMap.tendsto_anchoredDividedDiffSet_linearIntervalSVF_left_one` to $\{1\}$ at
     $y = 1$), and **uniformly** on $[0, 1 - \eta]$ for every $\eta \in (0, 1)$
     (`SetValuedMap.tendsto_sSup_linearIntervalSVF_left_subinterval`).
  3. Replacing the left branch by $G(x) = [0, 1 + \max(0, x)]$ (or using the quadratic left branch
     of Example 4.7) yields a multifunction that is two-sided metrically differentiable at $0$ in
     the strict uniform sense of Definition 3.6 while exhibiting distinct right and left anchored
     metric derivatives $[0, 1] \neq \{0\}$ at the boundary point $(0, 1)$
     (`SetValuedMap.isMetricallyDiffAt_hingedIntervalEuclideanSVF_zero`,
     `SetValuedMap.rightMetricDerivAnchored_hingedIntervalEuclideanSVF_one_ne_left`).

## Source & Attribution

- **Title**: *Metrically differentiable set-valued functions and their local linear approximants*
- **Authors**: Nira Dyn, Elza Farkhi, and Alona Mokhov
- **Source**: https://arxiv.org/abs/2403.02858 (formalized version: `arXiv:2403.02858v1`, dated
  2024-03-05)
- **Copyright**: Copyright © 2024 Nira Dyn, Elza Farkhi, and Alona Mokhov (retained under the
  source paper license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as
  set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2403.02858.lean` and
  `Papers/arxiv-2403.02858/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2403.02858v1`, translating the paper's
  definitions, remarks, examples, theorems, and corollaries into machine-checked Lean 4 code. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All compiled mathematical definitions, remarks, examples, theorems, and corollaries of
`arXiv:2403.02858v1` (`main.tex`) are formalized in Lean with
standard axioms (`propext`, `Classical.choice`, and `Quot.sound` only), with zero `sorry`s, zero
custom axioms or external megatheorems, and zero unproved conjecture hypotheses.

The Euclidean hyperspace $\mathcal{K}_n$ of nonempty compact subsets of $\mathbb{R}^n$ is modeled
directly on Mathlib's `TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin n))`
(`SetValuedMap.EuclideanCompacts n`), equipped with Mathlib's Hausdorff `MetricSpace` and
`CompleteSpace` instances. Foundational definitions and theorems are developed for general real
normed spaces (`TopologicalSpace.NonemptyCompacts E`) and specialized to `EuclideanCompacts n`
(including $n = 1$ and $n = 2$ in the worked examples).

## Section-to-Module Mapping

| Source section (`arXiv:2403.02858v1`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 2: Preliminaries (Remark 2.1, Eqs. (1)–(5), Remark 2.2) | `Papers/arxiv-2403.02858/Preliminaries.lean` | Nearest-point projections $\Pi_B(a)$ (`metricProj`), compactness and nonemptiness of metric pairs $\Pi(A, B)$ (`metricPairs`), metric-pair formula for Hausdorff distance (Eq. (1)), union inequality (Eq. (2)), Minkowski combinations, set norm $\|A\|$, translation/scaling laws (Eq. (3)), metric chains $\mathrm{CH}(A_0,\dots,A_m)$ (Eq. (4)), metric linear combinations $\bigoplus_{i=0}^m \lambda_i A_i$ (Eq. (5)), metric difference $A \ominus B$, Artstein combinations (Remark 2.2), and multifunction graphs |
| Section 3: First metric divided differences and one-sided metric derivative (Definitions 3.1, 3.4, 3.6; Remarks 3.2, 3.5, 3.7; Theorem 3.11) | `Papers/arxiv-2403.02858/DividedDifferences.lean` | Anchored and unanchored first metric divided differences $[x_0, x]^M F\rvert_{y_0}$ and $[x_0, x]^M F$, interior vanishing and union reconstruction (Remark 3.2), metric-difference representation, symmetry, and Lipschitz characterization (Remark 3.5), uniform one-sided and two-sided metric derivatives $D^M_\pm F(x_0)\rvert_y$ and $D^M_\pm F(x_0)$, compactness of the anchored derivative graph and unanchored derivative, continuous-modulus characterization (Remark 3.7(iv)), one-sided continuity, vanishing on constant maps, and graph-boundary localization (Theorem 3.11) |
| Section 3: Worked examples (Examples 3.3, 3.8, 3.9, 3.10) | `Papers/arxiv-2403.02858/DerivativeExamples.lean` | Two-branch power multifunction $F(x) = \{x^\alpha, x^\beta\}$ into $\mathcal{K}_1$ (Examples 3.3 and 3.9), interval multifunction $F(x) = [0, 1 + x]$ at $x_0 = 0$ including right metric differentiability, complete left divided-difference analysis, uniformity counterexample, and pointwise/hinged repairs (Example 3.8), and planar two-branch power multifunction into $\mathcal{K}_2$ (Example 3.10) |
| Section 4: Local metric linear approximant and $\alpha$-differentiability (Definitions 4.1, 4.3; Remark 4.4; Theorems 4.2, 4.5; Corollary 4.6) | `Papers/arxiv-2403.02858/LinearApproximant.lean` | Anchored and unanchored one-sided and two-sided local metric linear approximants $L^M_\pm F$ and $L^M F$, compactness of $L^M F(x)$, first-order $o(\lvert x - x_0\rvert)$ uniform anchored and unanchored approximation bounds (Theorem 4.2), metric $\alpha$-differentiability and strong metric differentiability, single-valued Hölder-derivative criterion (Remark 4.4), quantitative $O(\lvert x - x_0\rvert^{1+\alpha})$ error estimate (Theorem 4.5), and $O(\lvert x - x_0\rvert^2)$ corollary (Corollary 4.6) |
| Section 4: Worked strong differentiability example (Example 4.7, Eq. (6)) | `Papers/arxiv-2403.02858/StrongExample.lean` | Piecewise non-convex multifunction $F(x) = [0, 2 - x^2]$ on $[-1, 0]$ and $[0, 2 + x] \cup \{-x^2\}$ on $[0, 1]$, proof of strong metric differentiability at $0$, explicit construction of $L^M F(x)$, and exact quadratic Hausdorff error $\mathrm{haus}(F(h), L^M F(h)) = h^2$ for $\lvert h\rvert \le 1$ |
