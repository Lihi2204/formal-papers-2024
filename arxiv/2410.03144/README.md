# Box Dimension of Fractal Functions on Attractors (`arXiv:2410.03144v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of R. Pasupathi, *"Box dimension of fractal functions on attractors"* (`arXiv:2410.03144v1`), under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *Box dimension of fractal functions on attractors*
- **Author(s)**: R. Pasupathi
- **Copyright**: Copyright © 2024 R. Pasupathi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.03144 (`arXiv:2410.03144v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axiom footprint**: Every declaration in `Papers.arxiv_2410_03144` depends exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Coverage**: All compiled definitions, lemmas, propositions, theorems, corollaries, and examples from Sections 2–4 of `arXiv:2410.03144v1` (`boxdimfifa.tex`) are formalized, including two compiled errata repairs backed by formal counterexamples (see [Formalization Notes](#formalization-notes)).

## Module Map

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2410_03144.Preliminaries` | Section 2 | Ambient Euclidean/graph spaces, Hutchinson attractors (`HasIFSAttractor`), contractions and Euclidean similarities, Kigami's p.c.f. vertex hierarchy, axis-aligned box-counting numbers and lower/upper box dimensions, Hausdorff comparison, and Hölder continuity. |
| `Papers.arxiv_2410_03144.SierpinskiGasket` | Section 2 & Case 1 | Equilateral Sierpiński Gasket attractor, symbolic coding map, Kigami p.c.f. boundary $V_0^* = \{v_0, v_1, v_2\}$, level-$n$ vertices $V_n$, cell overlap bound, and exact Hausdorff/box dimension $\log 3 / \log 2$. |
| `Papers.arxiv_2410_03144.CubePartition` | Case 2(i) | Rectangular grid partitions $K = \prod_{u=1}^m [x_{u,0}, x_{u,n_u}]$, signed coordinate maps, $3^m$ sub-box overlap bound, and 1D p.c.f. boundary $\{x_{0,0}, x_{0,n_0}\}$. |
| `Papers.arxiv_2410_03144.CubeMultilinear` | Case 2(ii) | Multilinear interpolation on rectangular grids, coordinatewise affine edge propagation, boundary/grid agreement, and well-definedness of multivariate FIFs with variable scaling. |
| `Papers.arxiv_2410_03144.FractalInterpolation` | Section 3 (Core) | Join-up conditions, Read–Bajraktarević operator $T$ and contraction estimate (Lemma 3.1), existence/uniqueness of FIFs (Theorem 3.1, Corollary 3.1), and graph IFS attractor representation (Proposition 3.1, Theorem 3.2, Lemma 3.2, Proposition 3.2). |
| `Papers.arxiv_2410_03144.FractalInterpolationCases` | Section 3 (Cases 1–2) | Well-definedness and FIF existence/uniqueness on p.c.f. self-similar sets, iterated-word IFSs $\mathcal{S}^n$, Sierpiński Gasket (Case 1), 1D zipper FIFs, $m \ge 2$ overlap counterexamples, and Malysz multivariate multilinear FIFs (Case 2). |
| `Papers.arxiv_2410_03144.OscillationSpace` | Section 4 (Part 1) | Piecewise oscillation $\mathrm{Osc}_\omega(f)$, total oscillation $\mathrm{Osc}(k, f)$, oscillation seminorm $[f]_\eta$ and space $\mathcal{C}^\eta(K)$, continuous BV characterization on 1D interval partitions (Remark 4.1) with overlapping-IFS counterexample, and Hölder embedding (Proposition 4.1). |
| `Papers.arxiv_2410_03144.UpperBoxBound` | Section 4 (Part 2) | Total scaling norm sum $\gamma = \sum \|s_i\|_\infty$, effective exponent $\eta' = \min\{1, \eta\}$, and general upper box-dimension bounds for FIF graphs (Theorem 4.1). |
| `Papers.arxiv_2410_03144.CollinearHeightBounds` | Section 4 (Part 3) | Minimum ratio $\Lambda_0$, signed/directional weights $s_{i, \alpha, r}$ and sums $\gamma_{\alpha, r}$, and cell oscillation lower bounds under non-collinearity (Lemmas 4.1 and 4.2). |
| `Papers.arxiv_2410_03144.CubeBounds` | Section 4 (Part 4) | Lower and two-sided box-dimension bounds on rectangular grids (Theorem 4.2, Corollary 4.1) and joint-satisfiability instantiation on the unit square (`exists_unitSquareGrid_fif_hasBoxDim`). |
| `Papers.arxiv_2410_03144.GasketBounds` | Section 4 (Part 5) | Lower and exact box-dimension formulas on level-$n$ Sierpiński Gaskets (Theorem 4.3) and joint-satisfiability instantiation (`exists_sierpinskiGasket_fif_hasBoxDim`). |
| `Papers.arxiv_2410_03144.IntervalAndExamples` | Section 4 (Part 6) | Minimum scaling magnitude $\|s_i\|_0$ and sum $\gamma_0$, two-sided box-dimension bounds on equally spaced interval partitions (Theorem 4.4, Corollary 4.2). |
| `Papers.arxiv_2410_03144.Examples` | Section 4 (Part 7) | Example 4.1 Cases (i) and (ii), Figures 1 and 2 numerical enclosures, and formal counterexamples for the $f \equiv \sin$ $\gamma$ and threshold discrepancies. |

## Formalization Notes

Two statements in `arXiv:2410.03144v1` require minor qualifications and are documented with formal counterexamples in [Formalization Notes](#formalization-notes):

1. **Remark 4.1 (`boxdimfifa.tex`, lines 310–313)**: The identification $\mathcal{C}^{\log_\Lambda N}(K) = C(K) \cap \mathrm{BV}(K)$ for $m = 1$ holds on non-overlapping interval partitions (`memOscSpace_cubeIFSMap_dim_one_iff_boundedVariationOn`), whereas overlapping similarity IFSs on $[0, 1]$ admit smooth functions with unbounded oscillation (`exists_continuous_bv_not_memOscSpace_dim_one`).
2. **Example 4.1 (`boxdimfifa.tex`, lines 616–617)**: For $s_1(x) = \sin(x)/4$ on $[0, 1]$, $\|s_1\|_\infty = (\sin 1)/4 < 1/4$, so $\gamma = (5 + \sin 1)/4 \ne 3/2$ (`example_scaleNormSum_sin`, `example_scaleNormSum_sin_ne_three_halves`), shifting the critical threshold $\gamma \le 3/\Lambda^\eta$ from $\eta \le \log_\Lambda 2$ to $\eta \le \log_\Lambda(12/(5 + \sin 1))$ (`example_sin_critical_threshold_discrepancy`).

This document records mathematical discrepancies identified in the compiled LaTeX source (`boxdimfifa.tex`, version `arXiv:2410.03144v1`) of R. Pasupathi, *"Box dimension of fractal functions on attractors"*, together with their formal counterexamples and repaired statements in `Papers.arxiv_2410_03144`.

---

### 1. Non-Overlap Hypothesis in Remark 4.1

- **Source location**: `arXiv:2410.03144v1`, Section 4, Remark 4.1 (`boxdimfifa.tex`, lines 310–313).
- **Compiled statement**: For $m = 1$ and $\eta = \log_\Lambda N$, the text states without a separation/non-overlap hypothesis on the IFS $\{l_i\}_{i \in \mathcal{N}}$ that $\mathcal{C}^\eta(K)$ is the collection of continuous functions of bounded variation on $K$.
- **Discrepancy**: When the similarity maps $l_i : K \to K$ overlap on non-degenerate subintervals, a continuous function of bounded variation on $K$ can have total oscillation $\mathrm{Osc}(k, f)$ growing strictly faster than $N^k \Lambda^{-k \eta} = 1$, so $[f]_{\log_\Lambda N} = \infty$.
- **Formal counterexample** (`Papers.arxiv_2410_03144.exists_continuous_bv_not_memOscSpace_dim_one` in `OscillationSpace.lean`): On $K = [0, 1] \subseteq \mathbb{R}^1$ with the two-map similarity IFS $l_0(x) = \frac{2}{3} x$ and $l_1(x) = \frac{2}{3} x + \frac{1}{3}$ ($N = 2$, $r_0 = r_1 = 2/3$, $\Lambda = 3/2$, $\eta = \log_{3/2} 2$), the identity function $f(x) = x$ is continuous and of bounded variation on $[0, 1]$, yet $\mathrm{Osc}(k, f) = (4/3)^k \to \infty$ as $k \to \infty$, so $f \notin \mathcal{C}^{\log_{3/2} 2}([0, 1])$.
- **Repaired formalization** (`Papers.arxiv_2410_03144.memOscSpace_cubeIFSMap_dim_one_iff_boundedVariationOn` in `OscillationSpace.lean`): Restricting to non-overlapping 1D grid partitions (`cubeIFSMap G ε` on `G : CubeGrid 1`), $\mathcal{C}^{\log_\Lambda N}(K)$ coincides with continuous functions of bounded variation on $K$, matching Deliu–Jawerth and Corollary 4.2.

---

### 2. Scaling Sum $\gamma$ and Critical Threshold for $f \equiv \sin$ in Example 4.1

- **Source location**: `arXiv:2410.03144v1`, Section 4, Example 4.1 (`boxdimfifa.tex`, lines 616–617).
- **Compiled statement**: In Example 4.1, where $s_1(x) = f(x)/4$, $s_2(x) = 1/2$, and $s_3(x) = 3/4$ on $K = [0, 1]$, the text states:
  1. $\gamma = \frac{3}{2}$ both when $f \equiv \sin$ and when $f \equiv 1$; and
  2. $\gamma \le \frac{3}{\Lambda^\eta}$ if $\eta \le \log_\Lambda 2$ and $\gamma > \frac{3}{\Lambda^\eta}$ if $\eta > \log_\Lambda 2$.
- **Discrepancy**: While $\sup_{x \in [0, 1]} |1/4| = 1/4$ gives $\gamma = 1/4 + 1/2 + 3/4 = 3/2$ when $f \equiv 1$, for $f \equiv \sin$ we have $\sup_{x \in [0, 1]} |\sin(x)/4| = (\sin 1)/4 < 1/4$, so
  $$\gamma = \sum_{i=1}^3 \|s_i\|_\infty = \frac{\sin 1}{4} + \frac{1}{2} + \frac{3}{4} = \frac{5 + \sin 1}{4} \approx 1.46037 < \frac{3}{2}.$$
  Consequently, for $f \equiv \sin$ and $\Lambda = 5/2$ (Case (i)), the inequality $\gamma \le 3 / \Lambda^\eta$ holds if and only if $\eta \le \log_{5/2}\!\left(\frac{12}{5 + \sin 1}\right) \approx 0.7852$, rather than $\eta \le \log_{5/2} 2 \approx 0.7565$.
- **Formal counterexamples** (`Examples.lean`):
  - `Papers.arxiv_2410_03144.example_scaleNormSum_sin` proves $\gamma = (5 + \sin 1)/4$ for $f \equiv \sin$.
  - `Papers.arxiv_2410_03144.example_scaleNormSum_sin_ne_three_halves` proves $\gamma \ne 3/2$ for $f \equiv \sin$.
  - `Papers.arxiv_2410_03144.example_sin_critical_threshold_discrepancy` exhibits the concrete parameter $\eta_1 = 0.77 \in (0, 1]$ satisfying $\log_{5/2} 2 < 0.77 < \log_{5/2}(12/(5 + \sin 1))$, so that $\gamma \le 3 / \Lambda^{\eta_1}$ holds even though $\eta_1 > \log_{5/2} 2$.
- **Repaired formalization** (`Papers.arxiv_2410_03144.example_caseOne_sin_bounds` and `Papers.arxiv_2410_03144.example_figureOne_numeric_bounds` in `Examples.lean`): Case (i) for $f \equiv \sin$ is stated with the exact threshold $((5 + \sin 1)/4) \le 3 / (5/2)^{\eta_1}$ and exact supercritical bound $1 + \log_{5/2}((5 + \sin 1)/4)$ (which implies the numerical Figure 1 upper bound $1.44251$ at $\eta_1 = 0.8$).
