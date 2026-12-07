# Formalization of `arXiv:2406.12343v2`: Iterated and Modified Collocation for Fredholm Equations with Green's Kernels

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gobinda Rakshit, Shashank K. Shukla, and Akshay S. Rane, *A note on improvement by iteration for the approximate solutions of second kind Fredholm integral equations with Green's kernels* (`arXiv:2406.12343v2`; DOI `10.1007/s41478-025-00882-0`, *J Anal* 33, 1599–1621, 2025), compiled source `GR-AR-SS_F.tex`.

**Scope & Axiom Status:** Every definition, construction, divided-difference lemma, intermediate proposition, main convergence theorem (Theorem 4 and Theorem 5), concrete non-$C^1$ Dirichlet Sturm–Liouville Green's kernel witness, Section 4 non-Gauss collocation example, and Case-1 formalization note repair/counterexample is proved with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero conjectured hypotheses and zero external axioms. As detailed in [Formalization Notes](#formalization-notes), literal Proposition 3 (`GR-AR-SS_F.tex:696`) states $x \in C^{2r+1}([0,1])$ uniformly for $r \ge 0$, which reads $x \in C^1([0,1])$ when $r = 0$, whereas its proof (`GR-AR-SS_F.tex:753`) and downstream Theorem 5 (`GR-AR-SS_F.tex:788`) require $x \in C^2([0,1])$; both the $C^1([0,1])$ counterexample (`ZeroDegreeCounterexample`) and the full repaired $r = 0$ superconvergence theorem under $x \in C^2([0,1])$ (`ZeroDegreeSuperconvergence`, feeding into `ConvergenceTheorems`) are proved under standard Lean axioms. Theorem 5 and Proposition 3 (`r = 0`) use $C^\alpha$ kernel triangle regularity with $\alpha \ge 2$ and $\alpha \ge 3$ respectively (corresponding to the kernel regularity assumption at `GR-AR-SS_F.tex:179`).

## Formalization Notes

This section records statement discrepancies observed when formalizing Gobinda Rakshit, Shashank K. Shukla, and Akshay S. Rane, *A note on improvement by iteration for the approximate solutions of second kind Fredholm integral equations with Green's kernels* (`arXiv:2406.12343v2`, source file `GR-AR-SS_F.tex`).

### 1. Proposition 3: Regularity Requirement at `r = 0` (`C^1([0, 1])` vs. `C^2([0, 1])`)

- **Source location**: `GR-AR-SS_F.tex`, Proposition 3, lines 695–703 (hypothesis on line 696; `r = 0` proof on lines 753–757) and Theorem 5, lines 787–804.
- **Note**: Line 696 states:
  > If $x \in C^{2r+1}([0,1]),$ then $\|K(I-P_n)K(I-P_n)x\|_\infty = O(h^{2r+3})$ for $r \ge 1$ and $O(h^4)$ for $r = 0$.

  When $r = 0$, the literal hypothesis $x \in C^{2r+1}([0, 1]) = C^1([0, 1])$ is not sufficient to yield $\|K(I - P_{n,0}) K(I - P_{n,0}) x\|_\infty = O(h^4)$, even when the Green's kernel $(\kappa_1, \kappa_2)$ is infinitely differentiable on both closed triangles $\Omega_1, \Omega_2$ and $1$ is not an eigenvalue of $K$. In the `r = 0` branch of the proof (`GR-AR-SS_F.tex:753`, citing Proposition 3.7 of Kulkarni–Nidhin), the authors immediately specialize to $x \in C^2([0, 1])$ (*"If $r=0$ and let $x \in C^2([0,1])$, then..."*), matching the hypothesis $\phi \in C^{2r+2}([0, 1]) = C^2([0, 1])$ used in Theorem 5 (line 788).
- **Formal refutation (standard Lean axioms)**: In `Papers/arxiv_2406_12343/ZeroDegreeCounterexample.lean`, the explicit lacunary cosine series
  `Papers.arxiv_2406_12343.counterexampleInput`
  ($x(t) = \sum_{k=0}^\infty \frac{2^{-(k+1)}}{2^{4^{k+1}}} \cos(2\pi \cdot 2^{4^{k+1}} t)$)
  satisfies $x \in C^1([0, 1])$ (`contDiffOn_one_counterexampleInput`), while the non-$C^1$ Dirichlet Sturm–Liouville Green's kernel `(dirichletGreenLower, dirichletGreenUpper)` satisfies `IsGreenKernel α` for every `α : ℕ` and `¬ Module.End.HasEigenvalue ... 1`. Evaluating along $n = 2^{4^{m+1}}$ at $s = 1/2$ shows $\|K_{\mathrm{Dir}} (I - P_{n,0}) K_{\mathrm{Dir}} (I - P_{n,0}) x\|_\infty \ne O(h^4)$ (`Papers.arxiv_2406_12343.proposition3_r_zero_counterexample` and `Papers.arxiv_2406_12343.not_forall_contDiffOn_one_isBigO_iterated_zero`, proved solely under standard Lean axioms).
- **Adjusted formulation and downstream completion**: Under the intended hypothesis $x \in C^2([0, 1])$ from line 753 (with `3 ≤ α` on $\kappa_1, \kappa_2$), `Papers/arxiv_2406_12343/ZeroDegreeSuperconvergence.lean` proves the explicit bound
  `Papers.arxiv_2406_12343.norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_zero_le`
  ($\le 22 C_{1,3}^2 \|x\|_{2,\infty} h^4$) and asymptotic rate `isBigO_norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_zero` (`O(h^4)`), feeding directly into the complete proof of Theorem 5 for all $r \ge 0$ in `Papers/arxiv_2406_12343/ConvergenceTheorems.lean`.

## Source & Attribution

- **Title**: *A note on improvement by iteration for the approximate solutions of second kind Fredholm integral equations with Green's kernels*
- **Author(s)**: Gobinda Rakshit, Shashank K. Shukla, Akshay S. Rane
- **Copyright**: Copyright © 2024 Gobinda Rakshit, Shashank K. Shukla, Akshay S. Rane (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.12343 (`arXiv:2406.12343`, formalized from `arXiv:2406.12343v2`); DOI: https://doi.org/10.1007/s41478-025-00882-0; J Anal 33, 1599-1621 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Architecture & Module Map

The operator-theoretic backbone for second-kind Fredholm projection, Sloan iterated, Kulkarni modified, and iterated modified methods (including the Nyström factorization resolvent lift and eventual Banach-space error bounds) is formalized paper-independently in `PaperLib.NumericalAnalysis.Collocation.IteratedProjection` (`IntegralEquation.*`). The paper-specific formalization under `Papers.arxiv_2406_12343` comprises 15 modules:

| Module (`Papers.arxiv_2406_12343.*`) | Source references (`GR-AR-SS_F.tex`) | Key mathematical contents |
|:--- |:--- |:--- |
| `ConfluentDividedDiff` | Eq. (2.2), Eq. (2.3), Lemma 2.1, Lemma 2.2 | Permutation-invariant `confluentDivDiff`, coalescent step recurrences, Taylor jet extensions, node differentiation |
| `PiecewisePolySpace` | Eq. (2.2), Eq. (2.3), line 636 | Uniform mesh `meshStep`, symmetric `(2r + 1)`-point nodes, nodal polynomial $\Psi_j$ with $\int_{t_{j-1}}^{t_j} \Psi_j = 0$, $X_n \le L^\infty[0, 1]$ of dimension $n(2r + 1)$ |
| `PiecewiseInterpolation` | Eq. (2.2), Eq. (2.3) | Hahn–Banach interpolatory projection $P_n : L^\infty([0, 1]) \to X_n$, uniform bound $\Lambda_r$, strong convergence on $C([0, 1], \mathbb{R})$, $C^1$ and $C^{2r+1}$ error bounds |
| `GreenKernel` | Eq. (2.1) | Closed triangles $\Omega_1, \Omega_2$, `IsGreenKernel α κ₁ κ₂`, `greenGlue`, Schwarz mixed partials `partialDeriv2D`, constants $C_1, M_l$, and `cNormIcc` |
| `GreenFredholm` | Eq. (1.1), Eq. (1.2) | Compact Fredholm operators `greenFredholmFromLpCLM`, `greenFredholmCLM`, `greenFredholmLpEndCLM`, Fredholm alternative invertibility of $I - K$ |
| `GreenLeibnizOne` | Eq. (2.1) | First-order Leibniz rule on $K y$ (`1 ≤ α`) and $\lVert (K y)' \rVert_\infty \le C_1 \lVert y \rVert_\infty$ |
| `GreenLeibnizTwo` | Eq. (2.1) | Second-order Leibniz rule on $K x$ (`2 ≤ α`) with diagonal jump term and $\lVert K x \rVert_{2, \infty}$ estimate |
| `DividedDifferenceBounds` | Lemma 2.1, Lemma 2.2, Proposition 1, Eq. (3.5) | Confluent divided-difference bounds on $K x$ (`O(h^{-2r})`) and Proposition 1 ($\lVert K(I - P_n)x \rVert_\infty \le 2 C_1 \lVert x \rVert_{2r+2,\infty} h^{2r+2}$) |
| `DividedDifferenceEstimates` | Proposition 2, Proposition 3 (`r ≥ 1`), Eq. (3.7) | Proposition 2 (`r ≥ 1` and `r = 0`), Proposition 3 (`r ≥ 1`, $O(h^{2r+3})$), and $O(h)$ operator-norm bounds on $(I - P_n) K$ and $K(I - P_n)K(I - P_n)$ |
| `ZeroDegreeSecondDeriv` | Proposition 3 (`r = 0`) | Third-order kernel constant $C_{1,3}$, fixed-domain Leibniz differentiation, and $O(h^2)$ midpoint second-derivative cancellation |
| `ZeroDegreeCellDeriv` | Proposition 3 (`r = 0`) | Cellwise $C^2$ decomposition and Lipschitz/Taylor estimates for $K(I - P_{n,0})x$ |
| `ZeroDegreeSuperconvergence` | Proposition 3 (`r = 0`, repaired) | Proof of $\lVert K(I - P_{n,0})K(I - P_{n,0})x \rVert_\infty \le 22 C_{1,3}^2 \lVert x \rVert_{2,\infty} h^4$ for `3 ≤ α` and $x \in C^2([0, 1])$, plus unified `cases` statement |
| `ZeroDegreeCounterexample` | Proposition 3 (`GR-AR-SS_F.tex:696`) | Explicit $C^1([0, 1])$ lacunary cosine series `counterexampleInput` proving $\lVert K_{\mathrm{Dir}}(I - P_{n,0})K_{\mathrm{Dir}}(I - P_{n,0})x \rVert_\infty \ne O(h^4)$ |
| `NonGaussAndDirichletWitness` | Section 4 (lines 854–885) | Non-Gauss off-midpoint example ($\tau_j = (3j-2)/(3n)$, $\phi(s) = 4s$) failing superconvergence ratio; non-$C^1$ Dirichlet Sturm–Liouville kernel witness |
| `ConvergenceTheorems` | Eqs. (3.1)–(3.4), Theorem 4, Theorem 5 | Nyström invertibility lift, Theorem 4 ($O(h^{2r+1})$ / $O(h^{2r+2})$), Theorem 5 ($O(h^{2r+2})$ / $O(h^3)$ and $O(h^{2r+3})$ / $O(h^4)$), and joint witness instantiations `dirichletWitness_theorem4` / `dirichletWitness_theorem5` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2406_12343
lake exe axioms --module Papers.arxiv_2406_12343
```
