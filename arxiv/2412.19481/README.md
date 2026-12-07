# Formalization of *A Tensor's Spectral Bound on the Clique Number* (`arXiv:2412.19481v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chunmeng Liu and Changjiang Bu, *A tensor's spectral bound on the clique
number* (`arXiv:2412.19481v1`, `1.tex`).

## Formalization Notes

Source paper: Chunmeng Liu and Changjiang Bu, *A tensor's spectral bound on the clique number*, `arXiv:2412.19481v1` (`1.tex`).

All numbered theorems, lemmas, and remarks of `arXiv:2412.19481v1` — specifically `\label{thm main}`, and the Section 3 Remark (`\label{equ niki_2002}`, and the `\cite{Erdos_1962}` bound) — hold as stated on nonempty finite simple graphs.

Two inline Section 2 textbook-recall equality statements in `1.tex` omit standard side conditions and are recorded below together with counterexamples and repaired characterizations. (Three minor intermediate proof-text slips in Section 3 — writing `ω` in place of the part size `m = n / ω` in `1.tex:350–359`, omitting a factor at `t = 2` in `ρ_t(\hat{G}) ≤ (ε')^{(t-1)/t} / (t-1)! · n^{t-1}` in `1.tex:414–417`, and writing `(t-2)/2` and subtracting `ε` in `δ` in `1.tex:425–428` — do not affect any theorem statement and are handled directly in the proofs of `MainBounds.lean` and `SpectralStability.lean`.)

---

### 1. Hölder Equality Condition (`1.tex`, lines 249–254)

- **Source location**: `1.tex` (`arXiv:2412.19481v1`), Section 2, lines 249–254:
  > "If the positive numbers $p$ and $q$ satisfy $\frac{1}{p}+\frac{1}{q}=1$, then $\sum_{i=1}^{n}x_{i}y_{i}\leq(\sum_{i=1}^{n}x_{i}^{p})^{\frac{1}{p}}(\sum_{i=1}^{n}y_{i}^{q})^{\frac{1}{q}}$ with equality holding if and only if $x$ and $y$ are proportional."
- **Mathematical note and counterexample**: For conjugate exponents $p \neq q$, equality in Hölder's inequality holds if and only if the powered vectors $(x_i^p)$ and $(y_i^q)$ are proportional ($a x_i^p = b y_i^q$ for some $a, b \ge 0$ not both zero), rather than $x$ and $y$ themselves. Taking $n = 2$, $p = 3$, $q = \frac{3}{2}$, $x = (1, 2)$, and $y = (1, 4)$ gives $\sum_{i=1}^2 x_i y_i = 9 = (1 + 8)^{1/3}(1 + 8)^{2/3}$, whereas $x$ and $y$ are not proportional.
- **Lean counterexample**: `Papers.arxiv_2412_19481.holder_proportional_vectors_counterexample` in `Papers/arxiv_2412_19481/Preliminaries.lean`.
- **Amended Lean theorem**: `Papers.arxiv_2412_19481.holder_ineq_and_eq_iff` in `Papers/arxiv_2412_19481/Preliminaries.lean` (characterizing equality via `∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i ∈ s, a * x i ^ p = b * y i ^ q`, deduced from `Real.finset_sum_mul_eq_rpow_mul_rpow_iff` in `PaperLib/Analysis/Convex/NewtonMaclaurin.lean`).

---

### 2. Maclaurin Equality Condition at `k = 1` (`1.tex`, lines 255–259)

- **Source location**: `1.tex` (`arXiv:2412.19481v1`), Section 2, lines 255–259:
  > "...for each $k\in\{1,2,\ldots,n\}$, $\frac{x_{1}+\cdots+x_{n}}{n}\geq(\frac{\sum_{1\le i_1 < \dots < i_k \le n} x_{i_1}\cdots x_{i_k}}{\binom{n}{k}})^{\frac{1}{k}}$, the equality holds if and only if $x_{1}=\cdots=x_{n}$."
- **Mathematical note and counterexample**: At $k = 1$, the first elementary symmetric mean equals $\frac{x_1 + \cdots + x_n}{n}$ identically, so equality holds for every nonnegative vector regardless of whether its coordinates coincide. Taking $n = 2$, $k = 1$, and $x = (0, 1)$ gives $\frac{1}{2}$ on both sides while $x_1 \neq x_2$.
- **Lean counterexample**: `Papers.arxiv_2412_19481.maclaurin_k_one_counterexample` in `Papers/arxiv_2412_19481/Preliminaries.lean`.
- **Amended Lean theorem**: `Papers.arxiv_2412_19481.maclaurin_eq_avg_iff` in `Papers/arxiv_2412_19481/Preliminaries.lean` (requiring `2 ≤ k`, deduced from `Finset.esymmSum_eq_choose_mul_avg_pow_iff_of_nonneg` in `PaperLib/Analysis/Convex/Maclaurin.lean`).

## Source & Attribution

- **Title**: *A tensor's spectral bound on the clique number*
- **Author(s)**: Chunmeng Liu, Changjiang Bu
- **Copyright**: Copyright © 2026 Chunmeng Liu, Changjiang Bu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.19481 (`arXiv:2412.19481v1` / `arXiv:2412.19481v1`); DOI: https://doi.org/10.1016/j.disc.2025.114694; *Discrete Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, and remark in `arXiv:2412.19481v1` (`1.tex`, Sections 1–3) is formalized inside `namespace Papers.arxiv_2412_19481` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and zero open-conjecture or preprint hypotheses. All cited background results — Qi's symmetric-tensor variational formula, the Liu–Bu clique-counting inequality, the Erdős–Frankl–Rödl clique-removal lemma, the Sós–Straus clique-counting ratio, Erdős–Simonovits Turán stability, Nikiforov's spectral bounds, Erdős's clique-counting bound (`\cite{Erdos_1962}`), and the Hölder and Newton–Maclaurin inequalities — are proved from `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms.

## Module Map

### Reusable Background Modules (`PaperLib/`)

| Module | Mathematical Scope |
|:--- |:--- |
| `PaperLib/Analysis/Convex/NewtonMaclaurin.lean` | Finite-sum Hölder equality characterization and Newton–Maclaurin elementary symmetric mean inequalities |
| `PaperLib/Combinatorics/ExtremalGraphTheory/SosStraus.lean` | Clique polynomials, clique Lagrangians, Sós–Straus (1982) clique-ratio inequality, and Zykov/Turán clique bounds |
| `PaperLib/Combinatorics/ExtremalGraphTheory/TuranEditStability.lean` | Symmetric-difference graph edit distance, Erdős–Frankl–Rödl clique removal, and Erdős–Simonovits Turán stability |
| `PaperLib/Combinatorics/SpectralGraph/CliqueTensor.lean` | Order-`t` clique hypergraph and adjacency tensor `SimpleGraph.cliqueTensor`, spectral radius `SimpleGraph.cliqueSpectralRadius`, and Liu–Bu (2023) `t`-clique degree bound |

### Paper Modules (`Papers/arxiv_2412_19481/`)

- `Papers/arxiv_2412_19481/Preliminaries.lean`: Section 1–2 definitions and preliminary lemmas (`\label{equ1}`, `t = 2` adjacency specialization, and Hölder/Maclaurin inequalities with counterexamples for the inline equality conditions).
- `Papers/arxiv_2412_19481/MainBounds.lean`: Zykov partial-derivative shift identity, high-order Motzkin–Straus theorem, principal unit eigenvector and Rayleigh–clique-polynomial identity, Theorem `\label{thm main}` (clique-tensor spectral upper bound and complete regular `ω`-partite equality), and `K_{2,2,2}` sharpness witness.
- `Papers/arxiv_2412_19481/UnicyclicComparison.lean`: Section 3 Remark — Nikiforov's (2002) bound, unique triangle and `ρ_3(F) = 1` on unicyclic girth-`3` graphs, comparison of `\label{inequ niki}` vs `\label{inequ our}` with a witness on `SimpleGraph.pawGraph`, and spectral proof of Erdős's (1962) clique-counting bound (`\cite{Erdos_1962}`).
- `Papers/arxiv_2412_19481/SpectralStability.lean`: `t`-clique difference hypergraph, Theorem `\label{thm1}` (`cliqueSpectralRadius_turan_stability`), Theorem `\label{thm Nikiforov}` (`nikiforov_adjSpectralRadius_turan_stability`), and an intended-domain joint non-vacuity witness on complete regular tripartite graphs.
- `Papers/arxiv_2412_19481.lean`: Umbrella module re-exporting all four paper modules.
- `## Formalization Notes`: Notes on two inline Section 2 textbook equality conditions and minor Section 3 proof-text typos in `arXiv:2412.19481v1`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2412_19481'
lake exe axioms --module 'Papers.arxiv_2412_19481'
```
