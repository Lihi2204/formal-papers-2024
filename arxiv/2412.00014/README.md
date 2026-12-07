# Carleman Linearization of Partial Differential Equations (`arXiv:2412.00014v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tamás Á. Vaszary, *Carleman Linearization of Partial Differential Equations* (`arXiv:2412.00014v1`).

## Formalization Notes

The items below document minor typographical discrepancies observed in the compiled LaTeX source of Tamás Á. Vaszary, *Carleman Linearization of Partial Differential Equations* (`arXiv:2412.00014v1`, `arxiv.tex`), along with how they are handled in the Lean 4 formalization.

1. **Bottom subdiagonal entry of the truncated ODE matrix (`sec:truncation_ODE`, `arxiv.tex:154`)**
   - *Source text*: In the explicit block-matrix display for $\mathcal{A}_N$, row $N$, column $N - 1$ is printed as $A_N^{N-1}$, whereas the preceding blockwise evolution system `\eqref{eq:dzidt}` (`arxiv.tex:128`) specifies $A_{i-1}^i \mathbf{z}_{i-1}$ for $i = N$ (i.e. $A_{N-1}^N$) and the PDE counterpart `\eqref{eq:carlemanmatrix_2}` (`arxiv.tex:303`) prints $A_{N-1}^N(\mathbfcal{X}_N)$.
   - *Concrete mismatch*: For $n = 2$ and $N = 2$, block $A_2^1$ has shape $2^1 \times 2^2 = 2 \times 4$, whereas row $2$ has height $2^2 = 4$ and $\mathbf{z}_1 \in \mathbb{R}^2$ has length $2$; only $A_1^2 \in \mathbb{R}^{4 \times 2}$ matches the row/column dimensions.
   - *Formalization*: `carlemanBlockEntry` and `carlemanMatrix_mulVec_add_force_block_last` in `OdeCarleman.lean` use `carlemanBlock n F₀ F₁ F₂ N 0` ($A_{N-1}^N$), matching `\eqref{eq:dzidt}` and `\eqref{eq:carlemanmatrix_2}`.

2. **Scalar dimension $n = 1$ in the closed-form formula for $\Delta$ (`sec:truncation_ODE`, `arxiv.tex:120`)**
   - *Source text*: Defines $\Delta := n + n^2 + \dots + n^N = \frac{n^{N+1} - n}{n - 1}$, and Section 3.2 (`sec:truncation_pde`, `arxiv.tex:274`) reuses $\Delta$ from `\eqref{eq:delta_def}` including for scalar PDEs ($n = 1$) such as Burgers' equation in Section 4.1 (`arxiv.tex:333`).
   - *Concrete mismatch*: At $n = 1$ (e.g., $N = 2$), the summation gives $\Delta = \sum_{m=1}^2 1^m = 2$, whereas the quotient $(n^{N+1} - n)/(n - 1)$ has denominator $n - 1 = 0$.
   - *Formalization*: `carlemanDim n N` in `OdeIndex.lean` is defined by the summation $\sum_{m=0}^{N-1} n^{m+1}$, with `carlemanDim_one_left : carlemanDim 1 N = N` for $n = 1$ and `carlemanDim_eq_div` / `carlemanDim_cast_eq` guarded by `1 < n`.

3. **Spatial dimension typo in the truncated PDE state signature (`sec:truncation_pde`, `arxiv.tex:274`)**
   - *Source text*: Writes $\mathbf{z}(\mathbfcal{X}_N) : \mathbb{R}^{m \cdot n} \times \mathbb{R}_{\ge 0} \to \mathbb{R}^\Delta$ where $m$ is the spatial dimension, $n$ is the number of dependent field components, and $\mathbfcal{X}_N = (\mathbf{x}_1, \dots, \mathbf{x}_N)$ consists of $N$ spatial copies.
   - *Concrete mismatch*: For $m = 1, n = 1, N = 2$, $N$ copies of $\mathbb{R}^m$ give spatial dimension $m \cdot N = 2 \neq 1 = m \cdot n$ (and each block $\mathbf{z}_i$ depends on $i$ copies up to $i = N$, not $n$).
   - *Formalization*: `PdeCarlemanState X n N` in `PdeCarleman.lean` types each block $m \in \{0, \dots, N - 1\}$ with spatial arguments `Fin (m.1 + 1) → X` ($m + 1$ copies of $X$, up to $N$ copies at the top block).

## Source & Attribution

- **Title**: *Carleman Linearization of Partial Differential Equations*
- **Author(s)**: Tamas Vaszary
- **Copyright**: Copyright © 2024 Tamas Vaszary (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.00014 (`arXiv:2412.00014v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, propositions, and theorems in this directory are proved completely (`sorry`-free) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or external literature pillars.

- **Section 2 (Carleman linearization of ODEs)**: [`OdeIndex.lean`](Papers/arxiv_2412_00014/OdeIndex.lean), [`OdeKronecker.lean`](Papers/arxiv_2412_00014/OdeKronecker.lean), and [`OdeCarleman.lean`](Papers/arxiv_2412_00014/OdeCarleman.lean) formalize lexicographic Kronecker powers $\mathbf{u}^{\otimes i} \in \mathbb{R}^{n^i}$, single-factor insertions $\mathbb{I}_n \otimes \cdots \otimes F_j \otimes \cdots \otimes \mathbb{I}_n$, the infinite tridiagonal linear ODE system (`ode_carleman_infinite_system`), truncated dimension $\Delta = \sum_{m=1}^N n^m$, block-tridiagonal system $\frac{\mathrm{d}\mathbf{z}}{\mathrm{d}t} = \mathcal{A}_N\mathbf{z} + b_N$, explicit variation-of-constants solution (`carlemanTruncatedSol_hasDerivAt`, `carlemanTruncatedSol_unique`), truncation residual (`ode_carleman_truncation_residual`), and exactness when $F_2 = 0$.
- **Section 3 (Carleman linearization of PDEs)**: [`PdeOperators.lean`](Papers/arxiv_2412_00014/PdeOperators.lean) and [`PdeCarleman.lean`](Papers/arxiv_2412_00014/PdeCarleman.lean) formalize continuous Kronecker powers, variable-change operators $\overrightarrow{\big|}$ and their Dirac delta integral representation (`integral_dirac_varReplace`), linear operator domains $V_1 \subseteq (X \to \mathbb{R})$ and $V_2 \subseteq (X \times X \to \mathbb{R})$, the infinite tridiagonal PDE Carleman system (`pde_carleman_infinite_system`), finite-level truncation and residual (`pdeCarlemanOp_apply_add_force`, `pde_carleman_truncation_residual`), nilpotent block-exponential solution when $F_0 = 0$ and $F_1 = 0$ (`pdeCarlemanNilpotentExp_apply_block`, `pdeCarlemanNilpotentSol_hasDerivAt`), and global variation-of-constants existence and uniqueness for bounded operators on Banach spaces (`pdeCarlemanBoundedSol_hasDerivAt`, `pdeCarlemanBoundedSol_unique`). Note that for general unbounded partial differential operators, the operator exponential in Section 3.2 is formal in the source paper; rigorously proved solutions cover the nilpotent regime ($F_0 = 0, F_1 = 0$) on arbitrary domains and bounded linear operators $\mathcal{A} \in \mathcal{L}(W)$ on Banach spaces.
- **Section 4 (Applications to Burgers' and Vlasov equations)**: [`BurgersCarleman.lean`](Papers/arxiv_2412_00014/BurgersCarleman.lean) and [`VlasovCarleman.lean`](Papers/arxiv_2412_00014/VlasovCarleman.lean) instantiate the PDE Carleman framework on 1D viscous and inviscid Burgers' equation (including non-uniqueness of $F_2$, explicit tridiagonal operators, nilpotent upper-triangular exponential, and level-1 Taylor expansion) and the 1D two-species Vlasov equation (with cumulative integral-differential operators and a positive Gaussian phase-space non-vacuity witness).

## Modules

- [`Papers/arxiv_2412_00014.lean`](Papers/arxiv_2412_00014/) — umbrella export module
- [`OdeIndex.lean`](Papers/arxiv_2412_00014/OdeIndex.lean) — tuple and Carleman block index equivalences
- [`OdeKronecker.lean`](Papers/arxiv_2412_00014/OdeKronecker.lean) — finite-dimensional Kronecker powers and operator insertions
- [`OdeCarleman.lean`](Papers/arxiv_2412_00014/OdeCarleman.lean) — infinite and truncated ODE Carleman systems
- [`PdeOperators.lean`](Papers/arxiv_2412_00014/PdeOperators.lean) — continuous Kronecker powers, variable-change operators, and infinite PDE system
- [`PdeCarleman.lean`](Papers/arxiv_2412_00014/PdeCarleman.lean) — truncated PDE Carleman system, nilpotency, and Banach-space variation of constants
- [`BurgersCarleman.lean`](Papers/arxiv_2412_00014/BurgersCarleman.lean) — Burgers' equation Carleman linearization and inviscid Taylor series
- [`VlasovCarleman.lean`](Papers/arxiv_2412_00014/VlasovCarleman.lean) — 1D two-species Vlasov equation Carleman linearization

## Typographical Notes

See `## Formalization Notes` for minor typographical notes observed in `arXiv:2412.00014v1`.
