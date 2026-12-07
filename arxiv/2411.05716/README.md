# Classification of $(\rho,\tau,\sigma)$-Derivations of Two-Dimensional Left-Symmetric Dialgebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Basdouri Imed and Bouzid Mosbahi, *"Classification of $(\rho,\tau,\sigma)$-derivations of two-dimensional left-symmetric dialgebras"* (`arXiv:2411.05716v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2411.05716v1`). Each item is accompanied by a formally verified example or counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2411_05716/ErrataCounterexamples.lean).

### 1. Bivariate Polynomial Dialgebra Formulas (Section 2, Example 2.5, `main.tex:185–198`)

- **Source statement**: Example 2.5 writes the left and right products on $\mathbb{K}[p, q]$ as
  $$\phi(p,q) \dashv \psi(p,q) = \phi(p,q) \dashv \psi(q,q), \qquad \phi(p,q) \vdash \psi(p,q) = \phi(p,q) \vdash \psi(p,q).$$
- **Note**: The formulas are self-referential, and replacing $\dashv, \vdash$ on the right-hand sides by ordinary polynomial multiplication yields $\phi(p,q)\psi(q,q)$ and $\phi(p,q)\psi(p,q)$, which violates the dialgebra identity $(x \vdash y) \vdash z = (x \dashv y) \vdash z$ (for instance at $\phi = 1$, $\psi = p$, $\chi = 1$). The standard bivariate polynomial dialgebra uses $\phi(p,q) \dashv \psi(p,q) = \phi(p,q)\psi(q,q)$ and $\phi(p,q) \vdash \psi(p,q) = \phi(q,q)\psi(p,q)$.
- **Formalization**: [`Preliminaries.lean`](Papers/arxiv_2411_05716/Preliminaries.lean) defines `BivariatePolyDialgebra` with the corrected diagonal-evaluation products and proves `LeftSymmetricDialgebraRing (BivariatePolyDialgebra K)` over any commutative ring `K`; [`ErrataCounterexamples.lean`](Papers/arxiv_2411_05716/ErrataCounterexamples.lean) proves `erratum_example2_6_printed_axiom2_fails` and `erratum_example2_6_corrected_axiom2_holds`.

### 2. Sign Omission and Parameter Restriction in Proposition 3.2 (Section 3, `main.tex:237, 240, 248, 256`)

- **Source statement**:
  1. Line 237 states $\mathrm{Der}_{(0,1,1)} S = \{ d \in \mathrm{End}\, S \mid d(p) \ast q = p \ast d(q) \}$ and line 240 states $\mathrm{Der}_{(0,1,\delta)} S = \{ d \in \mathrm{End}\, S \mid d(p) \ast q = \delta\, p \ast d(q) \}$.
  2. Line 248 asserts that for $\rho \neq 0$, applying $d$ to the left-symmetric dialgebra identities forces $\tau(\tau - \rho) = 0$ and $\sigma(\sigma - \rho) = 0$.
  3. Line 256 writes $\mathrm{Der}_{(\rho,\tau,\sigma)} S = \mathrm{Der}_{(1, \tau/\rho, \sigma)} S$ instead of $\mathrm{Der}_{(1, \tau/\rho, \sigma/\rho)} S$.
- **Note**:
  1. By Definition 3.1 (`main.tex:220–225`), setting $\rho = 0$ gives $0 = \tau d(p) \ast q + \sigma p \ast d(q)$, so $(0, 1, 1)$ is characterized by $d(p) \ast q + p \ast d(q) = 0$ and $(0, 1, \delta)$ by $d(p) \ast q + \delta (p \ast d(q)) = 0$ (as the proof itself writes in equations (3)–(4) at `main.tex:305, 309`). On $L^6_2(1)$ over $\mathbb{Q}$, the identity map satisfies $d(p) \ast q = p \ast d(q)$ yet is not a $(0, 1, 1)$-derivation (`erratum_prop3_2_zero_one_one_sign`).
  2. The polynomial restriction $\tau(\tau - \rho) = 0, \sigma(\sigma - \rho) = 0$ does not hold for general left-symmetric dialgebras: on the two-dimensional nilpotent left-symmetric dialgebra `NilpotentTwoDimDialgebra` ($e_1 \dashv e_1 = e_2$, all other basis products zero), the diagonal endomorphism $\operatorname{diag}(1, 2)$ is a $(1, 3, -1)$-derivation even though $3(3 - 1) \neq 0$ and $(-1)(-1 - 1) \neq 0$ (`erratum_prop3_2_parameter_restriction_fails`).
  3. Dividing $\rho d(p \ast q) = \tau d(p) \ast q + \sigma p \ast d(q)$ by $\rho \neq 0$ rescales both $\tau$ and $\sigma$ by $\rho^{-1}$ (`rhoTauSigmaDer_eq_one_div_of_ne_zero` in [`Preliminaries.lean`](Papers/arxiv_2411_05716/Preliminaries.lean)).

### 3. Degenerate Two-Dimensional Left-Symmetric Dialgebras in Theorem 4.1 (Section 4, `main.tex:351–360, 479`)

- **Source statement**: Theorem 4.1 states that every two-dimensional left-symmetric dialgebra belongs to one of the six classes $L^1_2$–$L^6_2$, and the Conclusion (`main.tex:479`) states that the generalized derivation space has dimension ranging from $0$ to $2$.
- **Note**: Theorem 4.1 lists only non-degenerate classes (all of which have $e_2 \dashv e_2 \neq 0$) and omits degenerate/associative two-dimensional left-symmetric dialgebras such as the zero dialgebra `NullDialgebra (Fin 2 → ℚ)`, which is not isomorphic to any $L^1_2$–$L^6_2$ and has $\dim_{\mathbb{Q}} \mathrm{Der}_{(\rho,\tau,\sigma)}(\mathrm{NullDialgebra}(\mathbb{Q}^2)) = 4$ for every $(\rho, \tau, \sigma)$.
- **Formalization**: `erratum_thm4_1_nullDialgebra_finrank_four` and `erratum_thm4_1_nullDialgebra_not_iso_L1_through_L6` in [`ErrataCounterexamples.lean`](Papers/arxiv_2411_05716/ErrataCounterexamples.lean).

### 4. Boundary Case $b = 0$ for $L^1_2(a, b)$ at $(1, 1, 1)$ (Section 4, Table 1, `main.tex:368`)

- **Source statement**: Table 1 records $\mathrm{Der}_{(1,1,1)}(L^1_2(a, b)) = \left\{ \begin{pmatrix} \frac{d_{12}(a-1)}{b} & d_{12} \\ 0 & 0 \end{pmatrix} \right\}$ of dimension $1$ for all $a \neq 0$ and $b \in \mathbb{K}$.
- **Note**: The scalar system gives $b d_{11} = (a - 1) d_{12}$ and $d_{21} = d_{22} = 0$. When $b \neq 0$ this indeed has dimension $1$, whereas at $b = 0$ the condition becomes $(a - 1) d_{12} = 0$, which has dimension $2$ when $a = 1$ (and dimension $1$ when $a \neq 1$).
- **Formalization**: `L1Algebra.finrank_rhoTauSigmaDer_one_one_one` (for $b \neq 0$) in [`ClassificationTableOne.lean`](Papers/arxiv_2411_05716/ClassificationTableOne.lean) and `erratum_table1_L1_one_one_one_at_zero` (showing $\dim_{\mathbb{Q}} \mathrm{Der}_{(1,1,1)}(L^1_2(1, 0)) = 2$) in [`ErrataCounterexamples.lean`](Papers/arxiv_2411_05716/ErrataCounterexamples.lean).

### 5. Typographical Formula and Dimension in Table 2 for $L^4_2(c)$ at $(1, 1, 0)$ (Section 4, Table 2, `main.tex:426`)

- **Source statement**: Table 2 lists $\mathrm{Der}_{(1,1,0)}(L^4_2(c)) = \left\{ \begin{pmatrix} d_{11} & -b d_{11} + b d_{22} \\ 0 & d_{22} \end{pmatrix} \right\}$ of dimension $2$.
- **Note**: This row repeats the $(1, 1, 0)$ entry of $L^3_2(b)$ (referencing a parameter $b$ absent from $L^4_2(c)$). Solving the system for $L^4_2(c)$ at $(1, 1, 0)$ gives $d_{11} = d_{22}$ and $d_{12} = d_{21} = 0$, i.e., scalar multiples of the identity matrix, of dimension $1$.
- **Formalization**: `L4Algebra.mem_rhoTauSigmaDer_one_one_zero_iff` and `L4Algebra.finrank_rhoTauSigmaDer_one_one_zero` in [`ClassificationTableTwo.lean`](Papers/arxiv_2411_05716/ClassificationTableTwo.lean), and `erratum_table2_L4_one_one_zero_finrank_one` in [`ErrataCounterexamples.lean`](Papers/arxiv_2411_05716/ErrataCounterexamples.lean).

### 6. $(0, 1, \delta)$ Entries in Tables 1 and 2 (Section 4, `main.tex:382, 399, 415, 438, 454, 471`)

- **Source statement**: For $\delta \in \mathbb{K} \setminus \{0, 1\}$, Tables 1 and 2 list $\dim \mathrm{Der}_{(0,1,\delta)}(L^k_2) = 1$ (diagonal matrices) for $k = 1, \dots, 5$ and $\dim \mathrm{Der}_{(0,1,\delta)}(L^6_2(a)) = 2$.
- **Note**: Because of the sign omission in Proposition 3.2 (Item 2 above), the tables solve $d(p) \ast q = \delta p \ast d(q)$ rather than $d(p) \ast q + \delta p \ast d(q) = 0$. Under Definition 3.1, the $(0, 1, \delta)$ system contains $(\delta + 1) d_{22} = 0$ and $d_{11} = -\delta d_{22}$ (or $d_{22} = -\delta d_{11}$), so $\mathrm{Der}_{(0,1,\delta)}(L^k_2) = \{0\}$ (dimension $0$) for every $\delta \notin \{0, -1\}$, and equals the one-dimensional space of scalar matrices $\operatorname{diag}(t, t)$ at $\delta = -1$ (for $\operatorname{char} \mathbb{K} \neq 2$).
- **Formalization**: Exact characterizations and dimension formulas for general $\delta$ and at $\delta = -1$ in [`ClassificationTableOne.lean`](Papers/arxiv_2411_05716/ClassificationTableOne.lean) and [`ClassificationTableTwo.lean`](Papers/arxiv_2411_05716/ClassificationTableTwo.lean), with concrete witnesses in [`ErrataCounterexamples.lean`](Papers/arxiv_2411_05716/ErrataCounterexamples.lean).

### 7. Additional Boundary Conditions in Tables 1 and 2: $a \neq 0$ for $L^5_2(a, c)$ and $\operatorname{char}(\mathbb{K}) \neq 2$ for $(0, 1, 1)$ (Section 4, `main.tex:351–471`)

- **Boundary condition $a \neq 0$ on $L^5_2(a, c)$**: Theorem 4.1 (`main.tex:358`) imposes only $a \neq 1$ on $L^5_2(a, c)$, whereas the Table 2 entries for $L^5_2(a, c)$ at $(1, 1, 0)$, $(1, 0, 0)$, $(0, 1, 1)$, $(0, 0, 1)$, $(0, 1, \delta)$, and $(0, 1, -1)$ require $a \neq 0$ (at $a = 0$, the product $e_2 \vdash e_1 = a e_1$ vanishes and the solution space enlarges). The corresponding theorems for `L5Algebra` in [`ClassificationTableTwo.lean`](Papers/arxiv_2411_05716/ClassificationTableTwo.lean) therefore carry the explicit hypothesis `ha : a ≠ 0`.
- **Characteristic hypothesis $\operatorname{char}(\mathbb{K}) \neq 2$ at $(0, 1, 1)$**: Across all six families $L^1_2$–$L^6_2$ in Tables 1 and 2, the triviality of $\mathrm{Der}_{(0,1,1)}(L^k_2)$ depends on $(2 : \mathbb{K}) \neq 0$, because the $(0, 1, 1)$ scalar system yields $2 d_{22} = 0$, which fails to force $d_{22} = 0$ in characteristic $2$. The `(0, 1, 1)` classification and dimension theorems across `L1Algebra`–`L6Algebra` in [`ClassificationTableOne.lean`](Papers/arxiv_2411_05716/ClassificationTableOne.lean) and [`ClassificationTableTwo.lean`](Papers/arxiv_2411_05716/ClassificationTableTwo.lean) therefore explicitly assume `h2 : (2 : K) ≠ 0`.

## Source & Attribution

- **Title**: Classification of $(\rho,\tau,\sigma)$-derivations of two-dimensional left-symmetric dialgebras
- **Authors**: Basdouri Imed, Bouzid Mosbahi
- **Source**: `arXiv:2411.05716` (`arXiv:2411.05716v1`), <https://arxiv.org/abs/2411.05716>
- **Copyright**: Copyright (c) 2024 the author(s)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties
- **Adaptation notice**: Mathematical definitions, propositions, theorems, and classification tables from `main.tex` (`arXiv:2411.05716v1`) have been translated and formalized in Lean 4 under `namespace Papers.arxiv_2411_05716`, with boundary conditions and minor algebraic discrepancies documented and verified in `## Formalization Notes` and [`ErrataCounterexamples.lean`](Papers/arxiv_2411_05716/ErrataCounterexamples.lean). No endorsement by the original authors is implied.

## Overview of Formalized Modules

All declarations live inside `namespace Papers.arxiv_2411_05716` and are built directly on canonical carriers from `Mathlib` and `PaperLib.Algebra.Dialgebra.{Basic,LeftSymmetric,GeneralizedDerivation}`:

1. **[`Preliminaries.lean`](Papers/arxiv_2411_05716/Preliminaries.lean)** (Sections 2–3 and Section 4 structure-constant equations):
   - Diassociative and left-symmetric dialgebra definitions (Definitions 2.1–2.3), bijective morphisms (`dialgebraEquiv_of_bijective`, Remark 2.1), pre-Lie and associative algebra embeddings (`preLie_is_leftSymmetricDialgebra`, `assocAlgebra_is_leftSymmetricDialgebra`, Example 2.4), the bivariate polynomial dialgebra `BivariatePolyDialgebra K` on `MvPolynomial (Fin 2) K` (Example 2.5), and derivations / characteristically nilpotent dialgebras (Definitions 2.6–2.7).
   - $(\rho, \tau, \sigma)$-derivations (`RhoTauSigmaDer K S ρ τ σ`, Definition 3.1), projectivization and reduction to the eight normalized parameter families (Proposition 3.2), the commutator theorem $[d_1, d_2] \in \mathrm{Der}_{(\rho^2, \tau^2, \sigma^2)}(S)$ (Proposition 3.3), isomorphism invariance of $\dim_K \mathrm{Der}_{(\rho,\tau,\sigma)}(S)$ (Remark 3.1), and basis reduction (`mem_rhoTauSigmaDer_iff_basis`).
2. **[`TwoDimAlgebras.lean`](Papers/arxiv_2411_05716/TwoDimAlgebras.lean)** (Section 4, Theorem 4.1):
   - Coordinate representation `TwoDimBase K S` identifying two-dimensional modules with `Fin 2 → K`, matrix entry accessors (`m11`, `m12`, `m21`, `m22`), endomorphism constructor `mkEnd`, and rank lemmas (`finrank_eq_zero_of_eq_zero`, `finrank_eq_one_of_param`, `finrank_eq_two_of_param`).
   - Concrete two-dimensional left-symmetric dialgebras `L1Algebra K a b`, `L2Algebra K b c`, `L3Algebra K b`, `L4Algebra K c`, `L5Algebra K a c`, and `L6Algebra K a` over any commutative ring `K`, equipped with verified `LeftSymmetricDialgebraRing` instances and basis product formulas.
3. **[`MatrixEquations.lean`](Papers/arxiv_2411_05716/MatrixEquations.lean)** (Section 4):
   - Explicit scalar systems characterizing membership `d ∈ RhoTauSigmaDer K S ρ τ σ` in terms of `(m11 d, m12 d, m21 d, m22 d)` for each of the six families $L^1_2$–$L^6_2$.
4. **[`ClassificationTableOne.lean`](Papers/arxiv_2411_05716/ClassificationTableOne.lean)** (Section 4, Table 1):
   - Matrix characterizations and `Module.finrank K` theorems over any field `K` for $L^1_2(a, b)$, $L^2_2(b, c)$, and $L^3_2(b)$ across all eight normalized parameter families $(1,1,1)$, $(1,1,0)$, $(1,0,1)$, $(1,0,0)$, $(0,1,1)$, $(0,0,1)$, $(0,1,0)$, and $(0,1,\delta)$ (with explicit genericity hypotheses and exact behavior at $\delta = -1$).
5. **[`ClassificationTableTwo.lean`](Papers/arxiv_2411_05716/ClassificationTableTwo.lean)** (Section 4, Table 2):
   - Matrix characterizations and `Module.finrank K` theorems over any field `K` for $L^4_2(c)$, $L^5_2(a, c)$, and $L^6_2(a)$ across all eight normalized parameter families, including the corrected $(1,1,0)$ space for $L^4_2(c)$ and exact $(0,1,\delta)$ results.
6. **[`ErrataCounterexamples.lean`](Papers/arxiv_2411_05716/ErrataCounterexamples.lean)**:
   - Formal counterexamples on genuine carriers for each discrepancy and boundary condition recorded in `## Formalization Notes`.
