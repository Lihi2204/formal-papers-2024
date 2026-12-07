# Behaviour Preserving Extensions of Univariate and Bivariate Functions (`arXiv:2410.09423v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Levin, *"Behaviour Preserving Extensions of Univariate and Bivariate
Functions"* (`extension8.tex`, `arXiv:2410.09423v1`; published in
*Advances in Quantum Chemistry*, Vol. 68, Academic Press, 2014, pp. 19–42).

## Formalization Notes

Formalization notes and statement discrepancies identified in David Levin, *"Behaviour Preserving
Extensions of Univariate and Bivariate Functions"* (`extension8.tex`,
`arXiv:2410.09423v1`). Lean witnesses live in `namespace Papers.arxiv_2410_09423` inside
[`Papers/arxiv_2410_09423/AsymptoticModels.lean`](Papers/arxiv_2410_09423/AsymptoticModels.lean) and
[`Papers/arxiv_2410_09423/SplineModels2D.lean`](Papers/arxiv_2410_09423/SplineModels2D.lean).

---

### 1. Power-Exponential Recurrence Exponent Sign (`Section 3.3`, Eq. (15), line 436)

- **Source location**: `extension8.tex`, Section 3.3, Eq. (15), lines 433–437.
- **Note**:
  For the sequence $a_k = k^\alpha e^{c k}$ (line 433), Eq. (15) (line 436) writes
  $$a_{k+1} = e^c \left(1 - \frac{1}{k+1}\right)^\alpha a_k.$$
  Since $\frac{(k+1)^\alpha}{k^\alpha} = \left(\frac{k}{k+1}\right)^{-\alpha} = \left(1 - \frac{1}{k+1}\right)^{-\alpha}$
  for $k \ge 1$, the exponent on $(1 - \frac{1}{k+1})$ is $-\alpha$ rather than $+\alpha$
  (the printed exponent $+\alpha$ holds instead for $k^{-\alpha} e^{c k}$). Membership in
  $B^{(1)}$ is unaffected because $(1 - \frac{1}{k+1})^{-\alpha} e^c$ still admits a Poincaré
  inverse-power expansion as $k \to \infty$ for every $\alpha, c \in \mathbb{R}$.
- **Lean counterexample & amended statement** (`Papers/arxiv_2410_09423/AsymptoticModels.lean`):
  - `powerExpSeq_literal_b1_discrepancy`: proves for $\alpha = 1, c = 0, k = 1$ that
    `powerExpSeq 1 0 2 ≠ Real.exp 0 * (1 - 1 / (1 + 1)) ^ (1 : ℝ) * powerExpSeq 1 0 1`
    ($2 \ne 1/2$).
  - Repaired recurrence & membership theorems: `powerExpSeq_ratio_recurrence` (with exponent `-α`),
    `powerExpSeq_mem_convergentB1`, and `powerExpSeq_mem_B1`.

---

### 2. Convergent Subclass Restriction for Levin–Sidi Algebraic Closure (`Section 3.3`, Eq. (16), lines 444–451)

- **Source location**: `extension8.tex`, Section 3.3, Eq. (16), lines 444–451.
- **Note**:
  Eq. (16) states that if $\{a_k\} \in B^{(m_1)}$ and $\{b_k\} \in B^{(m_2)}$, then
  $$\{a_k + b_k\} \in B^{(m_1 + m_2)}, \qquad \{a_k b_k\} \in B^{(m_1 m_2)},$$
  where $B^{(m)}$ is defined via the order-$m$ linear recurrence of Eq. (13) with coefficients
  $p_i(k)$ admitting Poincaré inverse-power asymptotic expansions of the form in Eq. (14). When
  $B^{(m)}$ (`IsLevinSidiSeq m`) is interpreted unrestrictedly over arbitrary formal Poincaré
  expansions without requiring the recurrence coefficients to lie in a shift-invariant
  analytic/convergent germ subfield at $\infty$, additive closure fails: for every order $m$,
  there exist strictly positive/nonzero sequences $a, b \in B^{(1)}$ whose sum $a + b$ does not
  belong to $B^{(m)}$. Accordingly, the formalization establishes the algebraic closure rules of
  Eq. (16) on the convergent subclass `IsConvergentLevinSidiSeq` ($B^{(m)}_{\mathrm{conv}}$,
  whose recurrence coefficients admit convergent inverse-power expansions as $k \to \infty$), while
  recording the sharpness of that restriction for unrestricted `IsLevinSidiSeq`.
- **Lean theorems & sharpness witness** (`Papers/arxiv_2410_09423/AsymptoticModels.lean`):
  - `levinSidi_add_closure`: proves `IsConvergentLevinSidiSeq (m₁ + m₂) (a + b)` from
    `IsConvergentLevinSidiSeq m₁ a` and `IsConvergentLevinSidiSeq m₂ b`.
  - `levinSidi_mul_closure`: proves `IsConvergentLevinSidiSeq (m₁ * m₂) (a * b)` from
    `IsConvergentLevinSidiSeq m₁ a` and `IsConvergentLevinSidiSeq m₂ b`.
  - `levinSidi_not_add_closed_unrestricted`: proves that for every $m \in \mathbb{N}$ there exist
    $a, b : \mathbb{N} \to \mathbb{R}$ with `∀ k, 0 < a k`, `∀ k, b k ≠ 0`, `∀ k, 0 < (a + b) k`,
    `IsLevinSidiSeq 1 a`, `IsLevinSidiSeq 1 b`, and `¬ IsLevinSidiSeq m (a + b)`.

---

### 3. Bivariate Model-Spline Boundary Layer Index Range (`Section 5.1`, line 833)

- **Source location**: `extension8.tex`, Section 5.1 (*Model-basis
  functions for the bivariate case*), line 833 (compared with line 851).
- **Note**:
  For tensor-product bi-cubic splines on $[0, N]^2$ with active coefficients
  $\{c_{i,j}\}_{i,j=-1}^{N+1}$ (Eq. (33), line 826) and an $m \times m$ model
  $\sum_{1 \le k, \ell \le m} p_{k,\ell} c_{i+k, j+\ell} = 0$ (Eq. (34), line 831),
  line 833 writes:
  $$L = \{(i, j) \mid -1 \le i \vee j \le m - 1\}$$
  and describes $L$ as *"the $m - 1$ layers of indices along the bottom and the left boundary of
  the set of indices $\{(i, j)\}_{i,j=-1}^{N+1}$."*
  Because the index set starts at $-1$, the first $m - 1$ layers along the bottom and left edges
  are $\{-1, 0, \dots, m - 3\}$, i.e., $i \le m - 3 \vee j \le m - 3$ within $[-1, N + 1]^2$, which
  has cardinality $(N + 3)^2 - (N + 4 - m)^2 = (m - 1)(2N + 7 - m)$ (evaluating to $5 \times 17 = 85$
  when $m = 6$ and $N = 8$, as stated on line 851). By contrast, $i \le m - 1 \vee j \le m - 1$
  inside $[-1, N + 1]^2$ spans $m + 1$ layers $\{-1, \dots, m - 1\}$ (cardinality $105 \ne 85$ at
  $m = 6, N = 8$), while the unparenthesized disjunction $-1 \le i \vee j \le m - 1$ holds for all
  indices in $[-1, N + 1]^2$ (cardinality $121 \ne 85$ at $m = 6, N = 8$).
- **Lean counterexamples & amended statement** (`Papers/arxiv_2410_09423/SplineModels2D.lean`):
  - `literalBoundaryLayer2D` / `card_literalBoundaryLayer2D_six_eight`: proves
    `(literalBoundaryLayer2D 6 8).card = 105 ∧ (literalBoundaryLayer2D 6 8).card ≠ 85`.
  - `unboundedLiteralBoundaryLayer2D` / `card_unboundedLiteralBoundaryLayer2D_six_eight`: proves
    `unboundedLiteralBoundaryLayer2D 6 8 = gridBox2D 8` and
    `(unboundedLiteralBoundaryLayer2D 6 8).card = 121 ∧ (unboundedLiteralBoundaryLayer2D 6 8).card ≠ 85`.
  - Amended definition & dimension theorems: `boundaryLayer2D m N` (`i ≤ m - 3 ∨ j ≤ m - 3` in
    `gridBox2D N`), `card_boundaryLayer2D_factored`, `card_boundaryLayer2D_six_eight`
    (`(boundaryLayer2D 6 8).card = 85`), and `finrank_modelSplineSpace2D_six_eight`.

---

### 4. Bivariate Coefficient Prediction Recurrence Starting Index (`Section 5.1`, Eq. (35), line 840)

- **Source location**: `extension8.tex`, Section 5.1, Eq. (35), lines 838–840.
- **Note**:
  Eq. (35) defines the interior B-spline coefficients from the $m - 1$
  boundary layers via
  $$c_{i+m, j+m} = -\sum_{1 \le k, \ell \le m;\ (k,\ell) \ne (m,m)} p_{k,\ell} c_{i+k, j+\ell},
    \qquad i, j = 0, \dots, N - m + 1.$$
  Since the active coefficient grid starts at $-1$ (`[-1, N + 1]^2`) and the $m - 1$ boundary
  layers occupy $\{-1, \dots, m - 3\}$, the first interior indices $(i + m, j + m)$ to be filled
  are $(m - 2, m - 2)$, which correspond to $i, j = -2, \dots, N - m + 1$. Starting the recurrence
  at $i, j = 0$ leaves the two strips $i \in \{m - 2, m - 1\}$ and $j \in \{m - 2, m - 1\}$
  unconstrained by Eq. (35), so the resulting bi-cubic spline $S(x, y)$ need not
  satisfy the continuous model (Eq. (28)) on $[0, N + 1 - m]^2$.
- **Lean counterexample & amended statement** (`Papers/arxiv_2410_09423/SplineModels2D.lean`):
  - `exists_literal_range_violates_model`: constructs a normalized $2 \times 2$ model ($m = 2$,
    $N = 2$, $p_{1,1} = -1$, $p_{2,2} = 1$) and an array $c = \delta_{(-1,-1)}$ supported in
    $[-1, 3]^2$ that satisfies Eq. (35) for all $0 \le i, j \le N - m + 1 = 1$,
    violates the discrete model equation at $(i, j) = (-2, -2)$, and produces a bi-cubic spline
    $S(x, y) = B(x + 1) B(y + 1)$ that violates the continuous model at $(0, 0) \in [0, 1]^2$.
  - Repaired recurrence & model-satisfaction theorems: `fillModelCoeff2D`,
    `fillModelCoeff2D_model_Icc` (covering $-2 \le i, j \le N - m + 1$), and
    `modelSplineBasis2D_satisfies_on_square`.

## Source & Attribution

- **Title**: *Behaviour Preserving Extensions of Univariate and Bivariate Functions*
- **Author(s)**: David Levin
- **Copyright**: Copyright © 2024 David Levin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.09423 (`arXiv:2410.09423v1`); *Advances in Quantum
  Chemistry*, Vol. 68, Academic Press, 2014, pp. 19–42
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers all mathematical definitions, objective functionals,
  existence and uniqueness theorems, algebraic closure and sharpness counterexamples, spline
  model-reflection equivalences, finite-dimensional basis and dimension theorems, and analytic
  test-function properties across Sections 1–5 of `extension8.tex`. Empirical floating-point
  MINRES/least-squares numerical runs for $f_1, f_2, f_3, f_4, \cos(2x), e^{-2x}$ and plots
  (Figures 1–13) are outside the formal scope. The benchmark function $f_2$ (`levinTestFun2`,
  Eq. (17)) is explicitly defined in Lean and proved to belong to $B^{(4)}$ for every basepoint
  and positive step $d > 0$ (`levinTestFun2_sample_mem_B4_of_pos`, `levinTestFun2_sample_mem_B4`)
  and to satisfy no constant-coefficient linear model
  (`levinTestFun2_sample_not_eventually_const_recurrence`, `levinTestFun2_not_satisfiesConstStrideModel`,
  `levinTestFun2_not_continuous_const_model`; Section 3.3, Remark 1), while the structural
  properties invoked in the $f_3$ ($m = 6, N = 8$, dimension $85$) and $\cos(2x) \to e^{-2x}$
  ($[0, 8]$ linear model blending) examples are proved for arbitrary models using standard Lean
  axioms.

## Module Overview (`namespace Papers.arxiv_2410_09423`)

| Source Section (`extension8.tex`) | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Sections 2.1, 3.1, 3.2, 5.2 | [`UnivariateModels.lean`](Papers/arxiv_2410_09423/UnivariateModels.lean) | Uniform grids; varying-coefficient prediction (Eq. (1)); least-squares (Eq. (2)) & Tikhonov (Eq. (3)) minimizers; Prony characteristic polynomial (Eq. (5)) & exponential-sum characterization/extension (Eqs. (4), (6)–(8)); discrete smoothing functional (Eqs. (10)–(12)) & minimizer uniqueness; linear blending between models $M_1$ and $M_2$ |
| Section 3.3 | [`AsymptoticModels.lean`](Papers/arxiv_2410_09423/AsymptoticModels.lean) | Poincaré inverse-power asymptotic expansions (Eq. (14)); Levin–Sidi classes $B^{(m)}$ (Eq. (13)); power-exponential recurrence $k^\alpha e^{ck} \in B^{(1)}$ (Eq. (15)); convergent algebraic closure (Eq. (16)) & unrestricted sharpness; Bessel sequences $J_\nu(kd) \in B^{(2)}$; benchmark $f_2 \in B^{(4)}$ and non-existence of constant-coefficient models (Eq. (17), Remark 1) |
| Sections 1, 2, 4 | [`BivariateModels.lean`](Papers/arxiv_2410_09423/BivariateModels.lean) | 2-D constant-coefficient models (Eq. (18)) & least-squares extraction (Eq. (19)); infinite-dimensionality & non-exponential richness via $\exp(-(x-y)^2)$; direct-extension non-uniqueness; discrete biharmonic functional (Eqs. (20)–(23)) & minimizer existence/uniqueness |
| Sections 5 (Propositions 5.1, 5.2) & 5.1 (1-D) | [`SplineModels1D.lean`](Papers/arxiv_2410_09423/SplineModels1D.lean) | Cardinal shift-series forward & converse model reflection in 1-D, 2-D, and arbitrary finite dimension; $m$-dimensional univariate cubic model-spline basis (Eqs. (31)–(32)), shift invariance, linear independence, and least-squares spline fit |
| Section 5.1 (2-D) | [`SplineModels2D.lean`](Papers/arxiv_2410_09423/SplineModels2D.lean) | Tensor-product bi-cubic model-spline basis (Eqs. (33)–(35)), boundary layer cardinality $(m - 1)(2N + 7 - m)$ (`85` at $m = 6, N = 8$), and Lean witnesses for Section 5.1 index-range adjustments |
