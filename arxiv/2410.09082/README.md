# Hyperstability of Some Functional Equations in Modular Spaces (`arXiv:2410.09082v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Abderrahman Baza, Mohamed Rossafi, and Mohammed Mouniane,
*"Hyperstability of some functional equations in modular spaces"* (`arXiv:2410.09082v1`).

Every definition, proposition, remark, theorem, and corollary in the compiled LaTeX source
(`Paper_HyperStability_of_some_Eq_Mod_Spa.tex`) is formalized with
zero `sorry`s and verified **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) on canonical `Mathlib` and `PaperLib.Analysis.NormedSpace.ModularSpace` carriers.

## Summary of Formalized Results

| Source item (`arXiv:2410.09082v1`) | Lean declaration (`Papers.arxiv_2410_09082.*`) | Module |
|:--- |:--- |:--- |
| Definition 1, Definition 2 | `NormedSpace.IsModular`, `NormedSpace.IsConvexModular`, `NormedSpace.HasDeltaCondition`, `NormedSpace.ModularTendsto`, `NormedSpace.IsModularComplete` | `PaperLib/Analysis/NormedSpace/ModularSpace.lean` |
| Section 1, Proposition 1 | `proposition_one_add_const`, `proposition_one_convex_comb` | `Papers/arxiv_2410_09082/Preliminaries.lean` |
| Section 1, Remark 1 | `remark_one_monotone_smul`, `remark_one_convex_smul_le`, `remark_one_convex_sum_le`, `remark_one_tendsto_smul`, `remark_one_delta_lower_bound` | `Papers/arxiv_2410_09082/Preliminaries.lean` |
| Symmetric linearly closed domain `E ⊆ X` | `IsSymmetricLinearClosed`, `isSymmetricLinearClosed_univ` | `Papers/arxiv_2410_09082/Preliminaries.lean` |
| Section 2, Theorem 1 | `hyperstability_quadratic` | `Papers/arxiv_2410_09082/Quadratic.lean` |
| Section 2, Corollary 1 | `hyperstability_quadratic_rpow` | `Papers/arxiv_2410_09082/Quadratic.lean` |
| Section 3, Theorem 2 | `hyperstability_general_linear`, `hyperstability_general_linear_global` | `Papers/arxiv_2410_09082/GeneralLinear.lean` |
| Section 3, Corollary 2 | `hyperstability_general_linear_rpow` | `Papers/arxiv_2410_09082/GeneralLinear.lean` |
| Section 3, Remark 2(i)–(ii) | `hyperstability_additive`, `hyperstability_jensen` | `Papers/arxiv_2410_09082/GeneralLinear.lean` |
| Section 4, Theorem 3 | `hyperstability_multi_quadratic`, `hyperstability_multi_quadratic_one` | `Papers/arxiv_2410_09082/MultiQuadratic.lean` |
| Section 4, Corollary 3 | `hyperstability_multi_quadratic_rpow`, `hyperstability_multi_quadratic_rpow_ne_zero` | `Papers/arxiv_2410_09082/MultiQuadratic.lean`, `Papers/arxiv_2410_09082/MultiQuadraticRestricted.lean` |
| Section 5, Theorem 4 | `hyperstability_multi_quadratic_banach` | `Papers/arxiv_2410_09082/MultiQuadratic.lean` |
| Section 5, Corollary 4 | `hyperstability_multi_quadratic_banach_rpow`, `hyperstability_multi_quadratic_banach_rpow_ne_zero` | `Papers/arxiv_2410_09082/MultiQuadratic.lean`, `Papers/arxiv_2410_09082/MultiQuadraticRestricted.lean` |
| Joint non-vacuity witnesses | `witness_prodPowerModular_quadratic`, `witness_prodPowerModular_generalLinear`, `witness_banach_multiQuadratic` | `Papers/arxiv_2410_09082/Witness.lean` |
| Formalization notes counterexamples | `counterexample_def_one_iff`, `counterexample_remark_one_neg_scalar`, `counterexample_zero_set_restricted_rpow`, `counterexample_generalLinear_exterior_ball`, `counterexample_generalLinear_rpow_non_strict`, `counterexample_generalLinear_rpow_collinear_nonneg`, `counterexample_generalLinear_rpow_diag_needed`, `counterexample_generalLinear_rpow_neg_diag_needed` | `Papers/arxiv_2410_09082/Counterexamples.lean` |

## Notes on Formalization

* **Shared modular-space library (`PaperLib/Analysis/NormedSpace/ModularSpace.lean`)**: Modulars,
  convex modulars, modular submodules, the $\Delta_s$-condition, modular convergence/completeness,
  normed-space modular bridges, and the non-homogeneous mixed-power modular witness
  `NormedSpace.prodPowerModular` (`|x| + |y|²`, `τ = 4`) are formalized in `NormedSpace`.
* **Source refinements (`## Formalization Notes`)**: Four minor hypothesis omissions in
  `arXiv:2410.09082v1` (non-degeneracy `∃ w ∈ E, w ≠ 0` when excluding `0`, strict `< 0` exponent
  conditions and singular-power guards in Corollary 2, the forward implication in Definition 1, and
  $|\alpha|\rho(u)$ vs $\alpha\rho(u)$ in Remark 1) are documented in `## Formalization Notes` with
  formal counterexamples in `Papers/arxiv_2410_09082/Counterexamples.lean`.

## Formalization Notes

The notes below record four minor hypothesis omissions in the compiled LaTeX source of Abderrahman Baza,
Mohamed Rossafi, and Mohammed Mouniane, *"Hyperstability of some functional equations in modular
spaces"* (`arXiv:2410.09082v1`,
`Paper_HyperStability_of_some_Eq_Mod_Spa.tex`), together with the
amended theorem hypotheses and machine-checked counterexamples in
`Papers/arxiv_2410_09082/Counterexamples.lean`.

### 1. Definition 1 (lines 132 & 134): Implication Direction

* **Source statement (`arXiv:2410.09082v1`, lines 131–135)**: Defines a convex modular by requiring
  $\rho(\alpha u + \beta v) \le \alpha \rho(u) + \beta \rho(v)$ *"if and only if $\alpha + \beta = 1$
  and $\alpha, \beta \ge 0$"* (and similarly for $\rho(\alpha u + \beta v) \le \rho(u) + \rho(v)$).
* **Clarification**: Only the forward implication ($\alpha \ge 0, \beta \ge 0, \alpha + \beta = 1
  \implies \rho(\alpha u + \beta v) \le \alpha \rho(u) + \beta \rho(v)$) holds in Nakano modular
  spaces (as used by the authors in Remark 1, line 163).
* **Counterexample (`counterexample_def_one_iff`)**: On $Y = \mathbb{R}$ with $\rho(x) = |x|$,
  $\alpha = \beta = 1/4$ and $u = v = 1$ satisfy $|\alpha u + \beta v| = 1/2 \le 1/2 =
  \alpha |u| + \beta |v|$ even though $\alpha + \beta = 1/2 \ne 1$.

### 2. Remark 1 (line 164): Missing Absolute Value on Right-Hand Side $\alpha \rho(u)$

* **Source statement (`arXiv:2410.09082v1`, line 164)**: States that *"if $\rho$ is a convex modular on
  $Y$ and $|\alpha| \le 1$, then $\rho(\alpha u) \le \alpha \rho(u)$."*
* **Clarification**: The right-hand side requires $|\alpha|$ rather than $\alpha$, i.e.,
  $\rho(\alpha u) \le |\alpha| \rho(u)$ for $|\alpha| \le 1$ (formalized in
  `remark_one_convex_smul_le`). For $-1 \le \alpha < 0$ and $\rho(u) > 0$, $\alpha \rho(u) < 0 \le
  \rho(\alpha u)$.
* **Counterexample (`counterexample_remark_one_neg_scalar`)**: On $Y = \mathbb{R}$ with
  $\rho(x) = |x|$, $\alpha = -1/2$ ($|\alpha| = 1/2 \le 1$) and $u = 1$ give
  $\rho(\alpha u) = 1/2 > -1/2 = \alpha \rho(u)$.

### 3. Corollaries 1, 3, and 4 (lines 266, 521, 610): Origin Exclusion and Non-Degeneracy $E \ne \{0\}$

* **Source statement (`arXiv:2410.09082v1`)**:
  - Corollary 1 (lines 268–272) states $\rho(\varphi(x+y)+\varphi(x-y)-2\varphi(x)-2\varphi(y))
    \le \theta \|x\|^p \|y\|^q$ ($p + q < 0$) *"for all $x, y \in E$"* without excluding $0$ (where
    negative powers $\|0\|^p$ or $\|0\|^q$ are singular) and without assuming $E \ne \{0\}$.
  - Corollary 3 (line 521) and Corollary 4 (line 610) state the power-product bound for
    $x_1, \dots, x_m \in E \setminus \{0\}$ (written $X \setminus \{0\}$ in line 610) while
    concluding that the functional equation holds on all of $E$.
* **Clarification**: When $E = \{0\}$ (which is symmetric and linearly closed), $E \setminus \{0\}
  = \emptyset$, so any hypothesis restricted to $E \setminus \{0\}$ holds vacuously while
  $f(0) \ne 0$ violates the functional equation at $0$. Adding `∃ w ∈ E, w ≠ 0` excludes $E = \{0\}$
  and forces $f(0) = 0$ and the functional equation across all of $E$
  (`hyperstability_quadratic_rpow`, `hyperstability_multi_quadratic_rpow_ne_zero`,
  `hyperstability_multi_quadratic_banach_rpow_ne_zero`).
* **Counterexample (`counterexample_zero_set_restricted_rpow`)**: On $X = Y = \mathbb{R}$,
  $\rho(x) = |x|$, and $E = \{0\}$, the constant map $f(x) = 1$ vacuously satisfies the restricted
  power-product bound on $E \setminus \{0\} = \emptyset$ yet fails both `IsQuadraticOn {0} f` and
  `IsMultiQuadraticOn 2 {0} f`.

### 4. Theorem 2 (lines 294–309) and Corollary 2(i)–(iii) (lines 379–390): Non-Degeneracy on $M_\alpha$, Exponent Conditions, and Singular-Power Guards

* **Source statement (`arXiv:2410.09082v1`)**:
  - Theorem 2 (lines 294–309) assumes the control inequality on $M_\alpha = \{z \in E: \|z\| \ge
    \alpha\}$ ($\alpha > 0$) without assuming $E \ne \{0\}$, concluding all three identities across
    all $x, y \in E$ (including at $0 \in E$).
  - Corollary 2(i)–(ii) (lines 379 & 383) writes $p + q + r \le 0$ and $p + q \le 0$ (non-strict),
    without guarding negative-exponent singularities at $0$ (if $\alpha_0 \le 0$) or along the
    diagonals $x \pm y = 0$ when $r < 0$.
* **Clarification**:
  - When $E = \{0\}$ and $\alpha_0 > 0$, the exterior ball $M_{\alpha_0} = \{z \in E : \|z\| \ge
    \alpha_0\}$ is empty, so any control inequality on $M_{\alpha_0} \times M_{\alpha_0}$ holds
    vacuously while $\varphi(0) = 1$ violates the general linear equation at $(0, 0)$ (for
    $a = b = A = B = 1, C = 0$). Assuming `∃ w ∈ E, w ≠ 0` ensures that high multiples of $w$
    enter $M_{\alpha_0}$, determining $\varphi(0)$ and yielding all three identities across all
    $x, y \in E$ (`hyperstability_general_linear`).
  - When $p + q + r = 0$ or $p + q = 0$, the control function does not decay along dilations, so
    strict inequalities $p + q + r < 0$ (branch (i)) and $p + q < 0$ (branch (ii)) are required.
  - To avoid evaluating negative powers of $0$ (`(0 : ℝ) ^ e = 0`),
    `hyperstability_general_linear_rpow` guards `x ≠ 0` when `p < 0` and `y ≠ 0` when `q < 0`
    (already implied when $\alpha_0 > 0$), and in branch (i) guards `x + y ≠ 0 ∧ x - y ≠ 0`
    whenever $r < 0$. Once the singular diagonals $x \pm y = 0$ are excluded for $r < 0$, the
    case $r < 0$ with $a = \pm b$ fails on $M_1$ even when $p + q < 0$ because the off-diagonal
    inequality leaves $\varphi(0)$ unconstrained; accordingly, branch (i) includes `r < 0 → a ≠ b
    ∧ a ≠ -b` (for $r \ge 0$ or $a \ne \pm b$, $p + q + r < 0$ suffices without requiring
    $p + q < 0$). Even without excluding $x \pm y = 0$, $p + q = 0$ fails for $r < 0, a = b$ on
    $M_2$.
* **Counterexamples (`counterexample_generalLinear_exterior_ball`,
  `counterexample_generalLinear_rpow_non_strict`,
  `counterexample_generalLinear_rpow_collinear_nonneg`,
  `counterexample_generalLinear_rpow_diag_needed`,
  `counterexample_generalLinear_rpow_neg_diag_needed`)**:
  - On $X = Y = \mathbb{R}$, $\rho(x) = |x|$, $a = b = A = B = 1$, $C = 0$, $\alpha_0 = 1 > 0$,
    $\varphi(x) = \mathbf{1}_{\{0\}}(x)$ satisfies the general linear equation for all
    $x, y \in M_1$ with $x + y \ne 0$ (failing when $x + y = 0$, e.g., $x = 1, y = -1$) yet fails
    $\varphi(0 + 0) = \varphi(0) + \varphi(0)$; on the degenerate domain $E = \{0\}$, $M_1 =
    \emptyset$ so the hypothesis on $M_1 \times M_1$ holds vacuously without any $x + y \ne 0$
    restriction.
  - With $p = q = 0$ ($p + q = 0 \le 0$), $\varphi(x) = 1 - \mathbf{1}_{\{0\}}(x)$ satisfies
    $|\varphi(x + y) - \varphi(x) - \varphi(y)| \le 2 |x|^0 |y|^0$ everywhere on $\mathbb{R}$ yet is
    not additive.
  - With $a = b = A = B = 1$, $C = 0$, $\alpha_0 = 2$, $p = q = 0$, and $r = -1$ ($p + q + r = -1 <
    0$ while $p + q = 0$), $\varphi(x) = \mathbf{1}_{\{1\}}(x)$ satisfies the bound of Corollary
    2(i) on $M_2 \times M_2$ off $x \pm y = 0$ yet fails $\varphi(1 + 1) = \varphi(1) + \varphi(1)$.
  - With $p = q = r = -1$ ($p + q = -2 < 0$ and $p + q + r = -3 < 0$), $A = B = 1$, $C = 0$,
    $\alpha_0 = 1$, and either $a = b = 1$ or $(a, b) = (1, -1)$, $\varphi(x) =
    \mathbf{1}_{\{0\}}(x)$ satisfies the bound of Corollary 2(i) on $M_1 \times M_1$ off the
    diagonals $x \pm y = 0$, yet fails $\varphi(a \cdot 0 + b \cdot 0) = \varphi(0) + \varphi(0)$.

## Source & Attribution

* **Title**: Hyperstability of some functional equations in modular spaces
* **Authors**: Abderrahman Baza, Mohamed Rossafi, Mohammed Mouniane
* **arXiv**: `arXiv:2410.09082v1` (<https://arxiv.org/abs/2410.09082>)
* **Original Copyright**: Copyright (c) 2024 the author(s).
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Warranty Disclaimer**: Provided without warranties of any kind, as set forth in Section 5 of
  the CC BY 4.0 legal code.
* **Modifications**: Mathematical statements and proofs from `arXiv:2410.09082v1` were translated
  and formalized in Lean 4, with minor hypothesis refinements recorded in
  `## Formalization Notes`. No endorsement by the original authors is implied.
