# Coderivatives of the Metric Projection onto the Positive Cone in Hilbert Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Le Van Hien and Nguyen Viet Quan, *"On the Coderivative of the Projection Operator onto the Positive Cone in Hilbert spaces"* (`arXiv:2407.08007`, submitted 2024-07-10), anchored to `main.tex`.

## Formalization Notes

All items below concern compiled LaTeX source in `main.tex` (`arXiv:2407.08007`, submitted 2024-07-10). All formal counterexamples compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Unconditional equality $D^\ast P_K(\bar{x})(y) = \widehat{D}^\ast P_K(\bar{x})(y)$ on the boundary (Theorems 3.4 & 4.3, Examples 3.5 & 3.6)

- **Source location**: `main.tex`, Theorem 3.4 (lines 434–438), Example 3.5 boundary cases (lines 471–476), Example 3.6 boundary cases (lines 484, 487–491), and Theorem 4.3 (lines 661–665).
- **Note**: The source states unconditionally that for all $\bar{x}$ and all $y$,
  $$D^\ast P_K(\bar{x})(y) = \widehat{D}^\ast P_K(\bar{x})(y) = \{z : z_i = y_i \ (i \in \bar{x}^+),\ z_i = 0 \ (i \in \bar{x}^-),\ 0 \le z_i \le y_i \ (i \in \bar{x}^\bullet)\},$$
  and similarly in $\ell^2(\mathbb{N})$. On the boundary, however, if there exists a coordinate $i \in \bar{x}^\bullet \cap y^-$ (i.e., $\bar{x}_i = 0$ and $y_i < 0$), then $[0, y_i] = \emptyset$, so $\widehat{D}^\ast P_K(\bar{x})(y) = \emptyset$. By contrast, perturbing $x^k_i \downarrow 0$ and $x^k_i \uparrow 0$ yields elements of the limiting/Mordukhovich coderivative with $z_i = y_i$ or $z_i = 0$.
  In the proof of Theorem 3.4 (lines 452–458), Cases 1 and 2 yield $z_i = y_i$ and $z_i = 0$ along subsequences $x^k_i > 0$ and $x^k_i < 0$, which do not satisfy $0 \le z_i \le y_i$ when $y_i < 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2407_08007.limitingCoderivative_ne_regularCoderivative_fin1_witness` (`Papers/arxiv_2407_08007/Euclidean.lean`): in $\mathbb{R}^1$ with $\bar{x} = (0)$ and $y = (-1)$, both $0$ and $y$ lie in `VariationalAnalysis.innerLimitingCoderivative`, whereas `VariationalAnalysis.innerRegularCoderivative` is $\emptyset$.
  - `Papers.arxiv_2407_08007.eucl2D_boundary_neg_counterexample` (`Papers/arxiv_2407_08007/Euclidean.lean`): in $\mathbb{R}^2$ with $\bar{x} = (1, 0)$ and $y = (2, -1)$, $(2, 0)$ and $(2, -1)$ belong to the limiting coderivative while the regular coderivative is empty (affecting the boundary equality claims in Example 3.5, lines 471–476, and analogously in Example 3.6, lines 484, 487–491, where the formalized 3D boundary theorems include $y_i \ge 0$ on zero coordinates).
  - `Papers.arxiv_2407_08007.erratum_l2_mordukhovich_ne_regular_counterexample` (`Papers/arxiv_2407_08007/HilbertL2.lean`): in $\ell^2(\mathbb{N})$ with $\bar{x} = 0$ and $y = -e_0$, $0$ belongs to both the norm-limiting and weak-* Mordukhovich coderivatives while the regular coderivative is $\emptyset$.
- **Amended statements**:
  - Unconditional limiting/Mordukhovich coderivative condition on $i \in \bar{x}^\bullet$ is $(0 \le z_i \le y_i) \lor z_i = 0 \lor z_i = y_i$ (`mem_innerLimitingCoderivative_proj_nonnegOrthant_iff`, `innerLimitingCoderivative_proj_nonnegOrthant`, `innerLimitingCoderivative_proj_nonnegL2Cone`, `innerMordukhovichCoderivative_proj_nonnegL2Cone`).
  - Exact coincidence $D^\ast P_K(\bar{x})(y) = \widehat{D}^\ast P_K(\bar{x})(y)$ holds if and only if $\bar{x}^\bullet \cap y^- = \emptyset$ (`innerLimitingCoderivative_proj_nonnegOrthant_eq_innerRegularCoderivative_iff`, `innerLimitingCoderivative_eq_innerRegularCoderivative_iff`, `innerMordukhovichCoderivative_eq_innerRegularCoderivative_iff`), i.e. $y_i \ge 0$ for all $i \in \bar{x}^\bullet$.

### 2. Typographical sign condition in the definition of $x^\bullet$ in Section 4

- **Source location**: `main.tex`, line 517.
- **Note**: For $x \in \ell^2$, the zero-index set $x^\bullet$ is printed as $x^\bullet := \{i \in \mathbb{N} : x_i < 0\}$ (repeating $x^-$ on line 516) instead of $\{i \in \mathbb{N} : x_i = 0\}$. Under the literal `< 0` definition, $0 \le z_i \le y_i$ is imposed on negative coordinates, which fails whenever $y_i < 0$ on $x^-$.
- **Lean counterexample**: `Papers.arxiv_2407_08007.erratum_l2ZeroIdxTypo_counterexample` (`Papers/arxiv_2407_08007/HilbertL2.lean`) exhibits $\bar{x} = y = -e_0$ and $z = 0 \in \widehat{D}^\ast P_{\mathbb{K}}(\bar{x})(y)$ violating the condition on `l2ZeroIdxTypo`.
- **Formalized statement**: Defining `l2ZeroIdx x := {i | x i = 0}`, all formulas in Section 4 hold (`innerRegularCoderivative_proj_nonnegL2Cone`, etc.).

### 3. Complement index in Corollary 4.2(iii)

- **Source location**: `main.tex`, Corollary 4.2(iii), line 628.
- **Note**: The theorem display writes $\widehat{D}^\ast P_{\mathbb{K}}(\bar{x})(y) = \{z \in \mathbb{K}_{\bar{M}} : z \preceq_M y\}$ (matching the subscript $M$ on $\preceq_M$), whereas the paper's own proof on lines 645–647 derives $\{z \in \mathbb{K}_{\bar{M}} : z \preceq_{\bar{M}} y\}$ (meaning $z_i \le y_i$ on $\bar{M} = M^c$ and $z_i = y_i$ on $M$). With $\preceq_M$, $z_i = y_i$ is forced on $M^c$ and $z_i \le y_i$ on $M$, which conflicts with the boundary inequality $0 \le z_i \le y_i$ on $M^c$.
- **Lean counterexample**: `Papers.arxiv_2407_08007.erratum_l2CoordOrder_compl_counterexample` (`Papers/arxiv_2407_08007/HilbertL2.lean`), taking $M = \{0\}$, $\bar{x} = e_0$, $y = e_1 \in \mathbb{K}_{M^c}$, and $z = 0 \in \widehat{D}^\ast P_{\mathbb{K}}(\bar{x})(y)$, shows $\neg \mathrm{l2CoordOrder}\, M\, z\, y$.
- **Formalized statement**: `innerRegularCoderivative_proj_nonnegL2Cone_of_mem_l2SupportPos` proves $\widehat{D}^\ast P_{\mathbb{K}}(\bar{x})(y) = \{z \in \mathrm{l2PartialCone}\, M^c \mid \mathrm{l2CoordOrder}\, M^c\, z\, y\}$ (for arbitrary $M \subseteq \mathbb{N}$ and $y \in \ell^2$).

### 4. Coordinate variables in Example 3.5, cases 3 and 4

- **Source location**: `main.tex`, Example 3.5, lines 469–470.
- **Note**: For $\bar{x} = (\bar{x}_1, \bar{x}_2) \in \mathbb{R}^2$ and $y = (y_1, y_2) \in \mathbb{R}^2$:
  - Case 3 ($\bar{x}_1 > 0, \bar{x}_2 < 0$) prints $\{(\bar{x}_1, 0)\}$ instead of $\{(y_1, 0)\}$.
  - Case 4 ($\bar{x}_1 < 0, \bar{x}_2 > 0$) prints $\{(0, \bar{x}_2)\}$ instead of $\{(0, y_2)\}$.
  (Note also Item 1 above for cases 5–9 when $y_i < 0$ on zero coordinates.)
- **Lean counterexamples**: `Papers.arxiv_2407_08007.eucl2D_case3_literal_counterexample` (with $\bar{x} = (1, -1)$ and $y = (2, 3)$) and `Papers.arxiv_2407_08007.eucl2D_case4_literal_counterexample` (with $\bar{x} = (-1, 1)$ and $y = (3, 2)$) in `Papers/arxiv_2407_08007/Euclidean.lean`.
- **Amended statements**: `eucl2D_reg_pos_neg`, `eucl2D_lim_pos_neg`, `eucl2D_reg_neg_pos`, and `eucl2D_lim_neg_pos` prove the formulas $\{(y_1, 0)\}$ and $\{(0, y_2)\}$, respectively.

### 5. Converse quotient inequality in the proof of Theorem 4.1

- **Source location**: `main.tex`, proof of Theorem 4.1, lines 593–595 (the same global inequality is also written in the proof of Theorem 3.1, line 334, where taking $u$ sufficiently close to $\bar{x}$ avoids the sign-flip issue in $\mathbb{R}^n$).
- **Note**: In the converse direction of Theorem 4.1, the proof asserts that for all $u \in \ell^2 \setminus \{\bar{x}\}$,
  $$\frac{\langle z, u - \bar{x}\rangle - \langle y, P_{\mathbb{K}}(u) - P_{\mathbb{K}}(\bar{x})\rangle}{\|u - \bar{x}\|} = \frac{\sum_{i \in \bar{x}^\bullet \cap u^+} (z_i - y_i)u_i + \sum_{i \in \bar{x}^\bullet \setminus u^+} z_i u_i}{\|u - \bar{x}\|} \le 0.$$
  In $\ell^2$, even in arbitrarily small neighborhoods of $\bar{x}$, coordinates $i$ where $\bar{x}_i > 0$ can satisfy $u_i < 0$ (and vice versa), contributing nonzero terms $y_i u_i$ or $-y_i u_i$ that make the quotient strictly positive.
- **Lean counterexample**: `Papers.arxiv_2407_08007.erratum_global_quotient_nonpos_counterexample` (`Papers/arxiv_2407_08007/HilbertL2.lean`), with $\bar{x}_i = \frac{1}{i+1}$, $y = z = -\bar{x}$, and $u = \bar{x} - 2 e_0$, shows $z \in \widehat{D}^\ast P_{\mathbb{K}}(\bar{x})(y)$ while the quotient equals $1/2 > 0$.
- **Formalization repair**: The statement of Theorem 4.1 remains true without modification (`innerRegularCoderivative_proj_nonnegL2Cone`). In the Lean proof, we truncate $y$ to a finite set $S$ with tail $\ell^2$-norm at most $\varepsilon$, keep the sign of every nonzero coordinate of $\bar{x}$ on $S$ constant in a small ball of radius $\delta = \min_{i \in S,\ \bar{x}_i \neq 0} |\bar{x}_i|$, and bound the remaining tail via Cauchy–Schwarz (`‖yTail‖ * ‖u - xBar‖ ≤ ε * ‖u - xBar‖`).

## Source & Attribution

- **Title**: *On the Coderivative of the Projection Operator onto the Positive Cone in Hilbert spaces*
- **Author(s)**: Le Van Hien, Nguyen Viet Quan
- **Copyright**: Copyright © 2024 Le Van Hien, Nguyen Viet Quan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.08007 (`arXiv:2407.08007v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formal definitions and theorems from Sections 2–4 of `main.tex` are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.
- Section 1 (introduction) and Section 5 (concluding remarks) contain expository commentary and bibliography only.
- Five discrepancies in the compiled source statements and proofs (detailed in `## Formalization Notes`) are accompanied by compiling Lean counterexamples and sharp repaired characterizations:
  1. The unconditional coincidence $D^\ast P_K(\bar{x})(y) = \widehat{D}^\ast P_K(\bar{x})(y)$ in Theorems 3.4 and 4.3 (and boundary cases of Examples 3.5 and 3.6) fails whenever $\bar{x}^\bullet \cap y^- \neq \emptyset$; both the exact unconditional formula for the limiting/Mordukhovich coderivative and the necessary and sufficient coincidence criterion $\bar{x}^\bullet \cap y^- = \emptyset$ are proved.
  2. In Section 4, the printed definition of $x^\bullet$ has a typo ($x_i < 0$ instead of $x_i = 0$).
  3. In Corollary 4.2(iii), the coordinatewise order is $\preceq_{M^c}$ rather than $\preceq_M$.
  4. In Example 3.5, cases 3 and 4 print $\bar{x}_1$ and $\bar{x}_2$ in place of $y_1$ and $y_2$.
  5. In the proof of Theorem 4.1, the pointwise global quotient inequality fails when $u_i$ reverses the sign of $\bar{x}_i$; the theorem itself holds unconditionally and is proved via a finite-tail Cauchy–Schwarz estimate.
- **Generalized hypotheses**:
  - Corollary 3.2(ii)(a)–(d) (`innerRegularCoderivative_proj_nonnegOrthant_zero`, `smul_notMem_innerRegularCoderivative_proj_nonnegOrthant`, `zero_notMem_innerRegularCoderivative_proj_nonnegOrthant`, `innerRegularCoderivative_proj_nonnegOrthant_eq_empty`, `innerRegularCoderivative_proj_nonnegOrthant_self`) hold for every $\bar{x} \in \mathbb{R}^n$ without restricting to $\bar{x} \in \Delta\mathbb{R}^n$.
  - Corollary 4.2(ii)–(iii) (`mem_l2PartialCone_compl_iff_mem_innerRegularCoderivative_self`, `innerRegularCoderivative_proj_nonnegL2Cone_of_mem_l2SupportPos`, `innerRegularCoderivative_proj_nonnegL2Cone_of_mem_l2PartialBoundary`) hold for an arbitrary subset $M \subseteq \mathbb{N}$ (dropping unused `M.Nonempty` and `M.Finite`) and for every $y \in \ell^2(\mathbb{N})$ in part (iii) (matching the source's own proof).
- Because the source paper uses weak-* limits in the infinite-dimensional Hilbert space $\ell^2$ while variational analysis also studies the norm-limiting coderivative, Section 4 proves all formulas for **both** the norm-limiting coderivative (`VariationalAnalysis.innerLimitingCoderivative`) and the Hilbert weak Mordukhovich coderivative (`innerMordukhovichCoderivative`), showing that they yield the same set for projection onto the positive cone.

## Section-to-Module Mapping

| Source section | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | Gâteaux directional differentiability, weak-* Mordukhovich coderivative, Lipschitz `limsup` characterization of regular coderivative (Lemma 2.3) | [`Preliminaries.lean`](Papers/arxiv_2407_08007/Preliminaries.lean) |
| Section 3 (Orthant in $\mathbb{R}^n$) | Index sets, cones $K^o, (-K)^o, \widehat{K}, \Delta\mathbb{R}^n$, projection properties (i)–(iii), Theorem 3.1, Corollary 3.2, Remark 3.3, Theorem 3.4, Examples 3.5 & 3.6 | [`Euclidean.lean`](Papers/arxiv_2407_08007/Euclidean.lean) |
| Section 4 (Positive cone in $\ell^2$) | Projection on $\mathbb{K} \subset \ell^2(\mathbb{N})$, Gâteaux differentiability & everywhere non-Fréchet-differentiability, Theorem 4.1, Corollary 4.2, Theorem 4.3, formalization notes counterexamples | [`HilbertL2.lean`](Papers/arxiv_2407_08007/HilbertL2.lean) |
| Top-level umbrella | Re-exports all modules inside `Papers.arxiv_2407_08007` | [`../arxiv_2407_08007.lean`](Papers/arxiv_2407_08007/) |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2407_08007
lake exe axioms --module Papers.arxiv_2407_08007
```
