# Formalization of `arXiv:2403.08329v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *Slow convergence of the moment-SOS hierarchy for an elementary polynomial optimization problem*
**Authors**: Didier Henrion, Adrien Le Franc, and Victor Magron
**Source**: `revision_slowuniv3.tex` (`arXiv:2403.08329v2`, DOI: `10.1137/24m1645942`)
**Umbrella module**: `Papers/arxiv_2403_08329.lean` (`Papers.arxiv_2403_08329`)

## Formalization Notes

*Slow convergence of the moment-SOS hierarchy for an elementary polynomial optimization problem*
Didier Henrion, Adrien Le Franc, and Victor Magron
Source: `arXiv:2403.08329v2` (`revision_slowuniv3.tex`)

---

### Note 1: Primal Moment Localizing Sign vs. Zero Duality Gap in Section 2.3 (Equation (4))

1. **Source location**: `revision_slowuniv3.tex`, Section 2.3, Equation (4) and the subsequent duality
   statement:
   > $\ell_y((x - (1 - \varepsilon)x^2)p(x)) \ge 0,\; \forall p \in \Sigma[x]_{2(d-1)}$
   > and $v_d(\varepsilon) := \mathrm{mom}_d(\varepsilon) = \mathrm{sos}_d(\varepsilon)$.
2. **Mathematical counterexample**: The univariate POP (Equation (3)), the dual SOS program
   (Equation (5)), and the generating set $S_\varepsilon$ all use the parabolic polynomial
   $x + (1 - \varepsilon)x^2$, whereas Equation (4) prints a minus sign
   $x - (1 - \varepsilon)x^2$. Under the literal minus sign at relaxation order $d = 1$, for every
   $\varepsilon \in [0, 1)$, any feasible moment vector $y = (1, y_1, y_2) \in \mathbb{R}^3$
   satisfies $y_2 = \ell_y(x^2) \ge 0$ and $y_1 - (1 - \varepsilon)y_2 \ge 0$, whence
   $\ell_y(x) = y_1 \ge (1 - \varepsilon)y_2 \ge 0$, attained at $y = (1, 0, 0)$. Thus the literal
   primal infimum at $d = 1$ is $0$, whereas $\mathrm{sos}_1(\varepsilon) = \varepsilon - 1 < 0$ for
   all $\varepsilon \in [0, 1)$, contradicting $\mathrm{mom}_1(\varepsilon) = \mathrm{sos}_1(\varepsilon)$.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2403_08329.sInf_literal_minus_mom_one_eq_zero_and_ne_sosVal`
     (`Papers/arxiv_2403_08329/LowerRelaxations.lean`)
4. **Sharp amended definition and theorems**:
   - `Papers.arxiv_2403_08329.momFeasibleSet` (`Papers/arxiv_2403_08329/Defs.lean`), using the
     consistent localizing generator $X + C(1 - \varepsilon)X^2$
   - `Papers.arxiv_2403_08329.momVal_eq_sosVal` and
     `Papers.arxiv_2403_08329.momVal_eq_relaxationVal`
     (`Papers/arxiv_2403_08329/CompactnessDuality.lean`: zero duality gap
     $\mathrm{mom}_d(\varepsilon) = \mathrm{sos}_d(\varepsilon) = v_d(\varepsilon)$ for all
     $d \ge 1$ and $\varepsilon \le 1$)
   - `Papers.arxiv_2403_08329.momVal_one_eq` (`Papers/arxiv_2403_08329/LowerRelaxations.lean`:
     $\mathrm{mom}_1(\varepsilon) = \varepsilon - 1$ for all $\varepsilon \in [0, 1]$)

---

### Note 2: Unboundedness of the Truncated Quadratic Module in Lemma 1

1. **Source location**: `revision_slowuniv3.tex`, Section 3.1, Lemma 1:
   > *"The set $\mathcal{M}(S_\varepsilon)_{2d}$ is compact and there always exists a solution
   > $(q, r, s, v)$ maximizing (5)."*
2. **Mathematical counterexample**: For every generating set $S \subseteq \mathbb{R}[X]$ and every
   degree bound $d \in \mathbb{N}$, the truncated quadratic module $\mathcal{M}(S)_{2d}$ is a convex
   cone containing the constant polynomial $1$, and hence containing $C(c) = c \cdot 1$ for every
   $c \ge 0$. Under the canonical finite-dimensional module topology (`moduleTopology ℝ ℝ[X]`, which
   restricts to the Euclidean topology on $\mathbb{R}[X]_{\le 2d} \cong \mathbb{R}^{2d+1}$), the
   continuous linear constant-coefficient functional $p \mapsto p_0$ maps $\mathcal{M}(S)_{2d}$ onto
   a superset of the unbounded ray $[0, \infty) \subset \mathbb{R}$. Consequently,
   $\mathcal{M}(S_\varepsilon)_{2d}$ is never compact for any $d \in \mathbb{N}$ and
   $\varepsilon \in \mathbb{R}$. What the proof establishes is that $\mathcal{M}(S_\varepsilon)_{2d}$
   is **closed** (since $[0.1, 0.9] \subseteq K(S_\varepsilon)$ gives $K(S_\varepsilon)$ nonempty
   interior) and that the value-bounded dual feasible slice
   $\{(q, r, s, v) \in \mathrm{sosFeasibleSet}(d, \varepsilon) : v \in [-1, 0]\}$
   (`sosFeasibleSlice d ε`) is **compact**, which yields the second clause of Lemma 1 (existence of
   a maximizing tuple $(q, r, s, v)$ in Equation (5)).
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2403_08329.not_isCompact_truncatedQuadraticModule`
     (`Papers/arxiv_2403_08329/CompactnessDuality.lean`)
   - `Papers.arxiv_2403_08329.not_isCompact_truncatedQuadraticModule_univConstraintSet`
     (`Papers/arxiv_2403_08329/CompactnessDuality.lean`)
4. **Sharp amended theorems**:
   - `Papers.arxiv_2403_08329.isClosed_truncatedQuadraticModule_of_Icc_subset` and
     `Papers.arxiv_2403_08329.isClosed_truncatedQuadraticModule_univConstraintSet`
     (closedness of $\mathcal{M}(S_\varepsilon)_{2d}$ for all $d \in \mathbb{N}$ and
     $\varepsilon \le 1$)
   - `Papers.arxiv_2403_08329.isCompact_sosFeasibleSlice` (compactness of
     `sosFeasibleSlice d ε` for $d \ge 1$ and $\varepsilon \le 1$)
   - `Papers.arxiv_2403_08329.exists_mem_sosFeasibleSet_eq_sosVal` and
     `Papers.arxiv_2403_08329.exists_mem_sosFeasibleSet_eq_relaxationVal`
     (dual SOS attainment for $d \ge 1$ and $\varepsilon \in [0, 1]$)

---

### Note 3: Endpoint Exactness at $\varepsilon = 1$ in Lemma 4 (Section 3.2.1)

1. **Source location**: `revision_slowuniv3.tex`, Section 3.2.1, Lemma 4:
   > *"When $\varepsilon > 0$, the first relaxation is never exact."*
2. **Mathematical counterexample**: Throughout the paper, the parameter domain is
   $\varepsilon \in [0, 1]$ (with $\varepsilon = 1$ included). At $\varepsilon = 1 > 0$, the parabolic
   constraint $x + (1 - \varepsilon)x^2 \ge 0$ reduces to $x \ge 0$, and the certificate
   $(q, r, s, v) = (0, 0, 1, 0) \in \mathrm{sosFeasibleSet}\,1\,1$ gives
   $x - 0 = 0 + 0 \cdot (1 - x^2) + 1 \cdot x$, so $v_1(1) = 0 = v^\star(1)$ and the first
   relaxation **is** exact at $\varepsilon = 1$ (with step threshold $\varepsilon_1 = 1$, matching
   Theorem 1 at $d = 0$: $1 \le \varepsilon_1 \le 4^0 = 1$). The proof derives
   $v_1(\varepsilon) = \varepsilon - 1$ for all $\varepsilon \in [0, 1]$, which is strictly less
   than $v^\star(\varepsilon) = 0$ if and only if $\varepsilon \in (0, 1)$.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2403_08329.isExactRelaxation_one_one`
     (`Papers/arxiv_2403_08329/LowerRelaxations.lean`)
   - `Papers.arxiv_2403_08329.not_forall_Ioc_not_isExactRelaxation_one` and
     `Papers.arxiv_2403_08329.not_forall_pos_not_isExactRelaxation_one`
     (`Papers/arxiv_2403_08329/LowerRelaxations.lean`)
4. **Sharp amended theorems**:
   - `Papers.arxiv_2403_08329.relaxationVal_one_eq` and
     `Papers.arxiv_2403_08329.momVal_one_eq`
     ($v_1(\varepsilon) = \mathrm{mom}_1(\varepsilon) = \varepsilon - 1$ for all
     $\varepsilon \in [0, 1]$)
   - `Papers.arxiv_2403_08329.not_isExactRelaxation_one`
     (non-exactness for all $\varepsilon \in (0, 1)$)
   - `Papers.arxiv_2403_08329.isExactRelaxation_one_iff_of_mem_Icc`
     ($v_1(\varepsilon) = v^\star(\varepsilon) \iff \varepsilon = 0 \lor \varepsilon = 1$ on $[0, 1]$)
   - `Papers.arxiv_2403_08329.stepThreshold_one` ($\varepsilon_1 = 1$)

## Source & Attribution

- **Title**: *Slow convergence of the moment-SOS hierarchy for an elementary polynomial optimization problem*
- **Author(s)**: Didier Henrion, Adrien Le Franc, Victor Magron
- **Copyright**: Copyright © 2025 Didier Henrion, Adrien Le Franc, Victor Magron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.08329 (`arXiv:2403.08329v2`); DOI: https://doi.org/10.1137/24m1645942; SIAM Journal on Applied Algebra and Geometry (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Complete, `sorry`-free Lean 4 formalization of `arXiv:2403.08329v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with **zero** `PaperLib` megatheorems and **zero** unproven
conjecture hypotheses.

## Module Structure

| Module | Scope |
|:--- |:--- |
| `PaperLib/Analysis/Polynomial/UniformGridBound.lean` | Reusable `PaperLib` module: Sherstov's uniform-grid Lagrange cardinal basis identity and $(4e)^n$ coefficient $\ell^1$-norm and individual coefficient bounds on $[0, 1]$ and $[a, b]$ ($a < b$). |
| `Papers/arxiv_2403_08329/Defs.lean` | Section 2 POP designs (Equations (1)–(3)), basic closed semialgebraic sets, truncated/full quadratic modules, lower semicontinuity and discontinuity of $v^\star(\varepsilon)$ at $0$, primal moment and dual SOS relaxations (Equations (4)–(6)), weak duality, step threshold $\varepsilon_d$ (Equation (7)), reduced exact set $\mathcal{M}^\star(S_\varepsilon)_{2d}$ (Equation (8)), and class $S_d$ (Equation (23)). |
| `Papers/arxiv_2403_08329/CompactnessDuality.lean` | Marshall closedness of $\mathcal{M}(S)_{2d}$ when $\mathrm{int}\,K(S) \ne \emptyset$, Lemma 1 cone non-compactness disproof (`not_isCompact_truncatedQuadraticModule`), compactness of the value-bounded dual slice `sosFeasibleSlice d ε` and Lemma 1 dual attainment, Josz–Henrion strong duality (`momVal_eq_sosVal`) and primal attainment, Proposition 2 step-threshold attainment, Lemma 2 monotonicity, staircase equivalence and antitonicity, Remark 1 KKT uniqueness, and the $-X^2 \ge 0$ unattained-SOS witness. |
| `Papers/arxiv_2403_08329/LowerRelaxations.lean` | Section 3.2 lower-order relaxations: $d = 1$ (Lemma 3 at $\varepsilon = 0$, Equation (4) literal-sign duality-gap counterexample, Lemma 4 endpoint disproof at $\varepsilon = 1$, exact formula $v_1(\varepsilon) = \mathrm{mom}_1(\varepsilon) = \varepsilon - 1$ on $[0, 1]$, strict-interior non-exactness on $(0, 1)$, $\varepsilon_1 = 1$), $d = 2$ (Lemma 5: $\varepsilon_2 = 1 - \sqrt{3}/2$), and $d = 3$ (Lemma 6: trigonometric-radical upper bound on $\varepsilon_3$). |
| `Papers/arxiv_2403_08329/HigherRelaxations.lean` | Section 3.3 higher-order relaxations: Fekete–Markov–Lukács multiplier reduction between the exact $v^\star(\varepsilon) = 0$ SOS identity (Equation (21)) and the univariate nonnegativity inequality on $[-1, 1]$ (Equation (22)), hyperbola enclosure, Proposition 3 ($(ax - 1)^{2d}$ exactness certificate), Proposition 4 (Sherstov-based upper bound on $\max_{s \in S_d} s(-1)$), Theorem 1 ($(1 + 2d(4e)^{2d})^{-1} \le \varepsilon_{d+1} \le 4^{-d}$), and arbitrarily slow finite convergence. |
| `Papers/arxiv_2403_08329/SaturationStability.lean` | Proposition 1 (finite convergence), degenerate $d = 0$ boundary sharpness, Section 4 natural descriptions $\{X(1 - X)\}$ and $\{X, 1 - X\}$, degree-$2\lceil m/2\rceil$ truncation, equality $\mathcal{M}(S_\varepsilon) = \mathcal{M}(\{X(1 - X)\})$, saturation and stability of $\mathcal{M}(S_\varepsilon)$ on $(0, 1]$, Stengle's non-saturated non-stable cubic $\{(1 - X^2)^3\}$, bivariate circle-and-parabola POP (Equation (2)) SOS lift, separable $n$-variate equivalence, and joint $\varepsilon = 1/10$ benchmark. |

*(Note: Remark 2 in Section 3.3 is an informal bit-complexity remark citing an external symbolic
algorithm in $\tilde{O}(\log(1/\varepsilon)^4)$ boolean operations and is not a self-contained
mathematical theorem of the paper; all algebraic and analytic content of Sections 1–4 is formalized
in full.)*
