# Formalization of *Parabolic Approximation & Relaxation for MINLP*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Parabolic Approximation & Relaxation for MINLP** by Adrian Göß, Robert Burlacu, and Alexander Martin (`arXiv:2407.06143v2`). All formalized definitions, theorems, algorithms, and counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record four discrepancies identified during the formalization of Adrian Göß, Robert Burlacu, and Alexander Martin, *Parabolic Approximation & Relaxation for MINLP* (`arXiv:2407.06143v2`), together with explicit Lean 4 counterexamples on genuine `BoxIntegral.Box`, `Paraboloid`, and `l1LipschitzOn` carriers and the amended formulations proved in Lean 4 under standard Lean axioms.

---

### 1. Section 2.1, Constraint `(5d)` and Theorem 2.5 (`approximation.tex:79, 97-99, 208-212, 225`)

- **Source location**: `arXiv:2407.06143v2`, `approximation.tex`, definition of $\mathcal{N}(\mathbf{t})$ (line 79), constraint `(5d)` (lines 97–99), and Theorem 2.5 (lines 208–212, proof line 225).
- **Printed statement**:
  > $$\mathcal{N}(\mathbf{t}) = \left\{ \mathbf{t} + \sum_{i = 1}^n u_i \Delta t_i \mathbf{e}_i \in \mathcal{G}_\varepsilon \;\middle|\; \mathbf{u} \in \{-1, 1\}^n \right\},$$
  > $$\left|\frac{\mathrm{d}}{\mathrm{d}x_i} p^l(\mathbf{t}')\right| \leq 2L + M_2(1 - s^l_{\mathbf{t}}), \qquad l \in [K],\; i \in [n],\; \mathbf{t} \in \mathcal{G}_\varepsilon,\; \mathbf{t}' \in \mathcal{N}(\mathbf{t}).$$
- **Note**: Because every $\mathbf{u} \in \{-1, 1\}^n$ has nonzero entries $u_i = \pm 1$, the grid point $\mathbf{t}$ itself never belongs to $\mathcal{N}(\mathbf{t})$. For a strictly interior sub-box $[\mathbf{t}, \mathbf{t} + \Delta\mathbf{t}]$ where each coordinate grid index satisfies $1 \leq k_i$ and $k_i + 1 < m_i$, $\mathcal{N}(\mathbf{v}_0)$ contains grid points on both sides of $\mathbf{v}_0$ and suffices for the derivative bound (`epsBelowApprox_subBox_of_raw_interior`). At boundary vertices $\mathbf{t}$ with $t_i = a_i$ or $t_i = b_i$, however, $\mathcal{N}(\mathbf{t})$ only contains points on one side of $t_i$, so constraint `(5d)` leaves $\left|\frac{\mathrm{d}}{\mathrm{d}x_i} p^l(\mathbf{t})\right|$ unconstrained when $s_{\mathbf{t}}^l = 1$. On $\mathcal{D} = [0, 1/3]$ with non-constant $f(x) = x/2$ ($L = 1$), $\varepsilon = 1$, $\delta = 1/2$, $\nu = 1/4$, $C = 12$, $\Delta t = 1/3$, $\Delta d = 1/36$, $K = 2$, $M_1 = 10$, $M_2 = 12$, the paraboloids $p^0(x) = 18(x - 1/3)^2 - 5/2$ and $p^1(x) = 18x^2 - 7/3$ satisfy all standing assumptions, bounds `(2)`–`(3)`, all raw MIP constraints `(5b)`–`(5k)`, and zero objective, yet $\max_l p^l(1/6) = -11/6 < -11/12 = f(1/6) - \varepsilon$, violating `(C1)`.
- **Lean counterexamples**:
  - `Papers.arxiv_2407_06143.err1_isApproxMipFeasibleRaw` (`Papers/arxiv_2407_06143/ErrataCounterexamples.lean`)
  - `Papers.arxiv_2407_06143.err1_approxMipObjective_eq_zero` (`Papers/arxiv_2407_06143/ErrataCounterexamples.lean`)
  - `Papers.arxiv_2407_06143.err1_not_isEpsBelowApprox` (`Papers/arxiv_2407_06143/ErrataCounterexamples.lean`)
  - `Papers.arxiv_2407_06143.raw_5d_not_epsBelowApprox` (`Papers/arxiv_2407_06143/ErrataCounterexamples.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2407_06143.isEpsBelowApprox_of_mip_c1` and `isEpsBelowApprox_of_isApproxMipFeasible` using `t' ∈ insert t (neighborSet D.lower Δt mt t)` in `IsApproxMipFeasible` (`Papers/arxiv_2407_06143/MipCorrectness.lean`), together with `epsBelowApprox_subBox_of_raw_interior` on strictly interior sub-boxes.

---

### 2. Section 2.2, Theorem 2.1 (`approximation.tex:61, 129-131`)

- **Source location**: `arXiv:2407.06143v2`, `approximation.tex`, definition of $\mathcal{G}_\varepsilon$ (line 61) and Theorem 2.1 (lines 129–131).
- **Printed statement**:
  > $$K = \lvert \mathcal{G}_\varepsilon \rvert = \prod_{i = 1}^n \left\lceil \frac{b_i - a_i}{\Delta} \right\rceil.$$
- **Note**: Under the integrality assumption $(b_i - a_i) / \Delta = m_i \in \mathbb{N}$ (`approximation.tex:58`), each factor of $\mathcal{G}_\varepsilon$ contains $m_i + 1$ points $a_i + k\Delta$ for $k \in \{0, 1, \dots, m_i\}$, so $\lvert \mathcal{G}_\varepsilon \rvert = \prod_{i=1}^n \left(\frac{b_i - a_i}{\Delta} + 1\right)$ rather than $\prod_{i=1}^n \lceil (b_i - a_i)/\Delta \rceil$ (which omits one boundary point per coordinate). For $[a, b] = [0, 1]$ and $\Delta = 1/2$, $\lvert \mathcal{G}_\varepsilon \rvert = 3 \neq 2 = \lceil (1 - 0)/(1/2) \rceil$, and no $2$-point family can cover $\mathcal{G}_\varepsilon$.
- **Lean counterexamples**:
  - `Papers.arxiv_2407_06143.gridFinset_card_ne_ceil_prod` (`Papers/arxiv_2407_06143/ErrataCounterexamples.lean`)
  - `Papers.arxiv_2407_06143.gridSet_not_covered_by_two_points` (`Papers/arxiv_2407_06143/ErrataCounterexamples.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2407_06143.card_gridFinset` (`Papers/arxiv_2407_06143/Defs.lean`)
  - `Papers.arxiv_2407_06143.exists_zeroObj_isApproxMipOptimal` with `K = (gridFinset D.lower (fun _ ↦ Δ) m).card = ∏ i, (m i + 1)` (`Papers/arxiv_2407_06143/MipCorrectness.lean`).

---

### 3. Section 2.1 and Appendix A.1, Constraints `(5f)` and `(5k)` (`approximation.tex:101, 106`, `appendix.tex:82`)

- **Source location**: `arXiv:2407.06143v2`, `approximation.tex`, constraints `(5f)` (line 101) and `(5k)` (line 106), and `appendix.tex`, proof of Theorem 2.1 (line 82).
- **Printed statement**:
  > $$v_{\mathbf{d}}^l \geq \int_{\mathcal{B}(\mathbf{d})} p^l(\mathbf{x}) - (f(\mathbf{x}) - \nu\varepsilon) \,\mathrm{d}\mathbf{x}, \qquad v_{\mathbf{d}}^l \geq 0, \qquad l \in [K],\; \mathbf{d} \in \mathcal{G},$$
  > where $\mathcal{B}(\mathbf{d}) = [\mathbf{d}, \mathbf{d} + \Delta \mathbf{d}]$.
- **Note**: Unlike the objective `(5a)` (`approximation.tex:94`), which sums only over $\mathbf{d} \in \mathcal{G} \cap [\mathbf{a}, \mathbf{b})$, constraints `(5f)` and `(5k)` index $\mathbf{d} \in \mathcal{G}$. This includes upper-boundary points with $d_i = b_i$, for which $\mathcal{B}(\mathbf{d}) = [\mathbf{d}, \mathbf{d} + \Delta\mathbf{d}]$ extends outside $\mathcal{D} = [\mathbf{a}, \mathbf{b}]$, where $f$ is neither assumed Lipschitz nor constrained by `(5e)` (`appendix.tex:82` likewise asserts $v_{\mathbf{d}} = 0$ for $\mathbf{d} \in \mathcal{G}$ from Lipschitz bounds on $\mathcal{D}$). On $\mathcal{D} = [0, 1]$ with valid Theorem 2.1 and `(2)`–`(3)` parameters $L = 1$, $\varepsilon = 12$, $\delta = 6$, $\nu = 1/4$, $C = 2$, $\Delta = 1$, $m = 1$, $K = 2$, globally continuous non-constant $f(x) = x - 20 \max(0, x - 1)$ (equal to $x$ on $[0, 1]$), and the `existenceParaboloid` family $p^0(x) = -x^2 - 6$, $p^1(x) = -(x - 1)^2 - 5$, the upper-boundary point $d_0 = 1 \in \mathcal{G}$ yields $\mathcal{B}(1) = [1, 2] \not\subseteq \mathcal{D}$ with positive integrals $\int_1^2 (p^0(x) - (f(x) - 3))\,\mathrm{d}x = 19/6$ and $\int_1^2 (p^1(x) - (f(x) - 3))\,\mathrm{d}x = 37/6$, making $v = 0$ infeasible in raw `(5f)` even though $(p, s, 0)$ is an optimal zero-objective solution to the repaired MIP.
- **Lean counterexamples**:
  - `Papers.arxiv_2407_06143.err3_upper_boundary_properties` (`Papers/arxiv_2407_06143/ErrataCounterexamples.lean`)
  - `Papers.arxiv_2407_06143.err3_boundary_subBox_integral_eq` (`Papers/arxiv_2407_06143/ErrataCounterexamples.lean`)
  - `Papers.arxiv_2407_06143.err3_zero_slack_repaired_feasible_but_raw_infeasible` (`Papers/arxiv_2407_06143/ErrataCounterexamples.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2407_06143.IsApproxMipFeasible` restricts `(5f)` and `(5k)` to `d ∈ gridHalfOpenSet D Δd md` ($\mathcal{G} \cap [\mathbf{a}, \mathbf{b})$), matching objective `(5a)` (`Papers/arxiv_2407_06143/Defs.lean`, `MipCorrectness.lean`).

---

### 4. Section 3.1, Algorithm 2 (`method.tex:91-97`)

- **Source location**: `arXiv:2407.06143v2`, `method.tex`, Algorithm 2, lines 91–97.
- **Printed statement**:
  > Check `(C2)` by computing $c^l \coloneqq \min_{\mathbf{x} \in \mathcal{D}} \{ p^l(\mathbf{x}) - f(\mathbf{x}) \}$ for $l \in [K]$;
  > if $\exists l \in [K] : c^l > 0$ then increase $T$ else set $T\text{-bound} \leftarrow \text{true}$;
  > shift each $p^l$ by $-c^l$, $l \in [K]$.
- **Note**: Enforcing $p^l(\mathbf{x}) - c^l \leq f(\mathbf{x})$ for all $\mathbf{x} \in \mathcal{D}$ (`(C2)`) and verifying $p^l \leq f$ when $c^l \leq 0$ requires $c^l = \max_{\mathbf{x} \in \mathcal{D}} \{ p^l(\mathbf{x}) - f(\mathbf{x}) \}$ rather than $\min_{\mathbf{x} \in \mathcal{D}} \{ p^l(\mathbf{x}) - f(\mathbf{x}) \}$. On $\mathcal{D} = [0, 1]$ with valid standing parameters $L = 1$, $\varepsilon = 12$, $\delta = 6$, $\nu = 1/4$, $C = 2$, $\Delta = 1$, $m = 1$, $K = 2$, non-constant $f(x) = x$, and the zero-objective MIP-feasible solution $p^0(x) = -x^2 - 6$, $p^1(x) = -(x - 1)^2 - 5$, minimizing $p^l - f$ yields $c^0 = -8 \leq 0$ (at $x = 1$) and $c^1 = -6 \leq 0$ (at $x = 0$); the algorithm sets `T-bound ← true`, shifts $p^l$ by $-c^l$, passes the `(C1)` check (`D-bound ← true`), and returns $(p^0 + 8, p^1 + 6)$, where $(p^0 + 8)(0) = 2 > 0 = f(0)$ violates `(C2)`.
- **Lean counterexamples**:
  - `Papers.arxiv_2407_06143.err4_min_shift_violates_C2` (`Papers/arxiv_2407_06143/ErrataCounterexamples.lean`)
  - `Papers.arxiv_2407_06143.err4_max_shift_satisfies_C2` (`Papers/arxiv_2407_06143/ErrataCounterexamples.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2407_06143.practicalCheck_max_shift_underestimator`, `exists_practicalCheck_bounds`, and `practicalAlg_soundness` (`Papers/arxiv_2407_06143/AlgorithmsAndRelaxation.lean`).

## Source & Attribution

- **Title**: *Parabolic Approximation & Relaxation for MINLP*
- **Author(s)**: Adrian Göß, Robert Burlacu, Alexander Martin
- **Copyright**: Copyright © 2025 Adrian Göß, Robert Burlacu, Alexander Martin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06143 (`arXiv:2407.06143v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized**: All mathematical definitions, MIP formulations, lemmas, theorems, search/relaxation algorithms, and remarks in Sections 1–3 (`introduction.tex`, `approximation.tex`, `method.tex`) and Appendix A (`appendix.tex:1-256`) of `arXiv:2407.06143v2`, proved under standard Lean axioms.
- **Discrepancies documented and repaired**: Four statement/indexing discrepancies in the preprint (see `## Formalization Notes`) are proved in amended form and accompanied by Lean counterexamples in `ErrataCounterexamples.lean`. In Remark 3.1 (`method.tex:229-237`), the decreasing-outside-domain condition is formalized explicitly via endpoint-slope inequalities (`0 ≤ ∂p(-π/2)` and `∂p(3π/2) ≤ 0`), and `exists_sin_nonposQuad_not_global` records why non-positive quadratic curvature alone does not imply global underestimation on `ℝ`.
- **Outside scope**: Empirical MINLPLib computational results, sampling tables, and TikZ approximation plots in Section 4 (`computations.tex`) and Appendix B (`appendix.tex:258-1277`).

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2407_06143.Defs` | `introduction.tex` §1.2; `approximation.tex` §2, `(2)`–`(5k)` | `Paraboloid`, `maxParaboloid`, `IsEpsBelowApprox`, `IsOneSidedUnderestimator`, `IsParabolicApprox`, `l1LipschitzOn`, `gridSet`, `gridHalfOpenSet`, `subBox`, `neighborSet`, `IsApproxMipFeasibleRaw`, `IsApproxMipFeasible`, `approxMipObjective`, `IsZeroObjApproxMipOptimal` |
| `Papers.arxiv_2407_06143.ParaboloidBounds` | `approximation.tex` Lemmas 2.2–2.3; `appendix.tex` §§A.2–A.3 | `Paraboloid.partialDeriv_abs_le_of_endpoints`, `Paraboloid.l1LipschitzOn_of_endpoints`, `Paraboloid.linfLipschitzOn_of_endpoints`, `boxVertices_convexHull_eq_Icc`, `exists_caratheodory_boxVertices`, `min_ge_neg_l1Lipschitz_box`, `min_ge_neg_l1Lipschitz_boxIcc` |
| `Papers.arxiv_2407_06143.BoxIntegralBound` | `approximation.tex` Lemma 2.4; `appendix.tex` §A.4 | `setIntegral_Icc_abs_sub`, `setIntegral_boxIcc_l1Norm_sub`, `l1Norm_sq_le_card_mul_sum_sq`, `boxMaxWidth`, `max_le_sqrt_three_sub_one_box` |
| `Papers.arxiv_2407_06143.MipCorrectness` | `approximation.tex` Theorems 2.1, 2.5, 2.6; `appendix.tex` §A.1 | `existenceParaboloid`, `exists_zeroObj_isApproxMipOptimal_of_bigM`, `exists_zeroObj_isApproxMipOptimal`, `isEpsBelowApprox_of_mip_c1`, `epsBelowApprox_subBox_of_raw_interior`, `isOneSidedUnderestimator_of_mip_c2`, `isParabolicApprox_of_isApproxMipFeasible_zeroObj`, `nonvacuity_2d_mip` |
| `Papers.arxiv_2407_06143.AlgorithmsAndRelaxation` | `introduction.tex` `(1)`; `method.tex` Algorithms 1–2, Problem `(6)`, Remark 3.1 | `hasZeroObjApproxMip_mono`, `binSearchMin_spec`, `doublingBinSearchMin_spec`, `mipBinSearch_isParabolicApprox_and_minimal`, `practicalCheck_max_shift_underestimator`, `exists_practicalCheck_bounds`, `practicalAlg_soundness`, `minlpMixedIntDomain`, `MinlpFeasible`, `ParabolicRelaxFeasible`, `minlpFeasible_subset_parabolicRelaxFeasible`, `parabolicRelax_dual_bound`, `parabolicRelax_eps_feasible`, `parabolicBothFeasible_iff_minlpFeasible`, `auxVar_twoSided_relaxation`, `sin_global_underestimator_of_endpointSlopes`, `sin_periodic_concat_approx`, `cos_periodic_concat_approx_of_sin` |
| `Papers.arxiv_2407_06143.ErrataCounterexamples` | Verified discrepancies in `approximation.tex`, `method.tex`, `appendix.tex` | `raw_5d_not_epsBelowApprox`, `gridFinset_card_ne_ceil_prod`, `gridSet_not_covered_by_two_points`, `err3_zero_slack_repaired_feasible_but_raw_infeasible`, `err4_min_shift_violates_C2`, `err4_max_shift_satisfies_C2` |
| `Papers.arxiv_2407_06143` | Root umbrella module | Re-exports all six submodules |

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2407_06143
```
