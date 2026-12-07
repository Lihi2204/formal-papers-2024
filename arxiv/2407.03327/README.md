# Lean 4 Formalization of `arXiv:2407.03327v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An optimal method for high order mixed derivatives of bivariate functions*
- **Author(s)**: Y. V. Semenova, S. G. Solodky
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2407.03327 (`arXiv:2407.03327v1`); arXiv math.NA
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint (`Cmam_Ver4_ForArxiv.tex`, English). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Canonical carriers**: Uses `Mathlib` / `TauCeti` / `PaperLib` carriers directly
  (`MeasureTheory.Lp ℝ 2 squareMeasure`, `C(UnitSquare, ℝ)`, `HilbertBasis.prod`,
  `Polynomial.jacobiHilbertBasis`, `Polynomial.legendre`, `lp _ p`) inside
  `namespace Papers.arxiv_2407_03327`.
* **Mathematical coverage**: Formalizes every mathematical definition, construction, lemma,
  proposition, theorem, corollary, and analytic remark of Sections 1–4 of `arXiv:2407.03327v1`,
  including the explicit asymptotic regime hypothesis $r \le N$ (with verified counterexamples
  showing its necessity) for Theorems 4.1 and 4.3; see [Formalization Notes](#formalization-notes).
  Section 5 ("Computational experiments", Examples 1–2, Tables 1–3, Figs. 1–3) consists of MATLAB
  numerical experiments rather than mathematical proofs.

## Module Map

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2407_03327.lean` | Umbrella | Publicly imports and exports all paper modules |
| `Papers/arxiv_2407_03327/Defs.lean` | Section 1 | `L2Square`, `ContSquare`, `contToL2`, `fourierLegendreCoeff`, `ellPNorm`, `IsDeltaPerturbation`, `MemSmoothnessSpace`, `smoothnessNorm`, `InSmoothnessUnitBall`, `hyperbolicCross`, `boxDomain`, `truncationMethodC`/`L2`, `hcTruncationC`/`L2`, `mixedDerivC`/`L2`, `galerkinInfo`, `algoErrorC`/`L2`, `minimalRadiusC`/`L2`, `constTilde`/`Line`/`DoubleLine` |
| `Papers/arxiv_2407_03327/LegendreDeriv.lean` | Sections 1, 2, 4 | Orthonormal Legendre polynomials, Müller derivative formula (eq. (2.7)), parity-chain weights `chainFactor`/`chainFactor2D` (eqs. (2.8)–(2.10)), endpoint derivatives, lower-bound product engines (eqs. (4.2)–(4.3)) |
| `Papers/arxiv_2407_03327/SeriesBounds.lean` | Sections 2–3 | Hyperbolic cross cardinality `card(Γ_n) ≍ n log n` and discrete hyperbolic-cross / tail power-sum bounds |
| `Papers/arxiv_2407_03327/SpaceBridge.lean` | Sections 2–4 | Exact Parseval/Bessel norms on `tensorLegendreDerivL2`, endpoint supremum bounds on `[-1, 1]`, Hölder & smoothness weighted sum inequalities |
| `Papers/arxiv_2407_03327/TruncationPerturbation.lean` | Sections 2–3 | `L_2(Q)` and `C(Q)` perturbation error lemmas (Lemma 2.4 and Lemma 3.3), plus square-box perturbation estimates (Remark 2.7 and Remark 3.6) |
| `Papers/arxiv_2407_03327/TruncationErrorL2.lean` | Section 2 | `L_2(Q)` truncation error bounds (Lemma 2.3 and Remark 2.7) |
| `Papers/arxiv_2407_03327/TruncationErrorC.lean` | Section 3 | Unit-ball `C(Q)` truncation bounds, unconditional `C(Q)` series convergence (Remark 3.2) |
| `Papers/arxiv_2407_03327/MinimalRadius.lean` | Section 4 | Lower bounds `minimalRadiusC_ge_constLine_mul_rpow` (Theorem 4.1) and `minimalRadiusL2_ge_constDoubleLine_mul_rpow` (Theorem 4.3) under the asymptotic regime hypothesis `hrN : r ≤ N`, plus nontrivial witness checks |
| `Papers/arxiv_2407_03327/EstimateL2.lean` | Section 2 | `hc_full_error_L2` (eq. (2.2)), `hc_accuracy_L2` (Theorem 2.5), `hc_algo_accuracy_and_card_L2` (Corollary 2.6), `box_accuracy_and_card_L2` (Remark 2.7), shared balancing helpers `hc_balance_bound` and `exists_hc_param_card_le` |
| `Papers/arxiv_2407_03327/EstimateC.lean` | Section 3 | `contToL2_mixedDerivC_eq` (Remark 3.2), `box_truncation_error_C`, `hc_truncation_error_C` (Lemma 3.1), `hc_full_error_C`, `hc_accuracy_C` (Theorem 3.4), `hc_algo_accuracy_and_card_C` (Corollary 3.5), `box_accuracy_and_card_C` (Remark 3.6) |
| `Papers/arxiv_2407_03327/Optimality.lean` | Section 4 | Threshold bridge `rpow_neg_inv_le_nat_iff`, `minimalRadiusC_sharp_order` (Theorem 4.2), `minimalRadiusL2_sharp_order` (Theorem 4.4), joint non-vacuity witnesses, and counterexamples `th5_1_counterexample_without_r_le_N` and `th5_4_counterexample_without_r_le_N` showing necessity of `r ≤ N` in Theorems 4.1 and 4.3 |

## Formalization Notes

Source: Y. V. Semenova, S. G. Solodky, *"An optimal method for high order mixed derivatives of
bivariate functions"*, `arXiv:2407.03327v1`
(`Cmam_Ver4_ForArxiv.tex`).

### Missing Asymptotic Regime Condition $r \le N$ in Theorems 4.1 and 4.3

* **Location in source**:
  - Proof step bounding $\|f_1\|_{s,\mu}$ (`Cmam_Ver4_ForArxiv.tex:1002-1010`).
  - Theorem 4.1 (`Cmam_Ver4_ForArxiv.tex:1106-1113`).
  - Theorem 4.3 (`Cmam_Ver4_ForArxiv.tex:1168-1175`).

* **Issue**:
  In Section 4, the test function $f_1$ sums $\varphi_k(t) \varphi_r(\tau)$ over $N$ indices
  $k \in [N + r, 3N + r]$, and the norm estimate $\|f_1\|_{s,\mu}^s \le \widetilde{c}^s (1 + 4^{s\mu})$
  (`Cmam_Ver4_ForArxiv.tex:1004-1009`) uses $k \le 3N + r \le 4N$. That bound requires the tacit
  asymptotic hypothesis $r \le N$, which is omitted from the stated hypotheses of Theorem 4.1
  and Theorem 4.3.

  Without $r \le N$, every explicit hypothesis of Theorems 4.1 and 4.3 can be satisfied while their
  conclusions fail strictly: for $N = 1$ and large $r$, every surviving term of $f^{(r,r)}$ has
  indices $k, j \ge r$ (so $(k j)^{-\mu} \le r^{-2\mu}$), allowing the trivial empty-domain
  algorithm ($\Omega = \emptyset$, $\psi = 0$) to achieve worst-case error $O(r^{-2\mu})$, whereas
  $\overline{c}$ and $\overline{\overline{c}}$ only decay like $r^{-\mu}$.

* **Counterexamples in Lean** (`Papers/arxiv_2407_03327/Optimality.lean`, standard Lean axioms):
  At concrete parameters $r = 8$, $N = 1$, $s = 1$, $\mu = 150$, $p = \infty$, $\delta = 1/2$, all
  explicit conditions of both theorems hold—including $1 \le r, N, s$, $\mu > 2r - 1/s + 3/2$,
  $1 \le p \le \infty$, and $N \ge (r^\mu \delta / \widetilde{c})^{-1/(\mu + 1/s - 1/p)}$—yet:
  - `Papers.arxiv_2407_03327.th5_1_counterexample_without_r_le_N`:
    $R_{1, 1/2}^{(8,8)}(L^{150}_{1,2}, C, \ell_\infty) \le 2^{-783} < 2^{-754} \le \frac{\overline{c}}{2} \cdot 1^{-150 + 16 - 1 + 3/2}$.
  - `Papers.arxiv_2407_03327.th5_4_counterexample_without_r_le_N`:
    $R_{1, 1/2}^{(8,8)}(L^{150}_{1,2}, L_2, \ell_\infty) \le 2^{-782} < 2^{-765} \le \overline{\overline{c}} \cdot 1^{-150 + 16 - 1 + 1/2}$.

* **Sharp Repair and Downstream Results**:
  Adding the natural asymptotic hypothesis `hrN : r ≤ N` makes both Theorems 4.1 and 4.3 completely
  valid:
  - `Papers.arxiv_2407_03327.minimalRadiusC_ge_constLine_mul_rpow` (Theorem 4.1),
  - `Papers.arxiv_2407_03327.minimalRadiusL2_ge_constDoubleLine_mul_rpow` (Theorem 4.3).
  Both downstream optimality theorems (Theorems 4.2 and 4.4, where $N \asymp N_*(\delta) \to \infty$
  as $\delta \to 0^+$ automatically implies $r \le N$) require no extra hypothesis and are proved in
  full in `Papers/arxiv_2407_03327/Optimality.lean` (`minimalRadiusC_sharp_order` and
  `minimalRadiusL2_sharp_order`).
