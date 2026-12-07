# Hereditary Completeness of Exponential Systems in $\mathcal{H}_\Lambda(a, b)$ and Spectral Synthesis (`arXiv:2401.01132`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Source**: Elias Zikkos, Gajath Gunatillake, *"Hereditary completeness of Exponential systems $\{e^{\lambda_n t}\}_{n=1}^{\infty}$ in their closed span in $L^2 (a, b)$ and Spectral Synthesis"*, `arXiv:2401.01132v1` (`main.tex`).

### 1. Proof-Step Inequality $\|e_n\|_{L^2(a, b)} < e^{\lambda_n b}$ for Small Positive $\lambda_n$ (`main.tex` lines 514, 684, 712)

#### Note

In the proofs of **Lemma 4.1** (`\label{compactoperator}`, `main.tex` line 514) and **Lemma 4.4** (`\label{TheAdjoint}`, `main.tex` lines 684 and 712), the text bounds the $L^2(a, b)$ norm of $e_n(t) = e^{\lambda_n t}$ by

$$\|e_n\|_{L^2(a, b)} < e^{\lambda_n b} \qquad (\text{respectively, } \le e^{\lambda_n b}).$$

Because

$$\|e_n\|_{L^2(a, b)}^2 = \int_a^b e^{2\lambda_n t}\,dt = \frac{e^{2\lambda_n b} - e^{2\lambda_n a}}{2\lambda_n},$$

this bound holds whenever $\lambda_n \ge 1 / 2$ (formalized as `Papers.arxiv_2401_01132.expVec_norm_lt_exp_of_half_le`), but does not hold in general under the paper's standing hypothesis `\label{LKcondition}` ($\lambda_n > 0$ only), because the denominator $2\lambda_n$ can be less than $1$.

#### Lean Counterexample (`Papers.arxiv_2401_01132.not_expVec_norm_lt_exp_small_lambda`)

In `Papers/arxiv_2401_01132/Defs.lean`, `not_expVec_norm_lt_exp_small_lambda` exhibits a valid interval $(a, b) = (0, 10)$ and exponent sequence $\Lambda_n = (n + 1)^2 / 4$ satisfying every condition of `\label{LKcondition}` ($\Lambda_n > 0$, $\Lambda_{n+1} - \Lambda_n \ge 3/4 > 0$, $\sum_{n=0}^\infty \Lambda_n^{-1} < \infty$), for which $\Lambda_0 = 1/4$ and

$$\|e_0\|_{L^2(0, 10)}^2 = \int_0^{10} e^{t/2}\,dt = 2e^5 - 2 > e^5 = \bigl(e^{\Lambda_0 \cdot 10}\bigr)^2,$$

so `Real.exp (Λ 0 * 10) < ‖expVec 0 10 Λ 0‖`.

#### Repaired Proof and Unchanged Lemma Statements

The statements of **Lemma 4.1**, **Lemma 4.4**, **Theorem 4.1**, and **Corollary 4.1** remain valid without any additional restriction on $\lambda_0$: replacing $e^{\lambda_n b}$ by the universal bound

$$\|e_n\|_{L^2(a, b)} \le \sqrt{b - a}\,e^{\lambda_n b}$$

(`Papers.arxiv_2401_01132.expVec_norm_le`) multiplies the $n$-independent constant $m_\varepsilon$ by $\sqrt{b - a}$, leaving the exponential factor $e^{(-\delta + \varepsilon)\lambda_n}$ and every theorem conclusion completely unchanged.

## Source & Attribution

- **Title**: *Hereditary completeness of Exponential systems $\{e^{\lambda_n t}\}_{n=1}^{\infty}$ in their closed span in $L^2 (a, b)$ and Spectral Synthesis*
- **Author(s)**: Elias Zikkos, Gajath Gunatillake
- **Copyright**: Copyright © 2024 Elias Zikkos, Gajath Gunatillake (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.01132 (`arXiv:2401.01132`, submitted 2024-01-02); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, examples, remarks, and corollaries of the paper (`main.tex`, `arXiv:2401.01132`) **100% under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero domain-specific axioms.

Conventions:
- Sequences $\Lambda = \{\lambda_n\}_{n \in \mathbb{N}}$, $\{e^{\lambda_n t}\}_{n \in \mathbb{N}}$, $\{r_n\}_{n \in \mathbb{N}}$, and $\{u_n\}_{n \in \mathbb{N}}$ are indexed over `ℕ` starting at `0` (shifted by `1` relative to the paper's `1`-based indexing, preserving all mathematical statements identically).
- The ambient inner product `paperInner` is defined as $\langle f, g\rangle = \int_a^b f(x)\overline{g(x)}\,dx$, matching the paper's first-slot-linear convention (equal to Mathlib's `⟪g, f⟫_ℂ`).
- An unguarded proof inequality in Section 4.2 (`‖e_n‖_{L²(a, b)} < e^{λ_n b}`) fails when `0 < λ_n < 1/2` on wide intervals, as refuted by `not_expVec_norm_lt_exp_small_lambda`; Lemma 4.1, Lemma 4.4, Theorem 4.1, and Corollary 4.1 hold unconditionally under the paper's stated hypotheses using `‖e_n‖_{L²(a, b)} ≤ √(b - a) e^{λ_n b}` (see `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Root export | `Papers/arxiv_2401_01132.lean` | Imports all five modules below |
| Sections 1–2: $L^2(a, b)$, `(1.1)`, $E_\Lambda$, $\mathcal{H}_\Lambda(a, b)$, Theorem A, rel. `(1.9)` | `Papers/arxiv_2401_01132/Defs.lean` | `paperInner`, `lkCondition`, `expVec`, `expClosedSpan`, `expClosedSpanVec`, `isExactFamily_expClosedSpanVec`, `expClosedSpan_ne_top`, `not_isCompleteFamily_expVec`, `dirichletL2Space`, `expClosedSpan_eq_dirichletL2Space`, `expSpanDist`, `luxemburgKorevaar_distBound`, `not_expVec_norm_lt_exp_small_lambda` |
| Section 3: Lemma 3.1 (I)–(II), Theorem 1.1, Remark 1.1 | `Papers/arxiv_2401_01132/HereditaryCompleteness.lean` | `expDualVec`, `expClosedSpanDualVec`, `existsUnique_biorthogonal_in_expClosedSpan`, `expDualVec_norm_le`, `fourierTypeDirichletRep`, `isHereditarilyComplete_expClosedSpanVec`, `mixedSpan_eq_expClosedSpan`, `remark_not_complete_hereditarilyComplete` |
| Subsection 4.1: Weight decay, Example 4.1, Operator $T$, Remark | `Papers/arxiv_2401_01132/SynthesisOperator.lean` | `tendsto_zero_of_norm_le_exp`, `exampleShiftSeq`, `dualCoeff_mul_seq_norm_le`, `synthesisOpTerm`, `synthesisOpPartial`, `synthesisOp`, `tendsto_synthesisOpPartial`, `hasSum_synthesisOp_apply`, `synthesisOp_norm_bound`, `synthesisOpFun`, `synthesisOpFun_analytic_and_uniform`, `synthesisOp_ae_eq_synthesisOpFun` |
| Subsections 4.1–4.2: Lemmas 4.1–4.3, Theorem 4.1, Corollary 4.1 | `Papers/arxiv_2401_01132/SpectralSynthesis.lean` | `synthesisOp_isCompactOperator`, `synthesisOp_expClosedSpanVec`, `adjoint_synthesisOp_expClosedSpanDualVec`, `ker_synthesisOp`, `eigenvalue_mem_range_synthesisOp`, `spectrum_synthesisOp`, `eigenspace_le_span_expClosedSpanVec`, `eigenspace_synthesisOp_eq_span`, `not_isStarNormal_synthesisOp`, `synthesisOp_admitsSpectralSynthesis`, `shiftOp`, `shiftOp_properties`, `shiftOp_eq_shift`, `witness_quadratic_shiftOp` |
| Subsections 4.1–4.2: Lemma 4.4 ($T^*$) | `Papers/arxiv_2401_01132/AdjointRepresentation.lean` | `expDualAnalyticFun`, `expDualAnalyticFun_isHalfPlaneDirichletSeries`, `adjointSeriesFun`, `adjointSeriesFun_isHalfPlaneDirichlet`, `hasSum_adjoint_series`, `inner_synthesisOp_eq_inner_adjoint`, `adjoint_ae_eq_adjointSeriesFun` |

## Upstream Mathematical Foundations

The formalization builds on Mathlib and shared textbook results in `PaperLib`:
- `PaperLib.Analysis.Fourier.LuxemburgKorevaar.{SincMultiplier,ZeroProduct,Distance,DirichletSpan}` (Luxemburg–Korevaar 1971 distance bound `(1.9)` and Theorem 8.2 half-plane Dirichlet series characterization)
- `PaperLib.Analysis.InnerProductSpace.{ExactSystem,SpectralSynthesis}` (exact families, Markushevich bases, hereditary completeness, and Markus's 1970 Theorem 4.1 on spectral synthesis for compact operators)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2401_01132'
```
