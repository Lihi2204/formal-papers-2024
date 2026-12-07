# `arxiv-2402.05511` — Topological Closure of Formal Power Series Ideals and Application to Topological Rewriting Theory

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, standard Lean axioms) of:

> Cyrille Chenavier, Thomas Cluzeau, and Adya Musson-Leymarie, *Topological closure of formal powers series ideals and application to topological rewriting theory*, *Journal of Symbolic Computation* (DOI `10.1016/j.jsc.2024.102416`), `arXiv:2402.05511` (staged source: `source.tex`; no version-manifest file is present in the staged source directory).

## Formalization Notes

Source file: `source.tex` (Cyrille Chenavier, Thomas Cluzeau, and Adya Musson-Leymarie, *Topological closure of formal powers series ideals and application to topological rewriting theory*, *J. Symbolic Comput.* (DOI `10.1016/j.jsc.2024.102416`), `arXiv:2402.05511`; the staged source directory contains `source.tex`, `source.bbl`, and `NOTICE` with no version-manifest JSON).

---

### Note 1: Strict Inequality and Missing Non-Cancellation Guard in the Additive Leading-Monomial Property (Section 2.2)

1. **Source location and verbatim quote (`source.tex`, Subsection 2.2, lines 347–348)**:
   > `\forall f, g\in\KXX\setminus\{0\}\com\lm(f+g)\opord \max_{\opord}\{\lm(f),\lm(g)\}`

2. **Mathematical explanation of the discrepancy**:
   - **Non-strict inequality**: Under the opposite order $<_{\mathrm{op}}$ (where $m_1 <_{\mathrm{op}} m_2$ means $m_2 < m_1$ in the monomial order $<$), whenever two nonzero series $f, g \in \KXX \setminus \{0\}$ have distinct leading monomials—or equal leading monomials whose leading coefficients do not cancel—the leading monomial of $f + g$ equals $\max_{<_{\mathrm{op}}}\{\lm(f), \lm(g)\}$, not strictly smaller. For instance, in $\mathbb{Q}[[x_1, x_2]]$ under the graded lexicographic order (`MonomialOrder.degLex`), taking $f = 1$ ($\lm(f) = 1$) and $g = x_1$ ($\lm(g) = x_1$) gives $x_1 <_{\mathrm{op}} 1$ and $\lm(1 + x_1) = 1 = \max_{<_{\mathrm{op}}}\{\lm(f), \lm(g)\}$.
   - **Cancellation ($f + g = 0$)**: Subsection 2.2 defines $\lm(h)$ only for nonzero series $h \in \KXX \setminus \{0\}$. Taking $f = 1$ and $g = -1$ satisfies $f, g \in \KXX \setminus \{0\}$ while $f + g = 0$, leaving $\lm(f + g)$ undefined (and likewise falsifying the strict inequality under totalization $\lm(0) = 1$).
   - **Intended formulation**: The sharp inequality is the non-strict bound $\lm(f + g) \le_{\mathrm{op}} \max_{<_{\mathrm{op}}}\{\lm(f), \lm(g)\}$ under the additional hypothesis $f + g \neq 0$, which is in fact how the authors apply this property in Lemma 3.1.3 (`\label{lem:m_k-decreasing}`, line 521).

3. **Compiling Lean counterexamples (`Papers/arxiv_2402_05511/StandardBasis.lean`)**:
   - `MvPowerSeries.erratum_strict_lt_counterexample`: exhibits $f = 1$ and $g = X_0$ in `MvPowerSeries (Fin 2) ℚ` under `MonomialOrder.degLex` satisfying $f \neq 0$, $g \neq 0$, and $f + g \neq 0$, while giving a counterexample to `min (degLex.toSyn (lm f)) (degLex.toSyn (lm g)) < degLex.toSyn (lm (f + g))`.
   - `MvPowerSeries.erratum_cancellation_counterexample`: exhibits $f = 1$ and $g = -1$ in `MvPowerSeries (Fin 2) ℚ` satisfying $f \neq 0$, $g \neq 0$, and $f + g = 0$, giving a counterexample to the strict inequality under totalized `leadingMonomial`.

4. **Sharp amended statements (`Papers/arxiv_2402_05511/StandardBasis.lean`)**:
   - `MvPowerSeries.leadingMonomial_add_ge_min`: for arbitrary `[Semiring R]` and `[MonomialOrder σ]`, if `f + g ≠ 0`, then `min (m.toSyn (leadingMonomial m f)) (m.toSyn (leadingMonomial m g)) ≤ m.toSyn (leadingMonomial m (f + g))`.
   - `MvPowerSeries.leadingMonomial_add_eq_left_of_lt`: when `f ≠ 0` and `leadingMonomial m f ≺[m] leadingMonomial m g`, `leadingMonomial m (f + g) = leadingMonomial m f`.

## Source & Attribution

- **Title**: *Topological closure of formal power series ideals and application to topological rewriting theory*
- **Author(s)**: Cyrille Chenavier, Thomas Cluzeau, Adya Musson-Leymarie
- **Copyright**: Copyright © 2024 Cyrille Chenavier, Thomas Cluzeau, Adya Musson-Leymarie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.05511 (`arXiv:2402.05511v3`); DOI: https://doi.org/10.1016/j.jsc.2024.102416
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, propositions, lemmas, theorems, corollaries, remarks, and separating examples in Sections 1–4 of `source.tex` are proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no unproved external theorem assumptions. In particular:

- **Finite standard basis existence** (cited from Greuel–Pfister, Section 6.4) is proved constructively via Dickson's lemma / well-quasi-ordering (`MvPowerSeries.exists_finset_isStandardBasis`).
- **Topological confluence vs. standard bases** (cited from Chenavier 2020, Theorem 4.1.3) is proved in full for degree-compatible monomial orders (`MvPowerSeries.isStandardBasis_iff_isTauConfluent`).
- **Constructive ideal closedness** (Theorem 3.1.6) is proved directly via the standard-basis division sequence and limit coefficients (`MvPowerSeries.isClosed_ideal_constructive`), alongside an independent Zariski-ring Krull intersection proof (`MvPowerSeries.isClosed_ideal`).

One minor statement discrepancy in Section 2.2 (lines 347–348) is documented and repaired with explicit counterexamples in `## Formalization Notes`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2402_05511.lean](Papers/arxiv_2402_05511/) | Pure re-export umbrella for all six leaf modules. |
| [AdicMetric.lean](Papers/arxiv_2402_05511/AdicMetric.lean) | `(X_i)`-adic ultrametric `MvPowerSeries.adicDist`, scoped `WithAdicMetric` `MetricSpace`/`IsUltrametricDist`/`IsTopologicalRing`/`CompleteSpace` instances, `idealOfVars`-adic topology bridge, `MvPolynomial` Cauchy completion `completionEquivMvPowerSeries`, and Krull-intersection ideal closedness `isClosed_ideal`. |
| [StandardBasis.lean](Papers/arxiv_2402_05511/StandardBasis.lean) | Opposite-order leading monomials `leadingMonomial`, `leadingCoeff`, `remainder`, operational laws, degree-compatible valuation/distance bridges, `IsStandardBasis`, Dickson existence `exists_finset_isStandardBasis`, concrete benchmarks, and Section 2.2 formalization note counterexamples. |
| [IdealClosure.lean](Papers/arxiv_2402_05511/IdealClosure.lean) | Leading-monomial equality `leadingMonomialSet_closure_eq_of_isDegreeCompatible`, arbitrary-order remark, coherent recursive division sequence `divisionCoeff`/`divisionResidual`, strict residual descent, Cauchy convergence, `limitCoeff`, and constructive cofactor closedness. |
| [NoncommutativeCounterexample.lean](Papers/arxiv_2402_05511/NoncommutativeCounterexample.lean) | Word-length valuation and ultrametric `TauCeti.WordSeries.adicDist`, `FreeAlgebra` completion `completionRingEquiv`, Gerritzen series `gerritzenSeries` and ideal `gerritzenIdeal`, closure membership vs. non-membership `not_isClosed_gerritzenIdeal`, and commutative contrast `commGerritzenSeries_mem_ideal_span_X_one`. |
| [TopologicalRewriting.lean](Papers/arxiv_2402_05511/TopologicalRewriting.lean) | Topological rewriting closure `Relation.TopClosure`, `Relation.IsTauConfluent`, `Relation.IsInfinitaryConfluent`, implications from confluence/infinitary confluence, $T_1$ normal-form uniqueness, cyclic dyadic counterexample, and acyclic $\mathbb{N}_\infty \times \mathbb{N}_\infty$ counterexample. |
| [PowerSeriesRewriting.lean](Papers/arxiv_2402_05511/PowerSeriesRewriting.lean) | Rewriting relation `MvPowerSeries.rewriteStep`, one-step ideal-shift joinability, ideal membership under `TopClosure`, simultaneous reduction `simulFst`/`simulSnd`, characterization of standard bases (`[Chenavier20, Theorem 4.1.3]`), equivalence of $\tau_\delta$-confluence and infinitary confluence (`\label{thm:top_confluence_implies_inf_confluence}` & Corollary 4.2.4), and Example 4.2.1. |

## Source Correspondence Table

| Source item (`source.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 2.1, metric `\label{equ:delta}` (`lines 308–316`) | `MvPowerSeries.adicDist`, `MvPowerSeries.WithAdicMetric.instMetricSpace`, `MvPowerSeries.WithAdicMetric.instCompleteSpace`, `MvPowerSeries.completionEquivMvPowerSeries`, `MvPowerSeries.adicAbstractCompletion`, `MvPowerSeries.isAdic_idealOfVars` | Ultrametric on `MvPowerSeries σ R`, `idealOfVars`-adic equivalence, and Cauchy completion of `MvPolynomial σ R`. |
| Section 2.2, `\lm`, `\lc`, `\rem`, laws (`lines 327–351`) | `MvPowerSeries.leadingMonomial`, `MvPowerSeries.leadingCoeff`, `MvPowerSeries.remainder`, `MvPowerSeries.leadingMonomial_lt_leadingMonomial_remainder`, `MvPowerSeries.leadingMonomial_monomial_one_mul`, `MvPowerSeries.leadingMonomial_add_ge_min`, `MvPowerSeries.leadingMonomial_smul`, `MvPowerSeries.erratum_strict_lt_counterexample`, `MvPowerSeries.erratum_cancellation_counterexample` | Additive rule repaired to non-strict inequality assuming `f + g ≠ 0` (`## Formalization Notes`). |
| Section 2.2, standard basis & existence (`lines 354–362`) | `MvPowerSeries.IsStandardBasis`, `MvPowerSeries.exists_finset_isStandardBasis` | Finite standard basis existence proved via Dickson's lemma (`WellQuasiOrderedLE`). |
| Section 3.1, `\label{prop:LM-I-equals-LM-I-bar}` & Remark (`lines 403–430`) | `MvPowerSeries.leadingMonomial_mem_of_mem_closure`, `MvPowerSeries.leadingMonomialSet_closure_eq_of_isDegreeCompatible`, `MvPowerSeries.leadingMonomialSet_closure_ideal_eq` | Leading monomial equality for degree-compatible orders, extended to arbitrary orders via closedness. |
| Section 3.1, division & `\label{lem:m_k-decreasing}` (`lines 440–536`) | `MvPowerSeries.divisionStepState`, `MvPowerSeries.divisionCoeff`, `MvPowerSeries.divisionResidual`, `MvPowerSeries.divisionDivisor`, `MvPowerSeries.divisionQuotient`, `MvPowerSeries.leadingMonomial_divisionResidual_lt` | Coherent recursive division state and strict `<_op` descent of residual leading monomials. |
| Section 3.1, `\label{prop:cauchy-sequences}` & limit coeffs (`lines 539–669`) | `MvPowerSeries.strictMono_divisionQuotient_of_divisor_eq`, `MvPowerSeries.WithAdicMetric.cauchySeq_divisionCoeff`, `MvPowerSeries.limitCoeff`, `MvPowerSeries.WithAdicMetric.tendsto_divisionCoeff` | Strictly monotone quotient monomials per generator and Cauchy convergence of cofactors. |
| Section 3.1, `\label{thm:any-ideal-is-closed}` (`lines 674–709`) | `MvPowerSeries.eq_sum_limitCoeff_of_mem_closure`, `MvPowerSeries.mem_of_mem_closure_of_isStandardBasis`, `MvPowerSeries.isClosed_ideal_constructive`, `MvPowerSeries.ideal_eq_span_of_isStandardBasis`, `MvPowerSeries.witness_idealClosure_fin2` | Constructive cofactor representation `f = ∑ s ∈ G, limitCoeff s * s` and ideal closedness. |
| Section 3.2, non-commutative completion (`lines 727–732`) | `TauCeti.WordSeries.val`, `TauCeti.WordSeries.adicDist`, `TauCeti.WordSeries.AdicMetric.instMetricSpace`, `TauCeti.WordSeries.AdicMetric.instCompleteSpace`, `TauCeti.WordSeries.AdicMetric.completionRingEquiv` | Complete ultrametric topological ring on `WordSeries ι R` and completion of `FreeAlgebra R ι`. |
| Section 3.2, Gerritzen counterexample & contrast (`lines 735–748`) | `TauCeti.WordSeries.gerritzenSeries`, `TauCeti.WordSeries.gerritzenIdeal`, `TauCeti.WordSeries.AdicMetric.gerritzenSeries_mem_closure`, `TauCeti.WordSeries.gerritzenSeries_not_mem_twoSidedIdeal`, `TauCeti.WordSeries.AdicMetric.not_isClosed_gerritzenIdeal`, `MvPowerSeries.commGerritzenSeries_eq_mul_X_one`, `MvPowerSeries.commGerritzenSeries_mem_ideal_span_X_one` | $\sum x^n y x^n \in \overline{(y)} \setminus (y)$ in $\mathbb{K}\langle\langle x, y \rangle\rangle$ vs. $\sum x^{2n} y \in (y)$ in $\mathbb{K}[[x, y]]$. |
| Section 4.1, topological rewriting & `\label{rmk:NF}` (`lines 801–864`) | `Relation.TopClosure`, `Relation.topClosure_iff_nhds`, `Relation.IsTauConfluent`, `Relation.IsInfinitaryConfluent`, `Relation.IsConfluent.isTauConfluent`, `Relation.IsInfinitaryConfluent.isTauConfluent`, `t1Space_iff_iInter_nhds_eq`, `Relation.topClosure_isNormalForm_iff_eq`, `Relation.eq_of_isNormalForm_of_topClosure_of_t1Space` | Topological vs. infinitary confluence and uniqueness of normal forms in $T_1$ spaces. |
| Section 4.1, `\label{ex:cyclic}` (`lines 872–900`) | `TopologicalRewritingExamples.cyclicRel`, `TopologicalRewritingExamples.isTauConfluent_cyclicRel`, `TopologicalRewritingExamples.not_isInfinitaryConfluent_cyclicRel` | Cyclic dyadic rewriting system on `[0, 2]`: confluent and $\tau$-confluent, not infinitary confluent. |
| Section 4.1, `\label{ex:Nbar}` (`lines 911–944`) | `TopologicalRewritingExamples.enatProdRel`, `TopologicalRewritingExamples.no_cycle_enatProdRel`, `TopologicalRewritingExamples.isTauConfluent_enatProdRel`, `TopologicalRewritingExamples.not_isInfinitaryConfluent_enatProdRel` | Acyclic grid system on $\mathbb{N}_\infty \times \mathbb{N}_\infty$: confluent and $\tau$-confluent, not infinitary confluent. |
| Section 4.2, rewriting & standard-basis criterion (`lines 960–979`) | `MvPowerSeries.rewriteStep`, `MvPowerSeries.rewriteStep_iff_exists_divisor`, `MvPowerSeries.isTauConfluent_of_isStandardBasis`, `MvPowerSeries.isStandardBasis_of_isTauConfluent`, `MvPowerSeries.isStandardBasis_iff_isTauConfluent` | Power-series rewriting relation and full proof of `[Chenavier20, Theorem 4.1.3]`. |
| Section 4.2, `\label{equ:inf_conf_does_not_imply_conf}` (`lines 983–1002`) | `MvPowerSeries.ex421Set`, `MvPowerSeries.isStandardBasis_ex421`, `MvPowerSeries.isTauConfluent_ex421`, `MvPowerSeries.isInfinitaryConfluent_ex421`, `MvPowerSeries.topClosure_X_one_zero_ex421`, `MvPowerSeries.topClosure_X_zero_zero_ex421`, `MvPowerSeries.not_isConfluent_ex421` | `G = {z - y, z - x, y - y^2, x - x^2}` in $\mathbb{K}[[x, y, z]]$: $\tau_\delta$- and infinitary confluent, not confluent. |
| Section 4.2, `\label{prop:f-h-in-I-bar}` (`lines 1017–1043`) | `MvPowerSeries.sub_mem_ideal_of_rewriteStep`, `MvPowerSeries.sub_mem_ideal_of_reflTransGen`, `MvPowerSeries.sub_mem_ideal_of_topClosure` | $f \topRew g \implies f - g \in I(G)$. |
| Section 4.2, `\label{thm:top_confluence_implies_inf_confluence}` & Corollary 4.2.4 (`lines 1049–1191`) | `MvPowerSeries.simulStepState`, `MvPowerSeries.simulFst`, `MvPowerSeries.simulSnd`, `MvPowerSeries.simul_exists_common_topClosure`, `MvPowerSeries.isInfinitaryConfluent_of_isTauConfluent`, `MvPowerSeries.isTauConfluent_iff_isInfinitaryConfluent`, `MvPowerSeries.isStandardBasis_iff_isInfinitaryConfluent` | Equivalence of $\tau_\delta$-confluence, infinitary confluence, and standard bases for degree-compatible orders. |
