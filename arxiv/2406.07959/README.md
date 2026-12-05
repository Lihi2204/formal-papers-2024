# Multicriteria Adjustable Robustness (`arXiv:2406.07959v1`)

Lean 4 formalization of Elisabeth Halser, Elisabeth Finhold, Neele Leithäuser, Jan Schwientek, Katrin Teichert, and Karl-Heinz Küfer, *Multicriteria Adjustable Robustness* (`arXiv:2406.07959v1`).

## Source & Attribution

- **Title**: *Multicriteria Adjustable Robustness*
- **Author(s)**: Elisabeth Halser, Elisabeth Finhold, Neele Leithäuser, Jan Schwientek, Katrin Teichert, Karl-Heinz Küfer
- **Copyright**: Copyright © 2024 Elisabeth Halser, Elisabeth Finhold, Neele Leithäuser, Jan Schwientek, Katrin Teichert, Karl-Heinz Küfer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07959 (`arXiv:2406.07959v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, and geometric separation witnesses of Sections 2–4 of `arXiv:2406.07959v1` are formalized completely without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2406_07959` and exported through [`Papers/arxiv_2406_07959.lean`](Papers/arxiv_2406_07959/).

## Module Map

| Source Section (`paper.tex`) | Lean Module | Formalized Content |
| :--- | :--- | :--- |
| Section 2.1–2.3 ((MUO), (MRO), Definition 1, Definition 2, Definition 3, Definition 4, Remark 5, Remark 6) | [`MroEfficiency.lean`](Papers/arxiv_2406_07959/MroEfficiency.lean) | Robust feasible sets (`mroFeasibleSet`), point-based worst-case objective (`mroPointBasedObj`), all 11 MRO efficiency concepts of Definition 3 and their implication hierarchy, set-order preorders (Remark 5), and singleton scalar-minimum implications (Remark 6). |
| Section 3 ((MARO), Definition 7, Remark 8, Remark 9, Lemma 10) | [`MaroEfficiency.lean`](Papers/arxiv_2406_07959/MaroEfficiency.lean) | Wait-and-see Pareto fronts (`maroInnerFront`), all 5 MARO efficiency concepts of Definition 7, efficiency hierarchy and joint-MCO best-case sufficiency (Remark 8), singleton-uncertainty coherence and external-stability invariance (Remark 9), and singleton wait-and-see reductions to MRO (Lemma 10). |
| Section 3 ((SMARO), Figure 1, Figure 2) | [`SmaroAndFigures.lean`](Papers/arxiv_2406_07959/SmaroAndFigures.lean) | Three-stage set-optimization formulation `(SMARO)` (`smaroStage1`, `smaroStage2`, `smaroFront`, `IsSmaroEfficient`), continuous recourse visualization of Figure 1, Figure 2 separation witnesses between multi-scenario MARO-efficiency and `(SMARO)`, and source-discrepancy witnesses for Remark 9 and Lemma 10. |
| Section 4.1 (Definition 11, Remark 12, Definition 13, Remark 14, Theorem 15, Figure 3) | [`WeightedSumEfficiency.lean`](Papers/arxiv_2406_07959/WeightedSumEfficiency.lean) | Three-stage weighted-sum MARO objective `f_λ(x)`, optimal scenario/reaction sets, strict/non-strict/weak weighted-sum MARO-efficiency (Definition 11), scenario-wise guarantee bounds (Remark 12), objective-space images `im^f(λ)` and `im^f(Λ)` with Figure 3 disconnectedness and non-weak-nondominance witnesses (Remark 14), and strict multi-scenario MARO-efficiency under `≦^{λ,min}` (Theorem 15). |
| Section 4.2 (Definition 16, Theorem 17, Remark 18, Definition 19, Lemma 20, Theorem 21) | [`ConstraintEfficiency.lean`](Papers/arxiv_2406_07959/ConstraintEfficiency.lean) | Extended-real `ε`-constraint MARO objective `f_{ε,j}(x)`, strict, non-strict, and weak constraint MARO-efficiency (Definition 16), objective-index switching invariance (Theorem 17), guarded scenario-wise guarantee bounds (Remark 18), weak nondominance of `im_j^f(E)` (Lemma 20), and strict multi-scenario MARO-efficiency under `≦^l` (Theorem 21). |
| Section 4.3 (Definition 22, Definition 23, Remark 24, Definition 25, Lemma 26, Figure 4, Figure 5) | [`PointBased.lean`](Papers/arxiv_2406_07959/PointBased.lean) | Point-based min-max-min objective `f^{pb}(x)`, strict/non-strict/weak efficiency (Definition 22), ideal and anti-ideal sandwich bounds (Remark 24) with Figure 4 sharpness benchmarks, Figure 5 optimistic/incomparable/ambiguous front comparisons, and nondominance of `im^f_{pb}` (Lemma 26). |
| Section 4.4 (Table 1, Figure 6) | [`ComparisonFigures.lean`](Papers/arxiv_2406_07959/ComparisonFigures.lean) | Mutual independence between weighted-sum MARO-efficiency and constraint MARO-efficiency (Figure 6 left and right separation theorems). |

## Formalization Notes

The following discrepancies in `paper.tex` (`arXiv:2406.07959v1`) were identified during formalization and resolved with explicit counterexamples and repaired statements.

1. **Reversed argument order and failure of upper-type image replacement in the singleton-uncertainty display (Section 3, Remark 9, `paper.tex` lines 434–444)**
   - **Discrepancy**: For $\mathcal{U} = \{u\}$ and **all** concepts from Definition 7 (lines 400–416), Remark 9 states that replacing the inner Pareto front $\mathcal{Y}(\cdot, u)_E$ by the full wait-and-see image $\mathcal{Y}(\cdot, u)$ gives the equivalent condition $\nexists x' \in \mathcal{X} \setminus \{x\} : f(x, u, \mathcal{Y}(x, u)) \; [\leqq / <]^* \; f(x', u, \mathcal{Y}(x', u))$. This has two discrepancies: (a) the display reverses the order of $x$ and $x'$ relative to Definition 7, so strictly efficient decisions fail the reversed condition while dominated decisions satisfy it; (b) even after restoring the $(x', x)$ argument order, replacing $\mathcal{Y}(\cdot, u)_E$ by $\mathcal{Y}(\cdot, u)$ holds validly for the lower-type ($\leqq^l, <^l$) and nonnegative weighted scalar-minimum ($\leqq^{\lambda, \min}, <^{\lambda, \min}$) relations, but **fails in both directions** for the upper-type relations ($\leqq^u, <^u$).
   - **Counterexamples**: `Papers.arxiv_2406_07959.remark9_arg_order_counterexample` and `Papers.arxiv_2406_07959.remark9_upper_image_counterexample` in [`SmaroAndFigures.lean`](Papers/arxiv_2406_07959/SmaroAndFigures.lean).
   - **Repaired formalization**: `isStrictlyFlimsyMaroEfficient_lower_singleton_iff_image`, `isWeaklyFlimsyMaroEfficient_lower_singleton_iff_image`, `isStrictlyFlimsyMaroEfficient_scalarMin_singleton_iff_image`, and `isWeaklyFlimsyMaroEfficient_scalarMin_singleton_iff_image` in [`MaroEfficiency.lean`](Papers/arxiv_2406_07959/MaroEfficiency.lean).

2. **Unspecified implication direction for $[\leqq / <]^{\lambda, min}$ under singleton recourse (Section 3, Lemma 10, `paper.tex` lines 446–458)**
   - **Discrepancy**: When $\mathcal{Y}(x, u) = \{y(x, u)\}$ is a singleton and $\lambda \in \mathbb{R}^n_{\geq}$, Lemma 10 states that "only the implications hold but not the reverse directions" without specifying which direction holds. By Remark 6, $a \; [\leqq / <] \; b \implies \{a\} \; [\leqq / <]^{\lambda, min} \; \{b\}$, so the forward implication `MARO ⇒ MRO` holds while `MRO ⇒ MARO` fails (two Pareto-incomparable vectors can have strictly ordered $\lambda$-weighted sums).
   - **Counterexample**: `Papers.arxiv_2406_07959.lemma10_scalarMin_forward_counterexample` in [`SmaroAndFigures.lean`](Papers/arxiv_2406_07959/SmaroAndFigures.lean).
   - **Repaired formalization**: `IsStrictlyFlimsyMaroEfficient.isStrictlyFlimsyRobustEfficient`, `IsWeaklyFlimsyMaroEfficient.isWeaklyFlimsyRobustEfficient`, `IsStrictlyHighlyMaroEfficient.isStrictlyHighlyRobustEfficient`, `IsWeaklyHighlyMaroEfficient.isWeaklyHighlyRobustEfficient`, and `IsStrictlyMultiScenarioMaroEfficient.isStrictlyMultiScenarioEfficient` in [`MaroEfficiency.lean`](Papers/arxiv_2406_07959/MaroEfficiency.lean).

3. **Bracket alignment and quantifier domain in Definition 16 (Section 4.2, `paper.tex` lines 627–632)**
   - **Discrepancy**: Definition 16 writes `[strictly/-]` alongside $f_{\varepsilon, j}(x') \; [< / \leq] \; f_{\varepsilon, j}(x)$ ("there is no $x'$ with ...") without restricting $x'$ to $\mathcal{X} \setminus \{x\}$ on the strict branch and with the `[< / \leq]` bracket entries reversed relative to `[strictly/-]`. As confirmed in Theorem 17 (line 641) and Theorem 21 (line 696), strict constraint MARO-efficiency negates $\leq$ on $\mathcal{X} \setminus \{x\}$ whereas non-strict constraint MARO-efficiency negates $<$ on $\mathcal{X}$.
   - **Repaired formalization**: `IsStrictlyConstraintMaroEfficient` and `IsConstraintMaroEfficient` in [`ConstraintEfficiency.lean`](Papers/arxiv_2406_07959/ConstraintEfficiency.lean).

4. **Feasibility guard in the scenario-wise constraint bound and finiteness in $im_j^f(E)$ (Section 4.2, Remark 18, Definition 19, and Lemma 20, `paper.tex` lines 619–685)**
   - **Discrepancy**: Under the convention $\min \emptyset = +\infty$ (line 624), if $\varepsilon$ is infeasible for all $x' \in \mathcal{X}$ then $f_{\varepsilon, j} \equiv +\infty$, making every $x \in \mathcal{X}$ non-strictly constraint MARO-efficient (and strictly so on singletons) while violating the off-$j$ scenario bounds $f_i(x, u, y) \leq \varepsilon_i$, and placing $\min_x f_{\varepsilon, j}(x) = +\infty$ outside $\mathbb{R}$ in $im_j^f(E)$.
   - **Counterexamples**: `Papers.arxiv_2406_07959.remark18_infeasible_bound_counterexample` and `Papers.arxiv_2406_07959.maroConstraintImage_infeasible_toReal_counterexample` in [`ConstraintEfficiency.lean`](Papers/arxiv_2406_07959/ConstraintEfficiency.lean).
   - **Repaired formalization**: `IsConstraintMaroEfficient.exists_mem_le` and `IsStrictlyConstraintMaroEfficient.exists_mem_le` (guarded by $f_{\varepsilon, j}(x) \neq +\infty$, automatic under strict efficiency when $|\mathcal{X}| \geq 2$), `isWeaklyEfficient_of_mem_maroConstraintImageEReal`, and `isWeaklyEfficient_of_mem_maroConstraintImage` in [`ConstraintEfficiency.lean`](Papers/arxiv_2406_07959/ConstraintEfficiency.lean).

5. **Non-strict vs. strict vector inequality symbol in the ideal/anti-ideal estimate (Section 4.3, Remark 24, `paper.tex` lines 770–776)**
   - **Discrepancy**: Line 773 writes $f(x, \mathcal{U}, \mathcal{Y})_{I^{min}} \leq f^{pb}(x) \leq f(x, \mathcal{U}, \mathcal{Y})_{I^{max}}$, where $\leq$ denotes strict vector dominance ($y \neq y'$ and $y_i \leq y'_i$ for all $i$) in Definition 1. As Figure 4 itself demonstrates, equality with either bound can occur even for strictly point-based MARO-efficient decisions; the universal bound is componentwise non-strict inequality ($\leqq$).
   - **Counterexample**: `Papers.arxiv_2406_07959.exists_isStrictlyPointBasedMaroEfficient_eq_idealPoint_and_antiIdealPoint` in [`PointBased.lean`](Papers/arxiv_2406_07959/PointBased.lean).
   - **Repaired formalization**: `idealPoint_maroJointImage_le_and_le_antiIdealPoint` and `idealPoint_maroJointImage_le_and_le_antiIdealPoint_of_isCompact` in [`PointBased.lean`](Papers/arxiv_2406_07959/PointBased.lean).
