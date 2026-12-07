# Set Convergences via bornology (`arXiv:2405.07705v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yogesh Agarwal and Varun Jindal, *Set Convergences via bornology* (`Set_Convergences_via_bornology_YV.tex`, submitted `2024-05-13`, `arXiv:2405.07705v1`).

## Source & Attribution

- **Title**: *Set Convergences via bornology*
- **Author(s)**: Yogesh Agarwal, Varun Jindal
- **Copyright**: Copyright © 2024 Yogesh Agarwal, Varun Jindal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07705 (`arXiv:2405.07705`); arXiv math.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled mathematical definitions, propositions, lemmas, theorems, corollaries, remarks, and counterexamples across Sections 2–6 of `Set_Convergences_via_bornology_YV.tex` (up to `\end{document}` at line 988; excluding commented-out draft Section 7 text at lines 815–986).
- **Source Statement Discrepancies & Repairs**: Two minor literal statement discrepancies in the source preprint—closedness of the literal `x > 0` branches in Example 4.2 and omission of the "proper" closed ball qualifier in Corollary 6.15 on bounded spaces—are formally disproved via standard-Lean-axioms counterexamples and proved in sharp repaired form in `MissCharacterization.lean` and `SpecialBornologies.lean` (see [Formalization Notes](#formalization-notes)).

## Module Map

All declarations lie strictly inside `namespace Papers.arxiv_2405_07705`:

| Module | Source Coverage (`Set_Convergences_via_bornology_YV.tex`) | Highlights |
| :--- | :--- | :--- |
| [`Papers/arxiv-2405.07705.lean`](Papers/arxiv_2405_07705/) | Root export | Re-exports all six leaf modules |
| [`Defs.lean`](Papers/arxiv_2405_07705/Defs.lean) | Sec. 2 (`L91–184`), Sec. 4 (`L245–257`) | `nonemptySets` bornology families, `Is{Lower,Upper,}BornConv` bridges to `Bornology.Is*FilterLim`, `funEnlargement`, `pos_sInf_sub_iff`, `IsUpperFunEnlargementMiss` |
| [`BasicRelations.lean`](Papers/arxiv_2405_07705/BasicRelations.lean) | Sec. 2 (`L96–181`), Sec. 3 (`L185–237`) | Almost-convexity of normed spaces, `lowerGapTopology` = `lowerVietoris`, Beer–Costantini–Levi thickening convergence, comparison chain (`upperDistTopology ≤ upperGapTopology` → `IsUpperFilterLim`), first-quadrant and `ℝ` counterexamples |
| [`MissCharacterization.lean`](Papers/arxiv_2405_07705/MissCharacterization.lean) | Sec. 4 (`L239–331`) | Variable-radius miss theorem (`tendsto_upperDistTopology_iff_isUpperFunEnlargementMiss`), Example 4.2 disproof & repair (`ex4_2_literal_not_isClosed`, `ex4_2_repaired`), bounded-enlargement dichotomy (`isBounded_or_eq_univ_funEnlargement`), Attouch–Wets & Wijsman specializations |
| [`GapCoincidence.lean`](Papers/arxiv_2405_07705/GapCoincidence.lean) | Sec. 5 (`L332–497`) | Closure sufficiency & `ℝ` converse counterexample, `BornFiniteThickening` / `BornStrictSubcover` directed posets, full `List.TFAE` coincidence theorem (`tfae_upperDistTopology_eq_upperGapTopology`), lower-semicontinuity universal properties, `horizRayBornology` separating example |
| [`BornologicalCoincidence.lean`](Papers/arxiv_2405_07705/BornologicalCoincidence.lean) | Sec. 6 (`L508–691`) | Miss characterization of `Bornology.IsUpperFilterLim`, Example 6.2, `IsEnlargementStable` topologicality (Kelley diagonal `List.TFAE`), full coincidence theorem (`upperDistTopology_eq_isUpperFilterLim_iff`), unbounded corollaries, `Ex68Space` prime-power counterexample, almost-convex equivalence, Beer–Levi sufficiency & `ex610Bornology` example |
| [`SpecialBornologies.lean`](Papers/arxiv_2405_07705/SpecialBornologies.lean) | Rem. 5.8 (`L478–486`), Sec. 6 (`L707–810`) | Attouch–Wets & Hausdorff specializations (Cor. 6.11), `upperDistTopology` = `upperWijsman` below `Bornology.totallyBounded` (Lem. 6.12 & Rem. 5.8), proper closed-ball criterion (Prop. 6.13, Cors. 6.14–6.16), `s(X)^+ = ℱ(X)^+`, Cor. 6.15 `[0, 1]` disproof & sharp repair, joint non-vacuity witnesses |

## Formalization Notes

This note documents two minor statement discrepancies identified while formalizing compiled text in Yogesh Agarwal and Varun Jindal, *Set Convergences via bornology* (`Set_Convergences_via_bornology_YV.tex`, `arXiv:2405.07705v1`), together with formal counterexamples and sharp repairs proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Example 4.2 (`Set_Convergences_via_bornology_YV.tex:276–278`)

- **Literal source statement**: Defines $A_n = \{(x, 0) : x \le 0\} \cup \{(x, y) : y = 1 - x/n,\, x > 0\}$ and $A = \{(x, 0) : x \le 0\} \cup \{(x, y) : x > 0,\, y = 1\}$ in $(\mathbb{R}^2, d_e)$ and states $(A_n) \subseteq CL(\mathbb{R}^2)$ and $A \in CL(\mathbb{R}^2)$.
- **Discrepancy**: Because the second branch uses strict inequality $x > 0$, the limit point $(0, 1)$ lies in the closure of both $A$ and $A_n$ without belonging to either set, so neither $A$ nor any $A_n$ is closed.
- **Formal disproof & repair (`MissCharacterization.lean`)**:
  - Disproof: `Papers.arxiv_2405_07705.ex4_2_literal_A_not_isClosed`, `Papers.arxiv_2405_07705.ex4_2_literal_A_seq_not_isClosed`, and combined `Papers.arxiv_2405_07705.ex4_2_literal_not_isClosed`.
  - Sharp repair: replacing $x > 0$ with $x \ge 0$ gives genuine nonempty closed sets `Papers.arxiv_2405_07705.ex4_2_A` and `Papers.arxiv_2405_07705.ex4_2_A_seq` (also shifting $1/n$ to $1/(n + 1)$ for $n : \mathbb{N}$), for which `Papers.arxiv_2405_07705.ex4_2_repaired` proves non-hereditariness of `ex4_2_family`, the miss property `ex4_2_isUpperFunEnlargementMiss`, and failure of $\tau_{\mathcal{S}, d}^+$-convergence `ex4_2_not_tendsto_upperDistTopology`.

### 2. Corollary 6.15 (`Set_Convergences_via_bornology_YV.tex:770–776`, citing Prop. 22 of Beer–Naimpally–Rodríguez-López 2008)

- **Literal source statement**: For any metric space $(X, d)$, asserts equivalence between `(i)` $\mathcal{F}(X)^+$-convergence ensures $\tau_{W_d}^+$-convergence on $CL(X)$ and `(ii)` either each closed ball in $(X, d)$ is finite or $(X, d)$ is bounded.
- **Discrepancy**: On a bounded metric space whose *proper* closed balls are infinite, clause `(ii)` holds automatically while `(i)` fails. Concretely, on $X = [0, 1] \subseteq \mathbb{R}$ (`Set.Icc (0 : ℝ) 1`), the entire space is bounded, yet $A_n = \{1 / (n + 2)\}$ $\mathcal{F}(X)^+$-converges to $A = \{1\}$ (since any finite subset of $X$ omits $1 / (n + 2)$ for large $n$) whereas $d(0, A) - d(0, A_n) = 1 - 1 / (n + 2) \to 1$, so $(A_n)$ fails to $\tau_{W_d}^+$-converge to $A$.
- **Formal disproof & repair (`SpecialBornologies.lean`)**:
  - Disproof: `Papers.arxiv_2405_07705.cor6_15_literal_disproof` establishes that `(ii)` holds on `Set.Icc (0 : ℝ) 1` while `(i)` already fails for sequences (`ℕ → NonemptyCloseds (Set.Icc (0 : ℝ) 1)`).
  - Sharp repair: `Papers.arxiv_2405_07705.cor6_15_iff_proper_closedBall_finite` (and equality form `cor6_15_eq_iff_proper_closedBall_finite`) proves that `(i)` holds for arbitrary metric spaces $(X, d)$ if and only if every *proper* closed ball `Metric.closedBall x r ≠ Set.univ` is finite. When $(X, d)$ is unbounded, every closed ball is proper, recovering the literal second clause via `Papers.arxiv_2405_07705.cor6_15_of_unbounded`.
