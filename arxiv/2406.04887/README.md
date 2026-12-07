# A Variable Version of the Quasi-Kernel Conjecture (`arXiv:2406.04887`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standard Lean axioms Lean 4 (`v4.36.0`, `module` system) formalization of Jiangdong Ai, Xiangzhou Liu, and
Fei Peng, *"A variable version of the quasi-kernel conjecture"*
(`v2.tex`).

## Source & Attribution

- **Title**: *A variable version of the quasi-kernel conjecture*
- **Author(s)**: Jiangdong Ai, Xiangzhou Liu, Fei Peng
- **Copyright**: Copyright © 2024 Jiangdong Ai, Xiangzhou Liu, Fei Peng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04887 (`arXiv:2406.04887v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

Open conjectures (`SmallQuasiKernelConjecture`, `LargeQuasiKernelConjecture`, and Conjecture Scheme 1.3 variants) and open questions (`EquivLargeSmallQuestion`, `SharpLargeKernelPerfectQuestion`, `LinearKernelPerfectNumberQuestion`) are formalized as canonical `Prop` predicates and passed as explicit hypotheses to conditional theorems.

## Module Layout

### Layer 3 — Reusable Infrastructure (`PaperLib/Combinatorics/Digraph/`)
- `QuasiKernel.lean` (+ `PaperLib/Combinatorics/Digraph/QuasiKernel`):
  `IsIndepSet`, `IsMaximalIndepSet`, set neighborhoods (`openInNeighborSet`, `closedInNeighborSet`, `openOutNeighborSet`, `closedOutNeighborSet`, `twoStepInNeighborSet`, `closedTwoStepInNeighborSet`) with `edist` characterizations, `IsSinkFree`, `IsSourceFree`, `nonSinkSourceSet`, `IsQuasiKernel`, `IsMinimalQuasiKernel`, `IsMinimalQuasiKernel.not_adj_openInNeighborSet_of_covered`, and Chvátal–Lovász (`IsLoopless.exists_isQuasiKernel`).
- `KernelPerfect.lean` (+ `PaperLib/Combinatorics/Digraph/KernelPerfect`):
  `IsKernelSet`, `IsKernelPerfect`, `IsKernelPerfectSet`, sink-insertion closure (`insert_no_outAdj`), Richardson's odd-dicycle theorem (`exists_isKernelSet_of_forall_isCycle_even`, `isKernelPerfect_of_forall_isCycle_even`), union of two independent sets (`isKernelPerfectSet_union_of_isIndepSet`), and the kernel-perfect quasi-kernel localization lemma (`IsLoopless.exists_isQuasiKernel_of_isKernelPerfectSet`, Lemma 3.1).
- `KernelPerfectNumber.lean` (+ `PaperLib/Combinatorics/Digraph/KernelPerfectNumber`):
  `IsIndepColoring`, `IndepColorable`, `indepChromaticNumber`, `IsKernelPerfectColoring`, `KernelPerfectColorable`, `kernelPerfectNumber`, hierarchy inequalities (`kp ≤ dchi ≤ chi` and `2 * kp ≤ chi + 1`), `weightedBlowup` stability, `cycThreeBlowup`, `blowupIntoCycThree` exact recurrence, and `iterCycThreeBlowup` exponential bounds.
- `QuasiKernelConjecture.lean` (+ `PaperLib/Combinatorics/Digraph/QuasiKernelConjecture`):
  `HasSmallQuasiKernel`, `HasSourceSmallQuasiKernel`, `HasLargeQuasiKernel`, `HasSharpLargeQuasiKernel`, canonical open conjecture `Prop`s (`SmallQuasiKernelConjectureAt`, `SmallQuasiKernelConjecture`, `SourceSmallQuasiKernelConjectureAt`, `SourceSmallQuasiKernelSinkFreeConjectureAt`, `LargeQuasiKernelConjectureAt`, `LargeQuasiKernelSinkFreeConjectureAt`, `LargeQuasiKernelConjecture`, `SharpLargeQuasiKernelConjectureAt`, `SharpLargeQuasiKernelSinkFreeConjectureAt`), unconditional `kp = 1` bounds (`IsKernelPerfect.hasSourceSmallQuasiKernel_one`, `IsKernelPerfect.hasLargeQuasiKernel_one`), and sharpness witnesses (`twoCycleFinTwo`, `fourCycleFinFour`, `cycTournamentFinThree`).

### Layer 4 — Paper Formalization (`Papers/arxiv_2406_04887/` + `Papers/arxiv_2406_04887.lean`, `namespace Papers.arxiv_2406_04887`)
- `Equivalences.lean`: Conjecture 1.1 boundary remarks (sink-free necessity and `1/2` sharpness via disjoint unions of `C₂` via `disjointUnionTwoCycle` and `C₄` via `disjointUnionFourCycle`); weighted-blowup reduction (`trimSourcesToSingleOut`, `hasSourceSmallQuasiKernel_of_weightedBlowup`); Proposition 1.4 implication cycle `I → IIsf → IIIsf → III → II`, equivalences `II ↔ III`, `IIsf ↔ IIIsf`, `II ↔ IIsf`, `III ↔ IIIsf`, `I → III`, and `III(α) → I(α / (1 + α))` (giving `2n/3` at `α = 1/2`); Question 1.5 (`EquivLargeSmallQuestion`) and object-level dichotomy `not_both_fail_hasSmall_and_hasLarge`.
- `SharpLarge.lean`: Proposition 1.6(a) equivalences `III ↔ IV`, `IIIsf ↔ IVsf`, `IV ↔ IVsf`, and Spiro's Question 7.9 at `α = 1/2`; sharpness of `IV(1/2)` via disjoint unions of Eulerian (balanced) tournaments (`disjointUnion`, `IsTournament.exists_closed_isEulerianTrail_of_isBalanced`, `regCycTournament`); Proposition 1.6(b) (`exists_isMaximalIndepSet_half_ncard_add_openInNeighborSet`, `exists_isIndepSet_half_ncard_add_openInNeighborSet`) and tightness on finite balanced tournaments.
- `KernelPerfectBound.lean`: Lemma 3.1 independent and acyclic specializations; Theorem 1.9 parts III, II, and I (`IsLoopless.quasiKernelBounds_of_kernelPerfectNumber`); Corollary 1.10 (`IsLoopless.quasiKernelBounds_of_chromaticNumber_le`, `IsLoopless.quasiKernelBounds_of_indepChromaticNumber_le_two_mul`, `IsLoopless.quasiKernelBounds_of_toSimpleGraphInclusive_chromaticNumber_le_two_mul`); Remark 1.11 (`kp ≤ 2` and `kp = 1`); Question 1.12 (`SharpLargeKernelPerfectQuestion`) and Question 1.13 (`LinearKernelPerfectNumberQuestion`); iterated `C₃`-blowup growth `Θ(n ^ (log(3/2)/log 3))`.

## Formalization Notes

- **`v2.tex` line 112 (prose typo on sinks vs. sources)**: Line 112 writes *"where sinks denote the vertices without in-neighbors. Sources and source-free digraphs are defined analogously, referring to the out-neighbors"*, inadvertently swapping `in-neighbors` and `out-neighbors` in prose. Every mathematical statement, example, and proof in `v2.tex` (lines 113, 186, 209, 211–213, 219, 238) and the cited literature uses the standard digraph convention (`Digraph.IsSink`: no out-neighbors; `Digraph.IsSource`: no in-neighbors), which is formalized throughout.
- **`v2.tex` line 212 (Proposition 1.4, `III → II` trimming)**: Deleting non-chosen outgoing arcs from `D.nonSinkSourceSet` produces `D.nonSinkSourceSet ⊆ (trimSourcesToSingleOut D f).nonSinkSourceSet` (equality can fail when an unchosen target becomes a source, witnessed by `exists_fin_three_trimSourcesToSingleOut_nonSinkSourceSet_ne`), and any quasi-kernel `Q₁` of the trimmed digraph shrinks to a quasi-kernel `Q ⊆ Q₁` of `D` by dropping sources in `Q₁` adjacent in `D` to `Q₁ ∩ D.nonSinkSourceSetᶜ`. `hasSourceSmallQuasiKernel_of_weightedBlowup` tracks the original `D.nonSinkSourceSet` cleanly.
- **`v2.tex` line 228 (Proposition 1.6(b))**: The source's informal proof sets `I = I' ∪ {v}` and writes `|N⁻(I)| = |N⁻(v)| + |N⁻_{D'}(I')|` and `|N⁺(I)| = |N⁺(v)| + |N⁺_{D'}(I')|`, which need not hold with equality when `I'` has arcs into `N⁻(v)` or out of `N⁺(v)` (e.g. `y → v → u, x → y` gives `I = {v, x}` with `|N⁻(I)| = 1 < 2 = |N⁺(I)|`). The statement of Proposition 1.6(b) itself is completely true and is proved directly by strong induction on `Nat.card V` via `D.inDegree v + ((D.induce U).openInNeighborSet I').ncard ≤ (D.openInNeighborSet I).ncard`.
- **`v2.tex` line 250 (Theorem 1.9(I), `N⁻(W) ∩ V'_0`)**: In Case 2 of Theorem 1.9(I), `N⁻(W) ∩ V'_0` denotes `{u ∈ V'_0 | ∃ w ∈ W, D.Adj u w}` (since `V'_0 ⊆ W` is independent, this equals `⋃ i ≠ 0, D.openInNeighborSet (V'_i) ∩ V'_0`).
