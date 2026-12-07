# Tense logics based on posets (`arXiv:2406.20034`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Tense logics based on posets* by Ivan Chajda, Helmut Länger, Antonio Ledda, Jan Paseka, and Gandolfo Vergottini (`arXiv:2406.20034`).

## Formalization Notes

### 1. Extended Time Frame Evaluation in Theorem 5.5 (Section 5)

- **Source location**: Section 5, Theorem 5.5 and its proof (`arXiv:2406.20034v1`).
- **Statement in source**: For an MLUB-complete bounded poset $\mathbf{A}$, a time set $T$, arbitrary tense operators $P, F, H, G$, and the extended frame $(\bar{T}, \bar{R})$ with extensions $\bar{B}$ and $\hat{B}$, Theorem 5.5 asserts that
  $$\bar{P}(\bar{B})\vert_T = P(B), \quad \bar{F}(\bar{B})\vert_T = F(B), \quad \bar{H}(\hat{B})\vert_T = H(B), \quad \bar{G}(\hat{B})\vert_T = G(B).$$
- **Note**: In the proof of Theorem 5.5, the step
  $$U\big(\operatorname{Max} L(P(B)(s))\big) \cap U\Big(\bigcup \{B(t) \mid t \mathrel{R^*} s\}\Big) = U\Big(\bigcup \{B(t) \mid t \mathrel{R^*} s\}\Big)$$
  uses the assumption $U(\operatorname{Max} L(S)) = U(S)$, which does not hold in general for arbitrary subsets $S$ of a non-lattice poset when $L(S)$ has no greatest element (for example, when $S$ consists of two incomparable elements whose lower bounds have a single maximal element strictly below both). In general, since $U(\operatorname{Max} L(S)) = U(L(S))$ in any MLUB-complete poset and $P(B)(s) \subseteq U(\{B(t) \mid t \mathrel{R^*} s\})$, one obtains
  $$\bar{P}(\bar{B})(s) = \operatorname{Min} U(L(P(B)(s)))$$
  for every $s \in T$, and symmetrically
  $$\bar{F}(\bar{B})(s) = \operatorname{Min} U(L(F(B)(s))), \quad \bar{H}(\hat{B})(s) = \operatorname{Max} L(U(H(B)(s))), \quad \bar{G}(\hat{B})(s) = \operatorname{Max} L(U(G(B)(s))).$$
- **Formalized counterexample**: `Papers.arxiv_2406_20034.counterexample_othercons` in [`NineElementPoset.lean`](Papers/arxiv_2406_20034/NineElementPoset.lean) instantiates $\mathbf{A}$ as the 9-element bounded MLUB-complete poset of Figure 1 (Example 3.14), $T = \{\star\}$, $B_0 = \{\star \mapsto 0\}$, and $P_{\mathrm{op}}(B_0)(\star) = \{e, g\}$. There $L(\{e, g\}) = \{0, b\}$, so $\operatorname{Max} L(\{e, g\}) = \{b\}$ and $\operatorname{Min} U(L(\{e, g\})) = \{b\} \neq \{e, g\}$, yielding $\bar{P}(\bar{B}_0)(\star) = \{b\} \neq P_{\mathrm{op}}(B_0)(\star)$.
- **Amended formalization**: In [`MacNeilleAndFrames.lean`](Papers/arxiv_2406_20034/MacNeilleAndFrames.lean), `extTenseP_eval`, `extTenseF_eval`, `extTenseH_eval`, and `extTenseG_eval` establish the exact unconditional formulas above, and `extFrame_tense_eq` proves the sharp equality on $T$ under the closure conditions $P(B)(s) = \operatorname{Min} U(L(P(B)(s)))$, $F(B)(s) = \operatorname{Min} U(L(F(B)(s)))$, $H(B)(s) = \operatorname{Max} L(U(H(B)(s)))$, and $G(B)(s) = \operatorname{Max} L(U(G(B)(s)))$ (which hold automatically whenever the operator values are singletons or already polar-closed).

## Source & Attribution

- **Title**: *Tense logics based on posets*
- **Author(s)**: Ivan Chajda, Helmut Länger, Antonio Ledda, Jan Paseka, Gandolfo Vergottini
- **Copyright**: Copyright © 2024 Ivan Chajda, Helmut Länger, Antonio Ledda, Jan Paseka, Gandolfo Vergottini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.20034 (`arXiv:2406.20034v1`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, examples, lemmas, propositions, theorems, and corollaries in Sections 2–7 of `arXiv:2406.20034` are formalized in `namespace Papers.arxiv_2406_20034` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

Where a literal theorem statement in Section 5 (Theorem 5.5) requires an additional polar-closure condition on non-lattice posets, both a counterexample on the paper's 9-element poset and the sharp amended theorem are formalized; see `## Formalization Notes`.

## Module Overview

| Paper Section | Lean Module | Key Formalized Contents |
| --- | --- | --- |
| Section 2 | [`Preliminaries.lean`](Papers/arxiv_2406_20034/Preliminaries.lean) | `IsMUBComplete`, `IsMLBComplete`, `IsMLUBComplete`, finite/ACC-DCC/complete-lattice criteria, polar extrema dualities (Lemma 2.3), arbitrary product closure (Lemma 2.4), Hoare/Smyth subset quasiorders (Definition 2.5, Lemma 2.6, Corollary 2.7), pointwise liftings, `AntitoneInvolution`, `PosetComplementation` |
| Section 3 | [`TenseOperators.lean`](Papers/arxiv_2406_20034/TenseOperators.lean) | `TimeFrame`, induced poset tense operators `tenseP`, `tenseF`, `tenseH`, `tenseG` (Definition 3.2), polar invariance (Lemma 3.3), dual/involution naturality (Theorem 3.4, Remark 3.5), `transform` $\varphi$ (Definition 3.6, Lemma 3.7), order and composition laws (Theorems 3.9–3.13), `IsDynamicPair`, `IsDynamicPoset`, `IsTenseGaloisConnection`, Galois characterization (Theorem 3.18, Remark 3.19), `induced_isDynamicPoset` (Theorem 3.20) |
| Section 3 (Example 3.14) & Section 5 | [`NineElementPoset.lean`](Papers/arxiv_2406_20034/NineElementPoset.lean) | 9-element bounded MLUB-complete non-lattice poset `NinePoset` (Fig. 1), all 30 evaluation table cells for $p, q, r$ on $(\{1,2,3\}, \le)$, `ninePoset_threeChain_isDynamicPoset`, and `counterexample_othercons` |
| Section 4 & Section 5 | [`MacNeilleAndFrames.lean`](Papers/arxiv_2406_20034/MacNeilleAndFrames.lean) | Complete-lattice operators `hatG`, `hatP`, `hatH`, `hatF` on `DedekindCut α`, Theorem 4.1, Corollary 4.2, induced preference relation `inducedRel` ($R^*$), Theorem 5.2, Corollary 5.3, Theorem 5.4, extended frame `ExtTime` / `extFrame`, unconditional evaluation `extTenseP_eval`–`extTenseG_eval`, amended Theorem 5.5 (`extFrame_tense_eq`) |
| Section 6 | [`UnsharpConnectives.lean`](Papers/arxiv_2406_20034/UnsharpConnectives.lean) | Unsharp connectives `unsharpMul` ($\odot$), `unsharpImp` ($\to$), `unsharpNeg` ($\neg$), subset and function extensions `setUnsharpMul`, `setUnsharpImp`, `funUnsharpMul`, `funUnsharpImp`, Lemma 6.2, Lemma 6.3, Theorem 6.4 |
| Section 7 | [`ResiduatedTense.lean`](Papers/arxiv_2406_20034/ResiduatedTense.lean) | `BoundedCommResiduatedPoset`, Lemma 7.2, Dedekind–MacNeille `CommResiduatedLattice (DedekindCut α)`, subset connectives `setBoxdot` ($\boxdot$) and `setRImp` ($\Rightarrow$) (Definition 7.3), Theorem 7.4, direct proof of Theorem 7.5 (`DR1`–`DR4`), and Theorem 7.6 (`DT1`–`DT4`) |
| Root Umbrella | [`../arxiv_2406_20034.lean`](Papers/arxiv_2406_20034/) | Publicly imports and re-exports all six modules |
