# Large Sum-Free Sets in Finite Vector Spaces I (`arXiv:2408.11232v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christian Reiher and Sofia Zotova, *Large sum-free sets in finite vector spaces I* (`arXiv:2408.11232v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized pillars.

## Source & Attribution

- **Title**: *Large sum-free sets in finite vector spaces I*
- **Author(s)**: Christian Reiher, Sofia Zotova
- **Copyright**: Copyright © 2024 Christian Reiher, Sofia Zotova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.11232 (`arXiv:2408.11232v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, claim, and theorem proved in `main.tex` (`arXiv:2408.11232v2`) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Main results (`MainTheorems.lean`)**:
  - **Theorem 1.4**: For any prime $p \ge 11$ with $p \equiv 2 \pmod{3}$ and $n \ge 1$, $\mathrm{sf}_1(\mathbb{F}_p^n) = \frac{p-2}{3}p^{n-1}$ (`ZMod.sumFreeHierarchyCard_one_fin_zmod`) and $\widetilde{\mathrm{SF}}_1(\mathbb{F}_p^n)$ consists precisely of all structured subsets of $\mathbb{F}_p^n$ (`Set.mem_extremalSumFreeHierarchy_one_fin_zmod_iff`).
  - **Theorem 1.5**: Under the same hypotheses, every sum-free subset $A \subseteq \mathbb{F}_p^n$ of size $|A| \ge \frac{1}{3}(p - 2)p^{n-1}$ is either isomorphic up to automorphisms to a subset of the middle-third cuboid $\bigl[\frac{p+1}{3}, \frac{2p-1}{3}\bigr] \times \mathbb{F}_p^{n-1}$ or structured (`Set.isAddAutSubiso_middleCuboid_or_isStructured`).
  - **Subsection 6.3**: Exact level-two sum-free invariants $\mathrm{sf}_2(\mathbb{F}_{11}) = 0$ (`ZMod.sumFreeHierarchyCard_two_fin_one_eleven`), $\mathrm{sf}_2(\mathbb{F}_p) = (p - 5)/3 = 2m - 2$ for prime $p = 6m - 1 \ge 17$ (`ZMod.sumFreeHierarchyCard_two_fin_one_of_seventeen_le`), and $\mathrm{sf}_2(\mathbb{F}_p^n) = \frac{p-2}{3}p^{n-1} - 1$ for prime $p = 6m - 1 \ge 11$ and $n \ge 2$ (`ZMod.sumFreeHierarchyCard_two_fin_zmod_of_two_le`).
- **Prerequisites proved under standard Lean axioms**: Vosper's inverse Cauchy–Davenport theorem (`PaperLib.Combinatorics.Additive.Vosper`) is proved directly via Dyson's $e$-transform and complement duality, alongside upstream Kneser's theorem (`PaperLib.Combinatorics.Additive.Kneser`) and the sumset pigeonhole lemma (`PaperLib.Combinatorics.Additive.MaximalSumFree`).
- **Literature context boundaries**: Expository background results quoted from other papers in Section 1 (Green–Ruzsa for general finite abelian groups, Davydov–Tombak, Lev, and Versteegen) and Subsections 6.1–6.2 ($p \in \{2, 3, 5\}$ and $p \equiv 1 \pmod{3}$) are historical remarks outside the paper's own proofs.

## Module Map

- **`PaperLib.Combinatorics.Additive.Vosper`** ([`PaperLib/Combinatorics/Additive/Vosper.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/Vosper.lean)): finite arithmetic progressions (`Set.IsArithProgWith`, `Finset.addArithProg`, `Finset.IsArithProgWith`), prime-field shift/interval characterizations, and Vosper's theorem (`ZMod.vosper`, `ZMod.vosper_set`, `ZMod.card_add_eq_iff_exists_isArithProgWith`) with witness and sharpness counterexamples.
- **`Papers.arxiv_2408_11232`** ([`Papers/arxiv_2408_11232.lean`](Papers/arxiv_2408_11232/)): root export module.
- **`HierarchyDefs`** ([`HierarchyDefs.lean`](Papers/arxiv_2408_11232/HierarchyDefs.lean)): automorphism isomorphism/sub-isomorphism (`Set.IsAddAutIso`, `Set.IsAddAutSubiso`), higher-order sum-free hierarchy (`sumFreeHierarchy`, `sumFreeHierarchyCard`, `extremalSumFreeHierarchy`), residue intervals and middle cuboids (`ZMod.iccSet`, `ZMod.middleCuboid`), structured sets (`ZMod.canonicalVeryStructured`, `Set.IsVeryStructured`, `Set.IsStructured`), cardinality, sum-freeness, and middle-cuboid non-covering.
- **`KneserConsequences`** ([`KneserConsequences.lean`](Papers/arxiv_2408_11232/KneserConsequences.lean)): codimension-one Kneser stability (Lemma 2.5) and difference-set covering/density bound (Lemma 2.6).
- **`FirstSteps`** ([`FirstSteps.lean`](Papers/arxiv_2408_11232/FirstSteps.lean)): classification of $\widetilde{\mathrm{SF}}_0(\mathbb{F}_p^n)$ (Lemma 3.1), non-covering of structured sets by $\widetilde{\mathrm{SF}}_0(\mathbb{F}_p^n)$ (Lemma 3.2), one-dimensional classification at cardinality $2m - 1$ (Lemma 3.3), and middle-third rigidity in $\mathrm{SF}_1(\mathbb{F}_p^n)$ (Lemma 3.4).
- **`FiberUniformity`** ([`FiberUniformity.lean`](Papers/arxiv_2408_11232/FiberUniformity.lean)): sorted coordinate-fiber enumeration, Kneser fiber-index inequalities (Claims 4.2–4.4), and $L^1$ fiber uniformity (Proposition 4.5).
- **`SparseSupport`** ([`SparseSupport.lean`](Papers/arxiv_2408_11232/SparseSupport.lean)): sparse coordinate-support rigidity (Proposition 4.1).
- **`TrigEleven`** ([`TrigEleven.lean`](Papers/arxiv_2408_11232/TrigEleven.lean)): rational bounds on $1 - \cos(2k\pi/11)$ and linear-programming estimates modulo $11$.
- **`ElevenCosineBound`** ([`ElevenCosineBound.lean`](Papers/arxiv_2408_11232/ElevenCosineBound.lean)): pairwise/triple fiber bounds (Claim 4.7) and the strict cosine slice bound for $p = 11$ (Proposition 4.6).
- **`SumFreeFourier`** ([`SumFreeFourier.lean`](Papers/arxiv_2408_11232/SumFreeFourier.lean)): discrete Fourier analysis of sum-free subsets (Lemma 5.1), character symmetry normalization on $\mathbb{F}_p^n$, and closing Fourier contradiction bounds for $p = 11$ and $p \ge 17$.
- **`MainTheorems`** ([`MainTheorems.lean`](Papers/arxiv_2408_11232/MainTheorems.lean)): Theorems 1.4 and 1.5, Subsection 6.3 $\mathrm{sf}_2$ evaluations, and concrete intended-domain witnesses in $\mathbb{F}_{11}^2$.

## Formalization Notes

Source: Christian Reiher and Sofia Zotova, *Large sum-free sets in finite vector spaces I*, `main.tex` (`arXiv:2408.11232v2`).
