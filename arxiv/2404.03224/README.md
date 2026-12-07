# Diagrammatic Negative Information

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 4.1, Figure 12 caption (`example.tex:395`)**:
   - **Note**: The caption of Figure 12 describes forming a `2`-valued norphism composition from the `ℝ`-valued inexact composition of Figure 11 by postcomposing with *"the monotonic non-decreasing morphism $\leq -\mu$"*. However, the indicator predicate $x \mapsto (x \le -\mu)$ on $(\mathbb{R}, \le)$ into $(\mathbf{2}, 0 < 1)$ is antitone (monotonic non-increasing), not monotonic non-decreasing, and postcomposing the negated-length inequality $-L(f) - L(g) \le -L(f; g)$ with $(\le -\mu)$ reverses the implication and fails right equivariance for the shifted threshold $\mu \mapsto \mu - L(g)$. By contrast, the immediately preceding body text (`example.tex:392`) gives the intended direction $(-L) ; (\ge -\mu) : \mathbf{C}(a, c) \to 2$.
   - **Formalized counterexamples**:
     - `Papers.arxiv_2404_03224.not_monotone_leNegThreshold` (`Papers/arxiv-2404.03224/TriangleInequality.lean`) proves that for every $\mu \in \mathbb{R}$, the map $x \mapsto \mathrm{decide}(x \le -\mu)$ is not monotone on $\mathbb{R}$ (it maps $-\mu$ to `true` and $-\mu + 1$ to `false`).
     - `Papers.arxiv_2404_03224.not_equiv_right_leNegThreshold` (`Papers/arxiv-2404.03224/TriangleInequality.lean`) proves that replacing $(\ge -\mu)$ with $(\le -\mu)$ violates right equivariance on the genuine multi-object Euclidean detour category `RealDetourCat` with subadditive length `realDetourLength` (taking $a = 0$, $b = 3$, $c = 1$, $f = 0 : a \to b$, $g = 0 : b \to c$, and $\mu = 5$: $-L(f) = -3 \le -(5 - 2) = -3$, yet $-L(f; g) = -1 \not\le -5$).
   - **Formalization**: Using the monotonic non-decreasing threshold morphism `geNegThreshold μ` ($x \mapsto \mathrm{decide}(-\mu \le x)$, matching `(-L) ; (≥ -μ)` in `example.tex:392`) — and its strict variant `gtNegThreshold μ` ($x \mapsto \mathrm{decide}(-\mu < x)$) — yields well-defined derived nategories `TriangleNategoryCat L` and `StrictTriangleNategoryCat L` satisfying both left and right equivariance (`orderHom_comp_inexactNegLenLeft_le`, `orderHom_comp_inexactNegLenRight_le`).

## Source & Attribution

- **Title**: *Diagrammatic Negative Information*
- **Author(s)**: Vincent Abbott, Gioele Zardini
- **Copyright**: Copyright © 2024 Vincent Abbott, Gioele Zardini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03224 (`arXiv:2404.03224v2`); arXiv math.CT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Top-level Lean module**: `Papers.arxiv_2404_03224` (`Papers/arxiv-2404.03224.lean`)

## Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical constructions and results in Sections 2–5 of `arXiv:2404.03224v2` (`example.tex`). No `megatheorem`s or open-conjecture hypotheses are used. All declarations in `Papers/arxiv-2404.03224/` live inside `namespace Papers.arxiv_2404_03224` and build directly on two reusable category-theory foundation modules added to `PaperLib`:

- `PaperLib.CategoryTheory.Enriched.LocallyPreordered` — locally preordered categories (`CategoryTheory.LocallyPreordered`), enriched covariant hom-functors into `Preord`, induced thin strict `2`-categories (`CategoryTheory.LocallyPreorderedBicat`), initial-adjoined preorder categories (`CategoryTheory.WithInitial`), and the strictly associative pointed smash-composition bifunctor (`CategoryTheory.LocallyPreordered.withInitialComp`).
- `PaperLib.CategoryTheory.Enriched.BooleanDistributor` — the quantale-enriched, compact closed category `Preord.Distributor` of Boolean distributors (monotone relations) between preorders, including complete-lattice hom-sets, the separating/coseparating unit `unitObj`, order-dual compact closure `dualObj`, curried transposition and sliding laws, rank-one outer products with canonical join decomposition, and the full and faithful embedding of `RelCat`.

Because the staged LaTeX archive omits the external figure image files (`diagrams/*.pdf`), every diagrammatic identity is formalized directly from the compiled LaTeX definitions, prose, and figure captions in `example.tex`. One sign-reversal discrepancy in the caption of Figure 12 is documented in `## Formalization Notes` with compiling counterexamples and the adjusted formulation matching the body text.

## Main Results

1. **Nategories and Hom-Functor String Diagrams (`Nategory.lean`)**:
   - Defines `Nategory` (Definition 1) with universe-polymorphic norphism types `Nom a b`, incompatibility maps `incompat : Nom a b → (a ⟶ b) → Bool`, left and right inexact compositions `norCompLeft` and `norCompRight`, and equivariance axioms `equiv_left` (`equiv-1`) and `equiv_right` (`equiv-2`), together with contrapositive compatibility and three-step propagation lemmas.
   - Formalizes the Yoneda bijection `coyonedaNatTransEquiv` and functor-wire sliding law `coyoneda_map_sliding` (Figures 1–2), represents curried norphisms as morphisms into `ULift.{v} Bool` in `Type v` with categorical factorizations of `exactNorCompLeft` and `exactNorCompRight` (Figure 3), characterizes equivariance as pointwise inequalities `≤` (Figure 4), and contrasts the canonical exact nategory `ExactPredCat C` with the strictly inexact `DisplacementCat` benchmark.

2. **Diagrammatic Preorders and Expansive Norphisms (`PreorderNorphism.lean`)**:
   - Models hom-set preorders via identifying-morphism factorizations in `WithInitial (a ⟶ b)` (Figures 5, 6, 8), lifts horizontal composition of inequalities through `LocallyPreordered.withInitialComp`, and connects it to horizontal `2`-morphism composition in `LocallyPreorderedBicat C` (Figure 7).
   - Characterizes `Bool` ordering as logical implication, defines expansive hom-set predicates (`IsExpansivePred`) and `ExpansiveNategory`, lifts exact compositions to `Preord.{v}` (`exactOrderNorCompLeft`, `exactOrderNorCompRight`), proves identifying-morphism factorizations for equivariance (Figure 9), and establishes combined equivariance–expansiveness pruning with a concrete benchmark on `ExactOrderPredCat Preord.{0}`.

3. **Triangle Inequality and Derived Nategories (`TriangleInequality.lean`)**:
   - Defines `SubadditiveLength C G` for ordered commutative additive groups `G`, rearranges `L(f ≫ g) ≤ L(f) + L(g)` over global elements `PUnit → (a ⟶ b)` into `WithInitial` transforms (Figure 10), derives negated-cost `G`-valued inexact compositions `inexactNegLenRight` and `inexactNegLenLeft` (Figure 11), and transports them along monotone maps `G →o Bool` (`geNegThreshold`, `gtNegThreshold`) to construct the derived nategories `TriangleNategoryCat L` and `StrictTriangleNategoryCat L` (Figure 12).
   - Instantiates the theory on the multi-object Euclidean detour category `RealDetourCat` over `ℝ` (witnessing strict triangle inequality and strict left/right inexactness) and provides counterexamples (`not_monotone_leNegThreshold`, `not_equiv_right_leNegThreshold`) for the reversed `≤ -μ` sign in the caption of Figure 12.

4. **Diagrammatic Co-designs, Internal Norphisms, and Resource Conservation (`CoDesign.lean`)**:
   - Constructs generic performance norphisms `perfNorphism ψ φ` via a separating object `s` (Figure 15) and proves morphism reconstruction `eq_of_perfNorphism_eq`.
   - Realizes the co-design category **DP** directly as `Preord.Distributor.{u}` (Figures 13–14), defines internal norphisms `dualObj P ⊗ Q ⟶ unitObj` with incompatibility `dpIncompat` (Figures 16–17), characterizes rank-one performance norphisms and `∨`-sums (`dpIncompat_eq_iSup_rankOneCovec`, `dpIncompatOrderEmbedding`, `mem_range_dpIncompatOrderEmbedding_iff`, Figure 18), and equips `Preord.Distributor.{u}` with a scoped exact `ExpansiveNategory` instance (Figure 19).
   - Formalizes transposed negation of resource pools (`negPool`), proves zero overlap `negPool φ ≫ φ = ⊥` and identity compatibility, constructs `resourceLimitationNor` and `conservationNor P`, proves `dpIncompat (conservationNor P) m = true ↔ ¬ (m ≤ 𝟙 P)` with loop-impossibility propagation (Figure 20), and verifies the full pipeline on `Preord.Distributor.of ℕ` (`codesign_conservation_benchmark`).

## Section-to-Module Mapping

| Paper Section | Informal Content | Lean Module(s) |
|:--- |:--- |:--- |
| Section 2.1 (Definition 1, `equiv-1`, `equiv-2`) | Nategories, incompatibility, inexact composition, equivariance | `Papers/arxiv-2404.03224/Nategory.lean` |
| Section 2.2 (Figures 1–4) | Functor string diagrams, Yoneda sliding, curried exact/inexact compositions | `Papers/arxiv-2404.03224/Nategory.lean` |
| Section 3 (Figures 5–8) | Preorders as transforms, `WithInitial`, locally preordered strict `2`-categories | `PaperLib/CategoryTheory/Enriched/LocallyPreordered.lean`, `Papers/arxiv-2404.03224/PreorderNorphism.lean` |
| Section 3.1 (Figure 9) | `Bool` order-implication, expansive predicates, `ExpansiveNategory` | `Papers/arxiv-2404.03224/PreorderNorphism.lean` |
| Section 4 & 4.1 (Figures 10–12) | Subadditive length, `G`-valued inexact composition, threshold nategories, `RealDetourCat` | `Papers/arxiv-2404.03224/TriangleInequality.lean` |
| Section 5 (Figures 13–20) | `DP` as Boolean distributors, performance norphisms, internal `ExpansiveNategory`, resource conservation | `PaperLib/CategoryTheory/Enriched/BooleanDistributor.lean`, `Papers/arxiv-2404.03224/CoDesign.lean` |
| Formalization Notes | Caption sign discrepancy in Figure 12, counterexamples, and adjusted formulation | `## Formalization Notes`, `Papers/arxiv-2404.03224/TriangleInequality.lean` |
