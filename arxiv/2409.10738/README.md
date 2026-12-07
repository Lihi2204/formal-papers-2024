# Formalization of *S-glued Sums of Lattices* (`arXiv:2409.10738v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Christian Herrmann's paper *S-Glued Sums of Lattices* (`Herr1973a-en.v3.tex`, `arXiv:2409.10738v3`, translated by Dale R. Worley from *S-verklebte Summen von Verbänden*, Math. Z. 130 (1973), 255–274), including all numbered sections (1–7), Translator's Notes 1–3, and the worked example from Section 4.

## Source & Attribution

- **Title**: *S-Glued sums of lattices*
- **Author(s)**: Christian Herrmann, Dale R. Worley
- **Copyright**: Copyright © 2024 Christian Herrmann, Dale R. Worley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.10738 (`arXiv:2409.10738v3`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- Every definition, lemma, proposition, theorem, corollary, figure counterexample, and example in `Herr1973a-en.v3.tex` is formally proved in Lean 4 under standard Lean axioms, with zero `sorry`s.
- Finite-length conditions are modeled via Mathlib's `FiniteDimensionalOrder` (equivalently `WellFoundedLT` and `WellFoundedGT` on modular lattices when bounded).
- Breadth is formalized via `Order.HasBreadthLE` (`PaperLib.Order.Semilattice.Breadth`), so Consequence 6.7 (`SkeletonDecomposition.breadth_tfae`) holds for all `n : ℕ` (including `n = 0`).
- **Consequence 6.8 (ii)**: Embeddability of an irreducible projective geometry of dimension `n` is stated via injective `LatticeHom` rather than `OrderEmbedding`, since `ModularM (Fin 3)` order-embeds into the `1`-distributive lattice `Fin 3 → Bool` (`SkeletonDecomposition.consequence6_8_orderEmbedding_counterexample`).

## Formalization Notes

All items below refer to compiled statements or proof steps in `Herr1973a-en.v3.tex` (`arXiv:2409.10738v3`) that are falsified under the paper's standing assumptions. Each is verified by an explicit Lean counterexample under all standing and local hypotheses and accompanied by the repaired formulation proved under standard Lean axioms.

1. **Theorem 2.1 (`Herr1973a-en.v3.tex:334`, `arXiv:2409.10738v3`) — Finite length of $S$-glued sums**:
   - *Compiled claim*: The $S$-glued sum $L$ of finite-length lattices $L_x$ ($x \in S$) over a finite-length lattice $S$ is itself of finite length.
   - *Counterexample*: When fiber lengths are unbounded across an infinite antichain of $S$ (for example, $S = M_{\mathbb{N}}$ with fibers $L_A \simeq M_{\mathbb{N}}$, $L_{\Omega} \simeq M_{\mathbb{N}}$, and chains $L_n$ of length $n + 2$ for $n \in \mathbb{N}$, as in Translator's Note 1, `fig:infinite-length-parts` / `fig:infinite-length-sum`, `Herr1973a-en.v3.tex:1696`), all standing hypotheses hold while the glued sum contains chains of every finite length (`Papers.arxiv_2409_10738.fig_infinite_length_counterexample`, `GluedSumProperties.lean`).
   - *Repairs*:
     - `Papers.arxiv_2409_10738.SGluedSystem.wellFoundedLT_total` and `wellFoundedGT_total` (`GluedSumProperties.lean`): DCC and ACC transfer unconditionally.
     - `Papers.arxiv_2409_10738.SGluedSystem.krullDim_total_le_of_uniform_bound` (`GluedSumProperties.lean`): if `Order.krullDim S ≤ l` and `∀ s, Order.krullDim (sys.carrier s) ≤ k`, then `Order.krullDim sys.Total ≤ k * (l + 1)` and `FiniteDimensionalOrder sys.Total`.
     - `Papers.arxiv_2409_10738.SGluedSystem.finiteDimensionalOrder_total_of_isUpperModularLattice`, `finiteDimensionalOrder_total_of_isLowerModularLattice`, and `finiteDimensionalOrder_total_of_isModularLattice` (`PropertyTransfer.lean`): semimodularity or modularity of all fibers forces `FiniteDimensionalOrder sys.Total`, confirming Translator's Note 1.

2. **Statement (12) (`Herr1973a-en.v3.tex:382`), Addendum 2.2 (`Herr1973a-en.v3.tex:342`), and Theorems 4.2–4.3 (`Herr1973a-en.v3.tex:845,960`, `arXiv:2409.10738v3`) — Weak vs. self-dual monotonicity**:
   - *Compiled claim*: Statement (12) asserts for $x \le y$ that $0_x < 0_y \iff x < y \land L_y \not\subseteq L_x$, and Addendum 2.2 / Theorems 4.2–4.3 state that weak monotonicity ($L_y \not\subseteq L_x$ for $x \prec y$, equivalently $\mathrm{im}\,\phi_{yx} \neq L_y$) suffices for $x \mapsto 0_x$ to be injective.
   - *Counterexamples*:
     - For Statement (12), Translator's Note 2 (`fig:overlap`, `Herr1973a-en.v3.tex:1756`, $S = \{1 < 2 < 3 < 4\}$, $L_1 = \{a < b\} \subsetneq \{a < b < c < d\} = L_2$) gives $1 < 2$ and $L_2 \not\subseteq L_1$ with $0_1 = a = 0_2$ (`Papers.arxiv_2409_10738.fig_overlap_bot_eq_counterexample`, `GluedSumProperties.lean`).
     - For Addendum 2.2, gluing $L_{\mathrm{false}} = \{0, 1\}$ and $L_{\mathrm{true}} = \{0, 1, 2\}$ over $S = \mathrm{Bool}$ gives a weakly monotone $S$-glued system ($L_{\mathrm{true}} \not\subseteq L_{\mathrm{false}}$) with $0_{\mathrm{false}} = 0 = 0_{\mathrm{true}}$, refuting injectivity of `botSupHom` under weak monotonicity alone (`Papers.arxiv_2409_10738.addendum_2_2_botSupHom_counterexample`, `GluedSumProperties.lean`).
   - *Repairs*:
     - `Papers.arxiv_2409_10738.SGluedSystem.botTotal_lt_iff` (`GluedSum.lean`): replaces `¬ sys.carrier y ⊆ sys.carrier x` with `¬ sys.carrier x ⊆ sys.carrier y`.
     - `Papers.arxiv_2409_10738.SGluedSystem.IsStronglyMonotone` (`Defs.lean`, Definition T.1), `botSupHom_injective` (`GluedSumProperties.lean`), and `SConnectedSystem.toSGluedSystem_isStronglyMonotone_iff` / `LocallySConnectedSystem.toSGluedSystem_isStronglyMonotone_iff` (`ConnectedSystem.lean`): require both `L_y ⊈ L_x` and `L_x ⊈ L_y`.

3. **Theorem 3.3 proof step (`Herr1973a-en.v3.tex:690`, `arXiv:2409.10738v3`) — Upper-semimodular reduction inequality**:
   - *Compiled claim in proof*: Theorem 3.3 itself holds (`Papers.arxiv_2409_10738.SGluedSystem.hasBreadthLe_total`), but its proof claims that if $U \simeq \mathbf{2}^m$ is a meet-subsemilattice with bottom $u$, atoms $a_0, \dots, a_{m-1}$, coatoms $b_0, \dots, b_{m-1}$, and $u \prec a < a_0$, then $a \not\le b_0$ and upper semimodularity force $a_0 \not\le a + b_0$ and yield a $\mathbf{2}^m$ meet-subsemilattice generated by $a + b_0, b_1, \dots, b_{m-1}$ in $[a, v]$.
   - *Counterexample & repaired proof*: In `Order.SevenSemimodular`, taking $U = \{\bot, u, w, \top\} \simeq \mathbf{2}^2$ and $\bot \prec a < u = a_0$ gives $a \not\le b_0$ yet $a \sqcup b_0 = \top \ge a_0$ (`Papers.arxiv_2409_10738.sevenSemimodular_theorem3_3_proof_counterexample`, `PropertyTransfer.lean`). The formalized proof of `hasBreadthLe_total` constructs covering elements $u \prec a'_i \le a_i$ directly via `WellFoundedLT` and embeds their join subsemilattice into a single fiber $L_x$ via Lemma 3.1.

4. **Corollary 5.3 (`Herr1973a-en.v3.tex:1157`, `arXiv:2409.10738v3`) — Simplicity of $S$-glued sums of simple lattices**:
   - *Compiled claim*: The $S$-glued sum of simple lattices is simple.
   - *Counterexample & sharp repair*: Gluing $L_{\text{false}} = \{0, 1\} \simeq \mathbf{2}$ and $L_{\text{true}} = \{1, 2\} \simeq \mathbf{2}$ over $S = \mathbf{2}$ (`Bool`) gives a strongly monotone $S$-glued system of finite-length simple lattices whose sum is `Fin 3`, which is not simple (`Papers.arxiv_2409_10738.corollary_5_3_counterexample`, `HomGluing.lean`). Assuming every covering overlap `(sys.carrier x ∩ sys.carrier y).Nontrivial` for $x \prec y$ yields `IsSimpleLattice sys.Total` (`Papers.arxiv_2409_10738.SGluedSystem.isSimpleLattice_total_of_nontrivial_inter` and `isSimpleLattice_total_bool_iff`, `HomGluing.lean`).

5. **Lemma 7.1 (`Herr1973a-en.v3.tex:1455`, `arXiv:2409.10738v3`) — Skeleton of an $S$-glued sum**:
   - *Compiled claim*: $S(M) = \bigcup_{x \in S} S(M_x)$ unconditionally for an $S$-glued sum of modular lattices $M_x$, and $S \simeq S(M)$ under one-sided weak monotonicity.
   - *Counterexample & repairs*: In Translator's Note 3 (`fig:monotone`, `Herr1973a-en.v3.tex:1827`, $S = \mathbf{2}$, $L_0 = \mathbf{2}^3$, $L_1 = [b, 1] \simeq \mathbf{2}^2 \subsetneq L_0$), every fiber is finite modular and atomistic, yet $S(M) = \{0\}$ while $S(L_0) \cup S(L_1) = \{0, b\}$ (`Papers.arxiv_2409_10738.figMonotone_counterexample`, `SkeletonClass.lean`). Formalized via `Papers.arxiv_2409_10738.SGluedSystem.skeleton_subset_iUnion_fibers` (Lemma T.2) and `Papers.arxiv_2409_10738.SGluedSystem.skeletonOrderIso_iff_isStronglyMonotone` (corrected Lemma 7.1 via strong monotonicity, Lemmas T.3–T.4, in `SkeletonClass.lean`), with all downstream Theorems 7.2–7.4 proved.

## Module Map

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| [Papers/arxiv-2409.10738.lean](Papers/arxiv_2409_10738/) | Root export | Re-exports all 11 modules under `Papers.arxiv_2409_10738` |
| [Defs.lean](Papers/arxiv_2409_10738/Defs.lean) | Section 1, Def. T.1 | `SGluedSystem`, `IsWeaklyMonotone`, `IsStronglyMonotone`, `(5)`–`(9)`, `not_sGluedSystem_ex1`, `not_sGluedSystem_ex2` |
| [GluedSum.lean](Papers/arxiv_2409_10738/GluedSum.lean) | Section 2 (I) | `Total`, `SumLe`, `dual`, `(10)`–`(14*)`, `botTotal_lt_iff` |
| [GluedSumProperties.lean](Papers/arxiv_2409_10738/GluedSumProperties.lean) | Section 2 (II), Notes 1–2 | `sup_eq_covByChainSup` (`(15)`), `inf_eq_covByChainInf` (`(15*)`), `(16)`–`(16*)`, `latticeTotal`, Thm. 2.1, Addendum 2.2, `krullDim_total_le_of_uniform_bound`, `fig_3by3_gluedSystem`, `fig_infinite_length_counterexample`, `fig_overlap_bot_eq_counterexample`, `addendum_2_2_botSupHom_counterexample` |
| [PropertyTransfer.lean](Papers/arxiv_2409_10738/PropertyTransfer.lean) | Section 3, Note 1 | Lemma 3.1 (`exists_mem_carrier_of_atoms_covBy`), Thms. 3.2–3.4, `sevenSemimodular_theorem3_3_proof_counterexample` |
| [ConnectedSystem.lean](Papers/arxiv_2409_10738/ConnectedSystem.lean) | Section 4, Note 2 | `PartialOrderIso`, `SConnectedSystem`, Prop. 4.1, `(21)`, Thm. 4.2, `LocallySConnectedSystem`, Thm. 4.3 |
| [ConnectedExample.lean](Papers/arxiv_2409_10738/ConnectedExample.lean) | Section 4 Example (Fig. 1) | `exampleTotal`, `exampleTotal_properties`, Fano witness `fanoExampleTotal_properties` |
| [HomGluing.lean](Papers/arxiv_2409_10738/HomGluing.lean) | Section 5 | Thm. 5.1 (`glueHom`), Addendum 5.2, `corollary_5_3_counterexample`, `isSimpleLattice_total_of_nontrivial_inter`, Cors. 5.4–5.5 |
| [Skeleton.lean](Papers/arxiv_2409_10738/Skeleton.lean) | Section 6 (I) | `skeletonStar`, `skeletonPlus`, Lemma 6.1, Thm. 6.2 (`Skeleton`), Lemma 6.3, `DualSkeleton`, Thms. 6.4–6.5, Cor. 6.6 |
| [SkeletonDecomposition.lean](Papers/arxiv_2409_10738/SkeletonDecomposition.lean) | Section 6 (II), Main Thm. | `skeletonSystem`, `skeletonSumOrderIso`, Conseqs. 6.7–6.8 (`breadth_tfae`, `isNDistributive_tfae`) |
| [SkeletonClass.lean](Papers/arxiv_2409_10738/SkeletonClass.lean) | Section 7 (I), Note 3 | `figMonotone_counterexample`, Lemmas T.2–T.4, `skeletonOrderIso_iff_isStronglyMonotone` (Lem. 7.1), Thms. 7.2–7.3, `skeleton_fin3_witness` |
| [SkeletonAxiomatic.lean](Papers/arxiv_2409_10738/SkeletonAxiomatic.lean) | Section 7 (II) | `IsSkeletonOfLengthEq`, `IsSkeletonOfLengthLe`, Thm. 7.4 (`isAxiomaticClass_skeleton_length_eq`, `isAxiomaticClass_skeleton_length_le`), `isSkeletonOfLengthEq_and_le_witness` |

## Reusable Library Modules Added

Paper-independent prerequisites formalized in `PaperLib/`:

- `PaperLib.Order.Lattice.Semimodular.ModularEquivalence` — interval semimodularity, rank equality, and Birkhoff's modularity equivalence without global bounds.
- `PaperLib.Order.Lattice.NDistributive` — $n$-distributivity, Huhn's frame theorem, and breadth/Boolean-hypercube equivalence.
- `PaperLib.Order.Lattice.AtomisticModular` — Wille's atomisticity/complementedness theorems, synthetic projective geometries, Birkhoff's subspace representation, irreducibility/simplicity, and projective frames.
- `PaperLib.ModelTheory.Semantics.AxiomaticClass` — first-order axiomatic classes and the Frayne–Morel–Scott criterion.
