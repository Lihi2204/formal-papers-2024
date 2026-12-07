# Compact Subspaces of the Space of Separately Continuous Functions with the Cross-Uniform Topology

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement and proof-step discrepancies encountered while formalizing
O. Maslyuchenko, V. Myronyk, and R. Ivasiuk, *Compact subspaces of the space of separately
continuous functions with the cross-uniform topology* (`arXiv:2406.05705v1`), together with their
compiling Lean 4 counterexamples on canonical topological and metric spaces and the corresponding
amended statements proved under standard Lean axioms.

---

### 1. Proposition 2.1 (`\label{prop:cru=cro}`, Section 2, lines 291–303): Pseudocompactness Without Complete Regularity

- **Source location**: `main.tex` (`arXiv:2406.05705v1`),
  Section 2, Proposition 2.1 (`\label{prop:cru=cro}`, lines 291–303).
- **Description**: Section 2 introduces the cross-open and cross-uniform topologies on
  $S(X \times Y, Z)$ for arbitrary topological spaces $X, Y$ (without standing separation axioms)
  and a metrizable space $Z$. Proposition 2.1 states that $S_{cru}(X \times Y, Z) =
  S_{cro}(X \times Y, Z)$ whenever $X$ and $Y$ are pseudocompact spaces (every continuous real-valued
  function on the space is bounded). In the first part of the proof (line 295), for an open subset
  $G$ of a cross $C = \mathrm{cr}\{c\}$, the proof cites Engelking's *General Topology*, Exercise
  3.10.23 (where Tychonoff separation is a standing convention on pseudocompact spaces) to conclude
  that $K = \overline{G} \cap C$ is pseudocompact. Without complete regularity (or feeble
  compactness), the closure of an open subset of a pseudocompact space need not be pseudocompact —
  even when the ambient spaces are nonempty, infinite, Hausdorff, and second-countable — and the
  cross-open topology can be strictly finer than the cross-uniform topology. (The second half of the
  proof, showing that every cross-uniform open set is cross-open, holds for arbitrary pseudocompact
  spaces $X$ and $Y$; see
  `Papers.arxiv_2406_05705.SeparatelyContinuousMap.isOpen_crossOpenTopology_of_isOpen_crossUniformTopology`.)
- **Counterexample (`Papers/arxiv_2406_05705/Errata.lean`)**:
  Let $E$ be Golomb's countable connected Hausdorff space on $\mathbb{N}_+$, choose distinct points
  $p_0 \ne p_1$ with disjoint open neighborhoods, and set
  $X = \{(0, p_0)\} \cup ((0, 1] \times E) \subseteq [0, 1] \times E$, $Y = [0, 1]$, and
  $Z = \mathbb{R}$. Both $X$ and $Y$ are nonempty, infinite, Hausdorff, second-countable, and
  pseudocompact (`Y` is compact metrizable), yet there exists a subbasic cross-open subset of
  $S(X \times Y, \mathbb{R})$ that is not open in the cross-uniform topology:
  - `Papers.arxiv_2406_05705.SeparatelyContinuousMap.exists_isOpen_crossOpen_not_crossUniform_golombUnitInterval`
  - `Papers.arxiv_2406_05705.SeparatelyContinuousMap.crossUniformTopology_ne_crossOpenTopology_golombUnitInterval`
  - `Papers.arxiv_2406_05705.SeparatelyContinuousMap.exists_isPseudocompact_t2Space_secondCountable_crossUniformTopology_ne_crossOpenTopology`
- **Amended statements (`Papers/arxiv_2406_05705/CrossTopology.lean`)**:
  Equality $S_{cru}(X \times Y, Z) = S_{cro}(X \times Y, Z)$ holds without any separation axioms on
  $X$ or $Y$ when $X$ and $Y$ are *feebly compact* (every locally finite sequence of open sets has
  finitely many nonempty members), and therefore holds whenever $X$ and $Y$ are completely regular
  pseudocompact spaces (in particular, for all compact spaces in Sections 4–7):
  - `Papers.arxiv_2406_05705.SeparatelyContinuousMap.crossUniformTopology_eq_crossOpenTopology_of_feeblyCompactSpace`
  - `Papers.arxiv_2406_05705.SeparatelyContinuousMap.crossUniformTopology_eq_crossOpenTopology`
  - `Papers.arxiv_2406_05705.SeparatelyContinuousMap.crossUniformTopology_eq_crossOpenTopology_of_metricSpace`

---

### 2. Proof of Theorem 6.2 (`\label{thm:WeightOfCompactSubspaceS}`, Section 6, lines 532–538): Currying Into Supremum-Metric $C(Y, Z)$

- **Source location**: `main.tex` (`arXiv:2406.05705v1`),
  Section 6, proof of Theorem 6.2 (`\label{thm:WeightOfCompactSubspaceS}`, lines 532–538; numbered
  6.2 in the compiled `[section]` counter following Proposition 6.1).
- **Description**: Theorem 6.2 states that $w(K) < \min\{c^\sharp(X), c^\sharp(Y)\}$ for every
  compact subspace $K \subseteq S(X \times Y, Z)$ over infinite compact spaces $X, Y$ and a
  metrizable space $Z$. The theorem statement itself holds as stated. In the proof, however,
  lines 532–533 equip $M = C(Y, Z)$ with the supremum metric
  $\varrho(u, v) = \sup_{y \in Y} d(u(y), v(y))$ and define $\Phi : S(X \times Y, Z) \to C_p(X, M)$
  by $\Phi(s)(x)(y) = s(x, y)$. For compact $Y$, continuity of $x \mapsto \Phi(s)(x)$ from $X$ into
  $(C(Y, Z), \varrho)$ is equivalent to joint continuity of $s$ on $X \times Y$
  (`Papers.arxiv_2406_05705.SeparatelyContinuousMap.continuous_of_continuous_curryContinuousMap`
  in `WeightBound.lean`), which need not hold for general $s \in S(X \times Y, Z)$, so $\Phi(s)$
  need not belong to $C_p(X, M)$.
- **Counterexamples (`Papers/arxiv_2406_05705/Errata.lean` and `Papers/arxiv_2406_05705/WeightBound.lean`)**:
  On the infinite compact metrizable spaces $X = Y = [0, 1]$ with $Z = \mathbb{R}$, the separately
  continuous function $s(x, y) = 2xy / (x^2 + y^2)$ for $(x, y) \ne (0, 0)$ and $s(0, 0) = 0$
  (`Papers.arxiv_2406_05705.SeparatelyContinuousMap.doubleRatioUnitInterval`) satisfies
  $\|s^x - s^0\|_\infty = 1$ for every $x \in (0, 1]$, so
  $x \mapsto s^x : [0, 1] \to C([0, 1], \mathbb{R})$ is discontinuous at $0$ and does not define an
  element of $C_p([0, 1], C([0, 1], \mathbb{R}))$:
  - `Papers.arxiv_2406_05705.SeparatelyContinuousMap.not_continuousAt_curryLeft_doubleRatioUnitInterval_zero`
  - `Papers.arxiv_2406_05705.SeparatelyContinuousMap.exists_separatelyContinuousMap_not_continuous_curry_supNorm`
  - `Papers.arxiv_2406_05705.SeparatelyContinuousMap.not_exists_curry_into_pointwiseContinuousMap_supMetric_unitInterval`
  - `Papers.arxiv_2406_05705.SeparatelyContinuousMap.exists_not_continuous_curryContinuousMap_unitInterval`
- **Amended proof (`Papers/arxiv_2406_05705/WeightBound.lean`)**:
  Evaluating slices $s \mapsto (s^a)_{a \in A}$ directly on a dense subset $A \subseteq \widetilde{X}$
  of cardinality $d(\widetilde{X})$ gives a continuous injection $S(\widetilde{X} \times Y, Z) \to
  M^A$ without requiring $x \mapsto s^x$ to be continuous on $\widetilde{X}$, establishing
  Theorem 6.2 under standard Lean axioms:
  - `Papers.arxiv_2406_05705.SeparatelyContinuousMap.topologicalWeight_lt_min_lift_cellularityHat_of_isCompact`
  - `Papers.arxiv_2406_05705.SeparatelyContinuousMap.topologicalWeight_lt_min_cellularityHat_of_isCompact`
  - `Papers.arxiv_2406_05705.SeparatelyContinuousMap.topologicalWeight_lt_min_cellularityHat_of_isEmbedding`

---

### 3. Proof of Theorem 7.1 (`\label{thm:CharacterizationOfCompactSubspaceS}`, Section 7, lines 546–561): Index Cardinal and Diagonal Cross Restriction

- **Source location**: `main.tex` (`arXiv:2406.05705v1`),
  Section 7, proof of Theorem 7.1 (`\label{thm:CharacterizationOfCompactSubspaceS}`, lines 546–561).
- **Description**: Theorem 7.1 characterizes compact spaces embedding into $S(X \times Y, Z)$ by
  $w(K) < \min\{c^\sharp(X), c^\sharp(Y)\}$ and holds as stated. Two minor local slips appear in the
  sufficiency proof:
  1. Line 546 sets $\mathfrak{m} = \min\{c^\sharp(X), c^\sharp(Y)\}$ and $|I| = \mathfrak{m}$,
     whereas line 548 requires $|I| < \min\{c^\sharp(X), c^\sharp(Y)\}$ to extract disjoint nonempty
     open families $(U_i)_{i \in I}$ and $(V_i)_{i \in I}$ (the intended choice is
     $|I| = \max\{\aleph_0, w(K)\} < \min\{c^\sharp(X), c^\sharp(Y)\}$).
  2. Lines 554–560 choose $i_0, j_0 \in I$ with $a \notin U_i$ ($i \ne i_0$) and $b \notin V_j$
     ($j \ne j_0$) and write $\Phi(u)(p) = u_{i_0} f_{i_0}(p) + u_{j_0} f_{j_0}(p)$ on
     $C = \mathrm{cr}\{(a, b)\}$, which counts the term twice when $i_0 = j_0$.
- **Counterexamples (`Papers/arxiv_2406_05705/Errata.lean`)**:
  - `Papers.arxiv_2406_05705.SeparatelyContinuousMap.not_exists_disjoint_open_families_of_card_eq_min_cellularityHat` and
    `Papers.arxiv_2406_05705.SeparatelyContinuousMap.not_exists_disjoint_open_family_card_eq_min_cellularityHat_unitInterval`:
    on $X = Y = [0, 1]$, no index set of cardinality $\min\{c^\sharp(X), c^\sharp(Y)\} = \aleph_1$
    admits a pairwise disjoint family of nonempty open subsets.
  - `Papers.arxiv_2406_05705.SeparatelyContinuousMap.tsum_bump_ne_double_diag` and
    `Papers.arxiv_2406_05705.SeparatelyContinuousMap.exists_bump_family_tsum_ne_double_diag_unitInterval`:
    on $X = Y = [0, 1]$ with continuous bump functions $f_i$ supported in $U_i \times V_i$
    satisfying $f_i(a_i, b_i) = 1$, at $c = (a_k, b_k)$ one has $i_0 = j_0 = k$,
    $\sum_{i \in I} u_i f_i(c) = 1$ for $u_k = 1$, whereas $u_{i_0} f_{i_0}(c) + u_{j_0} f_{j_0}(c) = 2$.
- **Amended proof (`Papers/arxiv_2406_05705/Characterization.lean` and `Papers/arxiv_2406_05705/Errata.lean`)**:
  Choosing $I$ with $\aleph_0 \le |I| \le \max\{\aleph_0, w(K)\} < \min\{c^\sharp(X), c^\sharp(Y)\}$
  and summing over the finite set $\{i_0, j_0\}$ of active indices on each cross (cardinality at
  most $2$, distinguishing $i_0 = j_0$ via
  `Papers.arxiv_2406_05705.SeparatelyContinuousMap.tsum_bump_eq_single_on_cross` from $i_0 \ne j_0$
  via `Papers.arxiv_2406_05705.SeparatelyContinuousMap.tsum_bump_eq_add_on_cross_of_ne`) yields the
  exact cross bound and proves Theorem 7.1 under standard Lean axioms:
  - `Papers.arxiv_2406_05705.SeparatelyContinuousMap.exists_isEmbedding_pi_unitInterval`
  - `Papers.arxiv_2406_05705.SeparatelyContinuousMap.nonempty_isEmbedding_iff_topologicalWeight_lt_min_cellularityHat`

## Source & Attribution

- **Title**: *Compact subspaces of the space of separately continuous functions with the cross-uniform topology*
- **Author(s)**: Oleksandr Maslyuchenko, Vadym Myronyk, Roman Ivasiuk
- **Copyright**: Copyright © 2024 Oleksandr Maslyuchenko, Vadym Myronyk, Roman Ivasiuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.05705 (`arXiv:2406.05705v1`); published in *Topology and its Applications*, DOI: https://doi.org/10.1016/j.topol.2024.109047
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2406.05705v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Umbrella Module**: `Papers.arxiv_2406_05705` (`Papers/arxiv_2406_05705.lean`)

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, corollaries,
and remarks of `arXiv:2406.05705v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), without `sorry`s, megatheorems, or conditional open-conjecture hypotheses. All
external results invoked by the paper — White's product Baire theorem for Choquet-by-Baire products,
the Calbrix–Troallic joint continuity theorem, Grothendieck's weak-compactness theorem on
$C(Z, \mathbb{R})$, and the Amir–Lindenstrauss theorem embedding weakly compactly generated real
Banach spaces into $c_0(\Gamma)$ — are likewise proved under standard Lean axioms in reusable
`PaperLib` leaf modules.

Following standard general-topological conventions (Engelking, *General Topology*), "compact" in
Sections 4–8 denotes compact Hausdorff (`[CompactSpace] [T2Space]`), and "completely regular" in
Section 3 denotes Tychonoff (`[T35Space]`). In Section 2, Proposition 2.1 (`S_cru = S_cro`) fails
for general pseudocompact spaces without complete regularity (even for nonempty infinite Hausdorff
second-countable pseudocompact spaces); it is proved in amended form for feebly compact spaces
(`crossUniformTopology_eq_crossOpenTopology_of_feeblyCompactSpace`) and hence for completely regular
pseudocompact spaces (`crossUniformTopology_eq_crossOpenTopology`), while the inclusion
$S_{cru} \le S_{cro}$ holds for arbitrary pseudocompact spaces. This statement repair and two local
proof-step adjustments in Theorems 6.2 and 7.1 are documented with compiling counterexamples in
`## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2406_05705/Errata.lean).

Section 8 (*Open problems*, Problems 1–4) poses four open research questions and is not formalized
as theorems, while the concluding mathematical remark after Problem 4 (characterizing Eberlein
compact spaces via embeddings into $C_p(X, Y)$ for metrizable $Y$ containing a copy of $\mathbb{R}$)
is formalized and proved in [`EberleinReduction.lean`](Papers/arxiv_2406_05705/EberleinReduction.lean).

## Module Overview

| Paper Section (`arXiv:2406.05705v1`) | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 2: Set-open / $\alpha$-uniform topologies and carrier $S(X \times Y, Z)$ | [`Defs.lean`](Papers/arxiv_2406_05705/Defs.lean) | $\alpha$-open and $\alpha$-uniform topologies (`setOpenTopology`, `alphaUniformTopology`, `mem_nhds_alphaUniformTopology_iff`), separate continuity (`IsSeparatelyContinuous`, `IsSeparatelyContinuousPi`), and `SeparatelyContinuousMap` with pointwise algebraic instances |
| Section 2: Cross topologies and amended Proposition 2.1 | [`CrossTopology.lean`](Papers/arxiv_2406_05705/CrossTopology.lean) | Crosses (`cross`, `crFamily`, `croFamily`, `feeblyCompactSpace_cross_singleton`), $S_{cro}$ (`SeparatelyContinuousMap.crossOpenTopology`), $S_{cru}$ (`SeparatelyContinuousMap.crossUniformTopology`), extended pseudometrics $d_c$ (`SeparatelyContinuousMap.crossEDist`), and amended Proposition 2.1 (`SeparatelyContinuousMap.crossUniformTopology_eq_crossOpenTopology_of_feeblyCompactSpace`, `SeparatelyContinuousMap.crossUniformTopology_eq_crossOpenTopology`) |
| Section 3: Evaluation maps and meagerness of $S_{cro}(X \times Y, Z)$ | [`EvaluationMeager.lean`](Papers/arxiv_2406_05705/EvaluationMeager.lean) | Evaluation maps (`evalMap`, `evalLeft`, `evalRight`), Proposition 3.1 (`isSeparatelyContinuous_evalLeft`, `isSeparatelyContinuousPi_evalMap`, `not_continuousAt_evalMap`), and Theorem 3.2 (`SeparatelyContinuousMap.isMeagre_univ`, `SeparatelyContinuousMap.not_baireSpace`) |
| Section 4 & Section 8 remark: Reduction to Eberlein compacta | [`EberleinReduction.lean`](Papers/arxiv_2406_05705/EberleinReduction.lean) | Proposition 4.1 (`isEberleinCompact_of_isCompact_pointwiseContinuousMap`, `eberleinCompactSpace_of_isEmbedding_pointwiseContinuousMap`), Lemma 4.2 (`existsUnique_continuous_comp_eq_of_surjective`, `SeparatelyContinuousMap.existsUnique_compFst_eq_of_surjective`), Lemma 4.3 (`SeparatelyContinuousMap.exists_eberleinCompactSpace_surjective_and_isEmbedding_of_isCompact`), and the Section 8 remark (`eberleinCompactSpace_iff_exists_compact_pointwiseContinuousMap_isEmbedding`) |
| Section 5: Amalgamation of disjoint open systems | [`DisjointSystem.lean`](Papers/arxiv_2406_05705/DisjointSystem.lean) | Lemma 5.1 (`exists_isCellularFamily_card_eq_of_iSup_nat`) amalgamating countable sequences of cellular families with uncountable supremum, plus discrete-$\mathbb{R}$ witness |
| Sections 5–6: Sharp cellularity of Eberlein compacta and weight in $C_p(X, M)$ | [`SharpCellularity.lean`](Papers/arxiv_2406_05705/SharpCellularity.lean) | Proposition 5.2 (`cellularity_eq_and_cellularityHat_of_isCompact_zeroAtInfty_pointwise`, `eberleinCompactSpace_cellularity_eq_and_cellularityHat`) and Proposition 6.1 (`topologicalWeight_isCompact_pointwiseContinuousMap_le`, `topologicalWeight_isCompact_pointwiseContinuousMap_le_of_aleph0_le`) |
| Section 6: Coordinate swap, postcomposition, and weight bound in $S(X \times Y, Z)$ | [`WeightBound.lean`](Papers/arxiv_2406_05705/WeightBound.lean) | `SeparatelyContinuousMap.swapHomeomorph`, `SeparatelyContinuousMap.isEmbedding_postcomp`, `SeparatelyContinuousMap.curryContinuousMap`, and Theorem 6.2 (`SeparatelyContinuousMap.topologicalWeight_lt_min_lift_cellularityHat_of_isCompact`, `SeparatelyContinuousMap.topologicalWeight_lt_min_cellularityHat_of_isCompact`, `SeparatelyContinuousMap.topologicalWeight_lt_min_cellularityHat_of_isEmbedding`) |
| Section 7: Characterization of compact subspaces of $S(X \times Y, Z)$ | [`Characterization.lean`](Papers/arxiv_2406_05705/Characterization.lean) | Bump-sum Tychonoff-cube embedding (`SeparatelyContinuousMap.exists_isEmbedding_pi_unitInterval`), Theorem 7.1 (`SeparatelyContinuousMap.nonempty_isEmbedding_iff_topologicalWeight_lt_min_cellularityHat`), Corollary 7.2 (`SeparatelyContinuousMap.nonempty_isEmbedding_iff_metrizableSpace`), and concrete positive/negative witnesses |
| Formalization notes counterexamples and local repairs | [`Errata.lean`](Papers/arxiv_2406_05705/Errata.lean) | Compiling counterexamples and repaired local formulas for Proposition 2.1 and the proofs of Theorems 6.2 and 7.1 |

## Reusable Topological Infrastructure (`PaperLib`)

- `PaperLib.Topology.Compactness.SubspaceFeeblyCompact`: separation-free feeble compactness of
  finite unions and closures of open sets, and Golomb-space interval counterexamples.
- `PaperLib.Topology.Baire.ProductBaire` (with `PaperLib.Topology.Baire.StrongChoquet`):
  Banach-category open residual Baire kernels, White's product Baire theorem for Choquet-by-Baire
  products, and the Calbrix–Troallic joint continuity theorem.
- `PaperLib.Topology.Cardinal.TychonoffEmbedding` (with
  `PaperLib.Topology.Metrizable.CardinalInvariants`,
  `PaperLib.Topology.Cardinal.CompactSneider`, `PaperLib.Topology.Cardinal.Tightness`,
  `PaperLib.Topology.Compactness.CountableNetwork`, and
  `PaperLib.Topology.ContinuousMap.PointwiseConvergence`): cardinal invariants ($w$, $d$, $c$,
  and sharp cellularity $\hat{c}$), product weight bounds, and Tychonoff-cube embeddings of compact
  Hausdorff spaces.
- `PaperLib.Topology.Compactness.Eberlein.DualJordan`,
  `PaperLib.Topology.Compactness.Eberlein.Grothendieck`,
  `PaperLib.Topology.Compactness.Eberlein.NormOneProjection`,
  `PaperLib.Topology.Compactness.Eberlein.ProjectionalResolution`,
  `PaperLib.Topology.Compactness.Eberlein.AmirLindenstrauss`, and
  `PaperLib.Topology.Compactness.Eberlein.Basic`: Jordan decomposition on $C(Z, \mathbb{R})^*$,
  Grothendieck's weak-compactness theorem, Amir–Lindenstrauss norm-$1$ projections, projectional
  resolutions of the identity, $c_0(\Gamma)$ embeddings of weakly compactly generated Banach spaces,
  and the `EberleinCompactSpace` theory.
