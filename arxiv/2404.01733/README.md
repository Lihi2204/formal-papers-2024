# The Zoo of Combinatorial Banach Spaces (`arXiv:2404.01733`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The zoo of combinatorial Banach spaces* by Piotr Borodulin-Nadzieja,
Barnabás Farkas, Sebastian Jachimek, and Anna Pelczar-Barwacz (`arXiv:2404.01733v1`, 2024;
published in *Studia Mathematica*, 2025, DOI `https://doi.org/10.4064/sm240407-14-1`).

## Formalization Notes

### Source Notes and Minor Discrepancies (`arXiv:2404.01733`)

**Paper**: Piotr Borodulin-Nadzieja, Barnabás Farkas, Sebastian Jachimek, Anna Pelczar-Barwacz,
*The zoo of combinatorial Banach spaces* (`https://arxiv.org/abs/2404.01733`, 2024 preprint
`arXiv:2404.01733v1`; *Studia Mathematica*, 2025, DOI `https://doi.org/10.4064/sm240407-14-1`,
source file `ZOO-fin.tex`).

All main theorems, propositions, lemmas, facts, corollaries, and structural results of the paper
hold on canonical carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
During the formalization we identified four localized minor slips in prose remarks or auxiliary
formulas in `ZOO-fin.tex`; in each case we prove both a genuine counterexample to the literal claim
under all standing assumptions and the intended repaired statement used in the paper's taxonomy.

---

### 1. Everywhere Perfectness of $\mathcal{F}_{\mathrm{oe}}$ (`ZOO-fin.tex:427–428`, Section 3.C)

- **Source statement (`ZOO-fin.tex:427–428`)**: Defining
  $\mathcal{F}_{\mathrm{oe}} = [\{\text{odd numbers}\}]^{<\infty} \cup [\{\text{even numbers}\}]^{<\infty}$,
  line 428 refers to *"the everywhere perfect family $\mathcal{F}_{\mathrm{oe}}$"*.
- **Observation**: While $\mathcal{F}_{\mathrm{oe}}$ is perfect in $[\mathbb{N}]^{<\infty}$ and
  satisfies property $(S^*)$ (hence is nowhere compact), it is **not** everywhere perfect: for the
  infinite set $H = \{1\} \cup \{2k : k \in \mathbb{N}\}$, the singleton $F = \{1\}$ belongs to
  $\mathcal{F}_{\mathrm{oe}} \upharpoonright H$, yet no infinite $A \in \overline{\mathcal{F}_{\mathrm{oe}}}$
  satisfies $\{1\} \subseteq A \subseteq H$ because every infinite member of
  $\overline{\mathcal{F}_{\mathrm{oe}}}$ consists solely of odd numbers or solely of even numbers.
- **Formalized counterexample and repaired taxonomy**:
  - Disproof of literal everywhere perfectness:
    `Papers.arxiv_2404_01733.not_isEverywherePerfect_oddEvenFamily` (`AntiCompactness.lean`).
  - Non-vacuity and true properties of $\mathcal{F}_{\mathrm{oe}}$ and
    $\mathcal{F}_{\mathrm{oe}} \cup \{\{1, 2\}\}$:
    `Papers.arxiv_2404_01733.instIsFHCOddEvenFamily`,
    `Papers.arxiv_2404_01733.isPerfectInFiniteSubsets_oddEvenFamily`,
    `Papers.arxiv_2404_01733.hasPropertySStar_oddEvenFamily`,
    `Papers.arxiv_2404_01733.isNowhereCompact_oddEvenFamily`, and equivalence with
    `oddEvenPairFamily` (`combENorm_oddEvenFamily_le_oddEvenPairFamily`,
    `combENorm_oddEvenPairFamily_le_two_mul`).
  - Everywhere-perfect comparison witness: $[\mathbb{N}]^{<\infty}$ satisfies both $(S^*)$ and
    everywhere perfectness (`Papers.arxiv_2404_01733.isEverywherePerfect_finiteSubsets`), while
    Question 6.5 (`ZOO-fin.tex:955`) remains unaffected.

---

### 2. Boundary Inequality $\{n\} < E_1$ in $\mathcal{S}_2$ (`ZOO-fin.tex:462`, Example 4.1)

- **Source statement (`ZOO-fin.tex:462`)**: Under the standing convention
  $\mathbb{N} = \{1, 2, \dots\}$ (`ZOO-fin.tex:154`), Example 4.1 writes
  $$\mathcal{S}_2 = \{\emptyset\} \cup \left\{\bigcup_{i=1}^n E_i :
    E_i \in \mathcal{S}_1 \setminus \{\emptyset\} \text{ and }
    \{n\} < E_1 < E_2 < \dots < E_n\right\}$$
  with strict inequality $\{n\} < E_1$, i.e. $n < \min(E_1)$.
- **Observation**: For $n \ge 1$, strict inequality $n < \min(E_1)$ forces $\min(E_1) \ge 2$ for
  every non-empty member, so $\{1\} \notin \mathcal{S}_2$ and the literal formula fails to cover
  $\mathbb{N} = \{1, 2, \dots\}$. Replacing strict inequality $\{n\} < E_1$ by the standard
  admissibility condition $n \le \min(E_1)$ (closed downward under subsets) restores covering,
  hereditariness, and compactness, and matches the maximal-interval decomposition used in
  Example 4.10 (`ZOO-fin.tex:553`).
- **Formalized counterexample and sharp repair**:
  - Disproof of covering for the literal strict-inequality formula on $\mathbb{N}_+$:
    `Papers.arxiv_2404_01733.not_isCover_literal_schreierTwo_pos` (`CompactFamilies.lean`).
  - Sharp repair and compactness of the full transfinite Schreier hierarchy
    $(\mathcal{S}_\alpha)_{\alpha < \omega_1}$:
    `Papers.arxiv_2404_01733.isCantorCompact_schreierTwo` and
    `Papers.arxiv_2404_01733.isCantorCompact_schreierOrdinal` (`CompactFamilies.lean`), together
    with downstream Example 4.10 (`SchreierIntervalFarah.lean`).

---

### 3. Failure of $(U_{\neg c_0})$ for $\mathrm{iFh}$ (`ZOO-fin.tex:542`, Example 4.8)

- **Source statement (`ZOO-fin.tex:542`)**: In Example 4.8, for
  $I_n = [2^{n-1}, 2^n)$ and
  $\mathrm{iFh} = \{F \cup E : F \in \mathrm{Fh} \text{ and } E \subseteq I_n \text{ for some } n\}$,
  line 542 remarks: *"It is easy to check that $\mathrm{iFh}$ satisfies $(U_{\neg c_0})$ but not
  $(U_S)$."*
- **Observation**: Every full dyadic block $F_r = I_{2^{r+1}}$ belongs to
  $\mathrm{iFh} \setminus \{\emptyset\}$, and the sequence $(F_r)_{r \ge 0}$ is pairwise disjoint.
  However, by `cantorClosure_intervalFarahFamilyGen`, any $A \in \overline{\mathrm{iFh}}$ satisfies
  $|A \cap I_n| \le 2^{n-1}/n$ on all but at most one block $n = n_0$, yielding
  $$\sum_{r=0}^\infty \frac{|A \cap F_r|}{|F_r|}
    \le 1 + \sum_{r=0}^\infty \frac{1}{2^{r+1}} = 2 < \infty$$
  uniformly in $A \in \overline{\mathrm{iFh}}$. Thus $\sup_{A \in \overline{\mathrm{iFh}}}
  \sum_{r=0}^\infty |A \cap F_r|/|F_r| \le 2 < \infty$, refuting $(U_{\neg c_0})$ for $\mathrm{iFh}$.
- **Formalized counterexample and sharp repairs**:
  - Disproof of $(U_{\neg c_0})$ for $\mathrm{iFh}$ (alongside verification of its remaining claims:
    everywhere perfectness, $\neg (U_S)$, and $c_0 \hookrightarrow X_{\mathrm{iFh}}$):
    `Papers.arxiv_2404_01733.not_hasUniformNoC0_intervalFarahFamilyNat`,
    `Papers.arxiv_2404_01733.isEverywherePerfect_intervalFarahFamilyNat`,
    `Papers.arxiv_2404_01733.not_hasUniformSchur_intervalFarahFamilyNat`, and
    `Papers.arxiv_2404_01733.containsCopy_zeroAtInfty_intervalFarahFamilyNat`
    (`IntervalFarah.lean`), as well as Proposition 5.2 (`Ideals.lean`).
  - **Sharp Repair A (subfamily recovery)**: restricting the sequence $(F_n)$ to the underlying
    Farah family $\mathrm{Fh} \subseteq \mathrm{iFh}$ satisfies $(U_{\neg c_0})$ because
    $\mathrm{Fh}$ (reindexed to $\mathbb{N}$) satisfies $(S^*)$ and $X_{\mathrm{Fh}}$ has the
    Schur property (`Papers.arxiv_2404_01733.hasPropertySStar_farahFamily_nat` and
    `Papers.arxiv_2404_01733.hasSchurProperty_farahFamily` in `FarahFamilies.lean`), which
    imply $(U_{\neg c_0})$ via `HasPropertySStar.hasPropertyS`, `HasPropertyS.hasUniformSchur`,
    and `HasUniformSchur.hasUniformNoC0` (`Structural.lean`).
  - **Sharp Repair B (genuine taxonomy separator)**: to separate $(U_{\neg c_0}) \land \text{ew pft}$
    simultaneously from $(U_S)$ and $(\neg c_0)$ in the Section 3.C diagram (`ZOO-fin.tex:443–450`),
    gluing the rapid Farah family $\mathrm{rFh}$ on even integers (`rapidFarahFamilyNat`) with the
    Example 4.10 "$\mathcal{S}_1$ in $\mathcal{S}_2$" family (`s1InS2IntervalFarah`) on odd
    integers (`Papers.arxiv_2404_01733.spoiledFarahZooWitness` in `SpoiledFarahRepair.lean`)
    satisfies $\mathcal{F} \in \mathrm{FHC}(\mathbb{N})$, everywhere perfectness, $(U_{\neg c_0})$,
    $\neg (U_S)$, and $c_0 \hookrightarrow X_{\mathcal{F}}$
    (`Papers.arxiv_2404_01733.spoiledFarahZooWitness_properties`).

---

### 4. Equivalent Norm vs. Isometric Formula in Remark 4.13 (`ZOO-fin.tex:672`, Section 4.E)

- **Source statement (`ZOO-fin.tex:671–673`)**: For the closed block subspace
  $X = [(x_n)] \subseteq X_{\mathrm{rFh}}$ spanned by $x_n = \chi_{I_n}/|I_n|$ ($I_n = [2^{n-1}, 2^n)$),
  Remark 4.13 writes:
  $$\|a\| = \sup\left\{\sum_{k=1}^\infty \frac{|a(n_k)|}{k} :
    (n_k) \in \mathbb{N}^{\mathbb{N}} \text{ is strictly increasing}\right\}.$$
- **Observation**: Because $|I_n| = 2^{n-1}$ is finite, the block seminorm on $x_n$ is
  $\|x_n\|_{n, k} = \lfloor 2^{n-1}/k \rfloor / 2^{n-1}$ rather than $1/k$. On $a = e_1 + e_2 + e_3$,
  for $n_3 = 3$ and $k = 3$ one has $\lfloor 4/3 \rfloor / 4 = 1/4 \ne 1/3$, so
  $\|x_1 + x_2 + x_3\|_{\mathrm{rFh}} = 1 + 1/2 + 1/4 = 7/4$, whereas the harmonic supremum formula
  evaluates to $1 + 1/2 + 1/3 = 11/6$. Nevertheless, because $\lfloor 2^{n-1}/k \rfloor = 0$ for
  $k > 2^{n-1}$ and $\lfloor 2^{n-1}/k \rfloor / 2^{n-1} \ge 1/(2k)$ for $1 \le k \le 2^{n-1}$
  (and $n_k \ge k \implies k \le 2^{n_k - 1}$), the induced subspace norm $\|\cdot\|_{\mathrm{rFh}}$
  and the harmonic supremum norm $\|\cdot\|$ satisfy exact $2$-equivalence
  $\frac{1}{2}\|a\| \le \|\sum_n a(n) x_n\|_{\mathrm{rFh}} \le \|a\|$, so every Banach-space claim
  in Remark 4.13 ($\ell_1$-saturation, failure of Schur, $1$-unconditional boundedly complete basis,
  and equivalence of $a \in X$, $\|a\| < \infty$, and $\|P_{[m, \infty)}(a)\| \to 0$) holds verbatim!
- **Formalized counterexample and sharp repair**:
  - Disproof of exact equality at $a = e_1 + e_2 + e_3$:
    `Papers.arxiv_2404_01733.norm_rapidAvgVec_one_add_two_add_three` ($= 7/4$) vs.
    `Papers.arxiv_2404_01733.rapidSimpleENorm_one_two_three` ($= 11/6$)
    (`RapidFarahSaturation.lean`).
  - Sharp $2$-equivalence and all Banach-space claims of Remark 4.13:
    `Papers.arxiv_2404_01733.rapidAvgENorm_le_rapidSimpleENorm`,
    `Papers.arxiv_2404_01733.rapidSimpleENorm_div_two_le`,
    `Papers.arxiv_2404_01733.isSaturatedBy_lp_one_rapidAvgSubspace`,
    `Papers.arxiv_2404_01733.not_hasSchurProperty_rapidAvgSubspace`,
    `Papers.arxiv_2404_01733.isBoundedlyComplete_rapidAvgBasisNat`,
    `Papers.arxiv_2404_01733.exists_rapidAvgSubspace_coord_eq_iff_rapidSimpleENorm_lt_top`, and
    `Papers.arxiv_2404_01733.rapidSimpleENorm_lt_top_iff_tendsto_tail`
    (`RapidFarahSaturation.lean`).

## Source & Attribution

- **Title**: *The zoo of combinatorial Banach spaces*
- **Authors / Creators**: Piotr Borodulin-Nadzieja, Barnabás Farkas, Sebastian Jachimek,
  Anna Pelczar-Barwacz
- **Preprint**: `arXiv:2404.01733v1` (2024, `https://arxiv.org/abs/2404.01733`; staged LaTeX
  source `ZOO-fin.tex` and `ZOO-fin.bbl`)
- **Journal Publication**: *Studia Mathematica*, 2025, DOI `https://doi.org/10.4064/sm240407-14-1`
- **Copyright**: Copyright © 2024–2025 Piotr Borodulin-Nadzieja, Barnabás Farkas, Sebastian
  Jachimek, Anna Pelczar-Barwacz
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  `https://creativecommons.org/licenses/by/4.0/` (legal code:
  `https://creativecommons.org/licenses/by/4.0/legalcode`). As stated in Section 5 of CC BY 4.0,
  the original work is provided "as-is", without warranties or conditions of any kind.
- **Adaptation & Non-Endorsement Notice**: This directory and root module
  `Papers/arxiv_2404_01733.lean` constitute an AI-generated Lean 4 translation, formalization, and
  accompanying documentation adapted from the CC BY 4.0 preprint `arXiv:2404.01733v1`. Mathematical
  definitions, statements, and proofs were translated into Lean 4 syntax on `Mathlib`, `TauCeti`,
  and `PaperLib` carriers; minor localized source discrepancies and their repairs are documented
  in `README.md` (`## Formalization Notes`). No endorsement by the original authors is implied.

## Reusable `PaperLib` Foundations Added

1. `PaperLib/Analysis/NormedSpace/SimonsMilman.lean`: Simons's sup-limsup inequality on bounded
   pointwise-bounded function sequences and Milman's converse to the Krein-Milman theorem on
   weak$^*$-compact convex sets.
2. `PaperLib/Analysis/NormedSpace/BanachProperties.lean`: `NormedSpace.ContainsCopy`,
   `NormedSpace.IsSaturatedBy`, `NormedSpace.HasSchurProperty`,
   `ContinuousMap.isSaturatedBy_zeroAtInfty_of_countable_compact`,
   `UnconditionalSchauderBasis.IsUniversal`,
   `ContinuousLinearMap.nonempty_continuousLinearEquiv_of_complemented_universal`, Bessaga-Pełczyński
   block selection for $c_0$ and $\ell_1$, and stability under linear isomorphisms.
3. `PaperLib/SetTheory/Descriptive/TailZeroOne.lean`: Cantor-space tail sets, Kolmogorov and
   Oxtoby measure/category $0$-$1$ dichotomies for tail ideals (`Descriptive.fairCoinMeasure`,
   `Descriptive.isMeagre_of_isIdeal_of_isTailSet`), $\boldsymbol{\Pi}^1_1$-completeness of
   well-founded trees and chain-free subsets of $2^{<\mathbb{N}}$
   (`Descriptive.isProjectivePiComplete_noInfiniteChainBool`), and Mazur's closed hereditary
   filtration lemma for $F_\sigma$ hereditary families
   (`Descriptive.mazur_exists_closed_hereditary_filtration`).

## Paper-to-Lean Module Map

Every section, theorem, proposition, lemma, fact, corollary, example, and mathematical remark of
`ZOO-fin.tex` is formalized in `namespace Papers.arxiv_2404_01733`:

| Paper Section / Item (`ZOO-fin.tex`) | Module | Key Public Declarations |
| :--- | :--- | :--- |
| **§1 & §2 Preliminaries**: `FHC`, `ADQ`, combinatorial norm, `FIN(ℱ)`, $X_{\mathcal{F}} = \mathrm{EXH}(\mathcal{F})$, basis $(e_k)$ | `Defs.lean`, `Spaces.lean`, `Basic.lean` | `IsCover`, `IsHereditary`, `IsFHC`, `IsCantorCompact`, `combENorm`, `IsFinMem`, `IsExhMem`, `CombSpace`, `CombSpace.basis` |
| **§2.A Generating families**: $\mathrm{hc}(\overline{\mathcal{C}}) = \overline{\mathrm{hc}(\mathcal{C})}$, Vietoris homeomorphism $\mathrm{ADQ} \simeq \mathrm{FHC}$, Fact 2.1 | `Families.lean` | `hereditaryClosure_cantorClosure_eq`, `fhcHomeomorphAdq`, `scattered_fact`, `isCantorCompact_iff_not_exists_strictMono`, `isCantorCompact_iff_forall_exists_deltaSystem` |
| **§2.B Dual & extreme points**: $W(\mathcal{H})$, $X_{\mathcal{F}} \hookrightarrow C(W(\overline{\mathcal{F}}))$, Proposition 2.4 ($\mathrm{Ext}(B(X_{\mathcal{F}}^*)) = W(\max(\overline{\mathcal{F}}))$) | `ExtremeDual.lean` | `WSet`, `CombSpace.toContinuousMapWSetLI`, `extremePoints_closedBall_dual_eq` |
| **§1 Theorem 1.1 & §2.C Remark 2.2**: lack of $\ell_1$ TFAE (compactness, $c_0$-saturation, shrinking basis, non-$F_\sigma$ $\mathcal{F}$-ideals) | `NoEllOne.lean` | `tfae_noell1`, `containsCopy_lp_one_of_not_isCantorCompact`, `isSaturatedBy_zeroAtInfty_of_isCantorCompact`, `exists_nontrivial_fSigma_fIdeal_of_not_isCantorCompact`, `isCantorCompact_iff_isShrinking_basis` |
| **§3.A & §3.B Schur & lack of $c_0$**: Lemma 3.1, Theorems 3.2–3.3, properties $(S)$, $(S^*)$, $(U_S)$, $(\neg c_0)$, $(U_{\neg c_0})$ and diagram arrows | `Structural.lean` | `hasSchurProperty_iff_no_weakly_null_fSuppNormBlockSeq`, `sSup_limsup_extremePoints_closedBall_eq`, `hasSchurProperty_iff_hasPropertyS`, `HasPropertySStar.hasPropertyS`, `not_containsCopy_zeroAtInfty_iff_hasNoC0Property`, `HasNoC0Property.hasUniformNoC0`, `HasUniformSchur.hasUniformNoC0` |
| **§3.C Anti-compactness**: nowhere compact, Fact 3.4 (`tfae_perfect`), everywhere perfect, $\mathcal{F}_{\mathrm{col}}$, $\mathcal{F}_{\mathrm{oe}}$, Remark 3.5 (Ellentuck) | `AntiCompactness.lean` | `HasUniformSchur.isNowhereCompact`, `HasNoC0Property.isNowhereCompact`, `tfae_perfect`, `IsEverywherePerfect.isNowhereCompact`, `isEverywherePerfect_iff_ellentuck` |
| **§4.A Compact families**: Example 4.1 ($\mathcal{S}_\alpha$, $\alpha < \omega_1$), Example 4.2 ($c_0$- and $\ell_\infty$-products) | `CompactFamilies.lean` | `isCantorCompact_schreierOrdinal`, `isCantorCompact_disjointUnionFamily_of_finite`, `CombSpace.disjointUnionEquivC0DirectSum`, `FinSpace.disjointUnionEquivLpTop`, `FinSpace.disjointUnionEquivLpTopCombSpace` |
| **§4.B Tree spaces**: Example 4.3 ($\mathcal{A}$ antichains, $M(2^{\mathbb{N}}) \hookrightarrow \mathrm{FIN}(\mathcal{A})$), Example 4.4 ($\mathcal{C}$ chains, $X_{\mathcal{A}}^* \simeq \mathrm{FIN}(\mathcal{C})$, $X_{\mathcal{C}}^* \simeq \mathrm{FIN}(\mathcal{A})$, $C(2^{\mathbb{N}}) \hookrightarrow \mathrm{FIN}(\mathcal{C})$) | `TreeSpaces.lean` | `CombSpace.branchAntichainsEquivC0`, `CombSpace.antichainSetEquivLpOne`, `radonMeasureToFinAntichains`, `dualAntichainsEquivFinChains`, `dualChainsEquivFinAntichains`, `dualSpanAntichainsEquivCombChains`, `continuousMapToFinChains` |
| **§4.C Farah families**: $\mathrm{Fh}(\mathcal{Q})$, Example 4.5 ($\mathrm{Fh}$), Remark 4.6 ($\mathcal{F}$-indecomposable sets $\mathrm{ID}(\mathcal{F})$), Example 4.7 (Keszegh hypergraph $X_{\mathrm{Fh}(\mathcal{Q})} \simeq_m \ell_1(V)$) | `FarahFamilies.lean`, `Indecomposable.lean` | `hasPropertySStar_genFarahFamily`, `hasSchurProperty_farahFamily`, `isEmpty_continuousLinearEquiv_farah_lp_one`, `indecomposableSubsets`, `sUnion_maxSubsets_indecomposable_eq_univ_iff`, `keszeghFamily`, `keszeghFarahEquivLpOne` |
| **§4.D Farah with intervals**: $\mathrm{iFh}(\mathcal{Q})$, Example 4.8 ($\mathrm{iFh}$), Example 4.9 ($n^2$ Farah), Example 4.10 ($\mathcal{S}_1$ in $\mathcal{S}_2$), zoo-cell repair | `IntervalFarah.lean`, `SchreierIntervalFarah.lean`, `SpoiledFarahRepair.lean` | `containsCopy_zeroAtInfty_intervalFarahFamily`, `not_hasUniformNoC0_intervalFarahFamilyNat`, `not_hasUniformNoC0_triadicIntervalFarah`, `hasUniformSchur_s1InS2IntervalFarah`, `containsCopy_zeroAtInfty_s1InS2IntervalFarah`, `spoiledFarahZooWitness_properties` |
| **§4.E Rapid Farah**: Fact 4.11 ($\star$), Theorem 4.12 (`isSaturatedBy_lp_one_rapidFarah`), Remark 4.13 ($X = [(x_n)]$) | `RapidFarah.lean`, `RapidFarahSaturation.lean` | `not_hasSchurProperty_rapidFarah`, `rapidBlockSeminorm_ge`, `isSaturatedBy_lp_one_rapidFarah`, `isSaturatedBy_lp_one_rapidAvgSubspace`, `rapidSimpleENorm_lt_top_iff_tendsto_tail` |
| **§4.F Prerequisite subspaces**: $\mathcal{F}(Y)$, Theorem 4.14, $1$-unconditional renorming, Example 4.15 ($\mathcal{F}(\ell_2)$) | `Prerequisite.lean`, `L2Prerequisite.lean` | `isComplementedSubspaceIso_prereqFamily`, `exists_prereqFamily_isComplementedSubspaceIso`, `isComplementedSubspaceIso_lp_two_l2PrereqFamily`, `not_containsCopy_zeroAtInfty_l2PrereqFamily` |
| **§4.G Universal spaces**: Definition 4.16 (extension property), Proposition 4.17 ($\mathcal{P}$), Corollary 4.18 ($X_{\mathcal{P}}$ complementably universal), Remark 4.20 (Pełczyński Problem 4) | `Universal.lean` | `hasExtensionProperty_fraisseFamily`, `HasExtensionProperty.isUniversalFHC`, `HasExtensionProperty.exists_equiv`, `IsUniversalFHC.isComplementedSubspaceIso_of_unconditionalBasis`, `IsUniversalFHC.nonempty_continuousLinearEquiv_of_pelczynskiUniversal`, `not_isPermutativelyEquivalent_combSpace_basis_of_isUniversal` |
| **§5 Ideals (Part 1)**: $\mathcal{H}(\mathcal{F}, \neg c_0)$, $\mathcal{H}(\mathcal{F}, \neg \ell_1)$, $\boldsymbol{\Pi}^1_1$ complexity, Proposition 5.1, Proposition 5.2 | `Ideals.lean` | `isProjectivePi_one_noC0Ideal`, `isProjectivePi_one_noL1Ideal`, `tfae_noC0Ideal`, `tfae_noL1Ideal`, `noL1Ideal_intervalFarahFamily_eq_finiteSubsets`, `noC0Ideal_intervalFarahFamily_eq`, `isCantorFSigma_noC0Ideal_intervalFarahFamily` |
| **§5 Ideals (Part 2)**: Proposition 5.3 ($\boldsymbol{\Pi}^1_1$-completeness), Proposition 5.4, dual $\mathcal{C}$ ideals | `TreeIdeals.lean` | `noC0Ideal_treeAntichains_eq`, `isProjectivePiComplete_noC0Ideal_treeAntichains`, `noL1Ideal_treeAntichains_eq_coveredByChains`, `isCantorFSigma_noL1Ideal_treeAntichains`, `noC0Ideal_treeChains_eq_equiv_lp_one`, `noL1Ideal_treeChains_eq_noC0Ideal_treeAntichains` |
| **§6 Observations & Question 6.7**: convex-hull inclusion, $(\Sigma)$/$(U_\Sigma)$, Mirsky / $F_\sigma$ subideal | `FurtherQuestions.lean` | `WSet_cantorClosure_subset_convexHull_WSet_maxSubsets`, `HasPropertySigma.hasNoC0Property`, `HasPropertySigma.hasUniformSigma`, `coveredByKAntichains_iff_chain_ncard_le`, `isCantorFSigma_coveredByAntichainsIdeal`, `coveredByAntichainsIdeal_ssubset_noC0Ideal_treeAntichains` |

## Open Questions in Section 6 & Source Notes

- **Section 6 (`ZOO-fin.tex:920–973`)**: Questions 6.1–6.8 are open research questions posed by the
  authors (e.g., whether $X_{\mathcal{F}}^*$ always satisfies the $\lambda$-property, whether
  compact $\mathcal{F}$ implies $\ell_1$-saturation of $X_{\mathcal{F}}^*$, whether $(\neg c_0)$
  implies $(\Sigma)$, and whether $(S)$ implies $(S^*)$). All mathematical assertions stated inside
  Section 6 — namely $W(\overline{\mathcal{F}}) \subseteq \mathrm{conv}(W(\max(\overline{\mathcal{F}})))$,
  the implications among $(\Sigma)$, $(U_\Sigma)$, $(\neg c_0)$, $(U_{\neg c_0})$, and $(U_S)$, and
  the Mirsky / $F_\sigma$ / strict-inclusion claims inside Question 6.7 — are proved in
  `FurtherQuestions.lean`.
- **Minor source discrepancies**: Four localized slips in prose remarks or auxiliary formulas in
  `ZOO-fin.tex` (lines 428, 462, 542, and 672), together with their formalized counterexamples and
  sharp repairs, are documented in `README.md` (`## Formalization Notes`).
