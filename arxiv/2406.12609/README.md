# Small Hurewicz and Menger Sets Which Have Large Continuous Images

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Piotr Szewczak, Tomasz Weiss, and Lyubomyr Zdomskyy,
*"Small Hurewicz and Menger sets which have large continuous images"*,
*Annals of Pure and Applied Logic* (`arXiv:2406.12609v2`, DOI:
`https://doi.org/10.1016/j.apal.2026.103746`).

All definitions, auxiliary lemmas, transfinite constructions, characterizations, and corollaries of
the paper are formalized in `namespace Papers.arxiv_2406_12609` and proved from standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Set-theoretic hypotheses explicitly assumed by
individual theorems in the paper—such as $\mathrm{cov}(\mathcal{N}) = \mathfrak{b} = \mathfrak{c}$,
$\mathrm{cov}(\mathcal{M}) = \mathfrak{c}$, and the Continuum Hypothesis
$\mathfrak{c} = \aleph_1$—are stated faithfully as explicit cardinal hypotheses on the corresponding
Lean theorems, accompanied by Continuum Hypothesis instantiations.

## Module Map

- `Papers/arxiv_2406_12609.lean`: Root module re-exporting all modules of the formalization.
- `Papers/arxiv_2406_12609/Defs.lean`: Cantor group addition (`cantorXor`), coset translates
  (`cantorTranslate`), vertical slices (`verticalSlice`), $F_\sigma$-sets (`IsFsigma`), the fair
  Bernoulli / Haar probability measure on Cantor space (`cantorMeasure`), cardinal invariants
  ($\mathfrak{d}$ as `dominatingNumber`, $\mathrm{cov}(\mathcal{N})$ as `covNull`,
  $\mathrm{cof}(\mathcal{N})$ as `cofNull`, `nonFsigmaNull`, $\mathrm{cov}(\mathcal{M})$ as
  `covMeager`, and $\mathrm{cof}(\mathcal{M})$ as `cofMeager`) with intersection lemmas below
  `covNull` and `covMeager`, combinatorial covering predicates (`IsMengerSet`, `IsHurewiczSet`,
  `IsS1GammaO`, `IsS1GammaGamma`, `IsUkGammaGamma`, `IsUidGammaGamma`, `IsGroupableCover`,
  `IsSfinOmegaO`, `IsSfinOmegaOgp`), and smallness predicates (`IsLambdaPrimeSet`,
  `IsPerfectlyMeager`, `IsPMT`, `IsCountablyPerfectlyMeager`, `IsUniversallyMeager`,
  `IsEverywhereMeager`).
- `Papers/arxiv_2406_12609/CoveringFoundations.lean`: Permanence properties, diagram implications
  from Section 1 and Section 5, Just--Miller--Scheepers--Szeptycki's $G_\delta$/$F_\sigma$
  characterization (Lemma 2.10: `isHurewiczSet_iff_forall_isGδ_exists_isFsigma`) and
  perfect-meagerness theorem (`IsHurewiczSet.isPerfectlyMeager_of_isTotallyImperfect`), Recław's
  Baire-space characterizations (`isMengerSet_iff_forall_continuous_baire_not_dominating`,
  `isHurewiczSet_iff_forall_continuous_baire_eventuallyBounded`) and critical cardinalities
  $\mathfrak{b}$ and $\mathfrak{d}$, Nowik--Weiss's PMT characterization (Lemma 2.3:
  `isPMT_iff_forall_seq_perfect`), Scheepers's equivalence (`isMengerSet_iff_isSfinOmegaO`), and
  Kočinac--Scheepers's equivalence (`isHurewiczSet_iff_isSfinOmegaOgp`).
- `Papers/arxiv_2406_12609/HurewiczSet.lean`: Section 2 nowhere-dense vertical-slice avoidance
  (Lemmas 2.4 and 2.5), non-PMT Cantor embedding (Lemma 2.6: `exists_homeomorph_not_isPMT`),
  compact and $\sigma$-compact measure-one vertical-slice approximations (Lemma 2.7, Corollaries
  2.8 and 2.9), Theorem 2.1 (`exists_hurewicz_lambdaPrime_totallyImperfect_proj_not_isPMT` and
  `exists_hurewicz_master_cantorSquare`), separation of totally imperfect Hurewicz sets from
  $\mathsf{S}_1(\Gamma, \mathcal{O})$ (`exists_hurewicz_totallyImperfect_not_isS1GammaO`), PMT
  (`exists_hurewicz_totallyImperfect_not_isPMT`, negative solution to Problem 1.2), and
  $\mathsf{U}_{\mathrm{id}}(\Gamma, \Gamma)$
  (`exists_hurewicz_totallyImperfect_not_isUidGammaGamma`, negative solution to Problem 5.1),
  Remark 2.12 analysis (see `## Formalization Notes` below), and Continuum Hypothesis
  instantiations.
- `Papers/arxiv_2406_12609/MengerSet.lean`: Section 3 Cichoń's inequality
  `covMeager_le_dominatingNumber`, dense-fiber $\sigma$-compact avoidance (Lemma 3.2:
  `exists_isSigmaCompact_disjoint_iUnion_dense_verticalSlice`), Menger selection in $\mathcal{G}$
  (Lemma 3.3: `exists_finite_subfamilies_isDenseFiberGdelta`), Theorem 3.1
  (`exists_isMengerSet_isTotallyImperfect_fst_image_eq_univ`), separation of Menger from
  $\mathsf{S}_1(\Gamma, \mathcal{O})$ among totally imperfect sets
  (`exists_cantor_isMengerSet_isTotallyImperfect_not_isS1GammaO`), and Continuum Hypothesis
  instantiations.
- `Papers/arxiv_2406_12609/Consequences.lean`: Topological direct complements of perfect subsets in
  $(2^\omega, \oplus)$ (`exists_cantor_complement_homeomorph_of_perfect`), Nowik's Theorem 1.1
  (`IsHurewiczSet.isPMT_of_not_exists_continuous_surjective`), Section 4.1 affirmative resolution
  of Problem 1.2 under `#X < 𝔠` (`IsHurewiczSet.isPMT_of_card_lt_continuum`), homeomorphism
  invariance of universally meager sets (`isUniversallyMeager_image_homeomorph_iff`), equivalence
  of the two characterizations of countably perfectly meager sets
  (`isCountablyPerfectlyMeager_iff_forall_perfect_countable`), the Pol--Zakrzewski theorem
  (`IsHurewiczSet.isCountablyPerfectlyMeager_of_isTotallyImperfect`), Lemma 4.2
  (`exists_homeomorph_not_isEverywhereMeager_of_continuous_not_isMeagre`), and Corollary 4.3
  (`exists_hurewicz_totallyImperfect_not_isEverywhereMeager`).

## Source Correspondence Summary

| Source item (`SmallHM_final.tex`) | Primary Lean declaration(s) |
| :--- | :--- |
| Theorem 1.1 (line 108) | `IsHurewiczSet.isPMT_of_not_exists_continuous_surjective` |
| Theorem 2.1 (line 128) | `exists_hurewicz_lambdaPrime_totallyImperfect_proj_not_isPMT` |
| Lemma 2.3 (line 148) | `isPMT_iff_forall_seq_perfect` |
| Lemma 2.4 (line 158) | `exists_isClopen_subset_sdiff_fst_image_eq_univ` |
| Lemma 2.5 (line 178) | `exists_isCompact_disjoint_iUnion_fst_image_eq_univ` |
| Lemma 2.6 (line 192) | `exists_homeomorph_not_isPMT`, `not_isPMT_image_cantorSquareAddHomeomorph` |
| Lemma 2.7 (line 222) | `exists_isCompact_subset_of_isOpen_slice_measure_one` |
| Corollary 2.8 (line 254) | `exists_isCompact_subset_of_isGδ_slice_measure_one`, `exists_isSigmaCompact_subset_of_isGδ_slice_measure_one` |
| Corollary 2.9 (line 269) | `exists_isSigmaCompact_subset_of_isGδ_full_slice_measure_one` |
| Lemma 2.10 (line 284) | `isHurewiczSet_iff_forall_isGδ_exists_isFsigma` |
| Corollary 2.11 (line 379) | `exists_hurewicz_totallyImperfect_not_isS1GammaO` |
| Remark 2.12 (line 384) | `exists_hurewicz_master_cantorSquare`, `exists_hurewicz_forall_card_lt_nonFsigmaNull_isGδ`, `two_power_le_continuum_of_forall_card_lt_nonFsigmaNull_isGδ` |
| Theorem 3.1 (line 391) | `exists_isMengerSet_isTotallyImperfect_fst_image_eq_univ` |
| Lemma 3.2 (line 396) | `exists_isSigmaCompact_disjoint_iUnion_dense_verticalSlice` |
| Lemma 3.3 (line 410) | `exists_finite_subfamilies_isDenseFiberGdelta` |
| Corollary 3.4 (line 490) | `exists_cantor_isMengerSet_isTotallyImperfect_not_isS1GammaO` |
| Lemma 4.2 (line 522) | `exists_homeomorph_not_isEverywhereMeager_of_continuous_not_isMeagre` |
| Corollary 4.3 (line 546) | `exists_hurewicz_totallyImperfect_not_isEverywhereMeager` |
| Problem 5.1 resolution (lines 596–600) | `exists_hurewicz_totallyImperfect_not_isUidGammaGamma` |

See `## Formalization Notes` below for minor source discrepancies noted during formalization
(Remark 2.12, the `\cof(\cN)` vs. `\cov(\cN)` macro typo in Corollary 4.3, and the
`[PerfectSpace Y]` condition in `IsUniversallyMeager`).

## Formalization Notes

Minor source discrepancies noted while formalizing Piotr Szewczak, Tomasz Weiss, and Lyubomyr
Zdomskyy, *"Small Hurewicz and Menger sets which have large continuous images"* (`arXiv:2406.12609`,
`SmallHM_final.tex`) under standard Lean axioms:

1. **Remark 2.12 (`SmallHM_final.tex`, lines 384–386) — relative-$G_\delta$ separation below
   `nonFsigmaNull`.**
   Remark 2.12 states without additional cardinal hypotheses that for the minimal cardinality
   $\kappa$ (`Papers.arxiv_2406_12609.nonFsigmaNull`) of a subset of $2^\omega$ not covered by an
   $F_\sigma$ measure-zero set, every subset $Y \subseteq 2^\omega \times 2^\omega$ with
   $|Y| < \kappa$ is a $G_\delta$-subset of $Y \cup X$ for the set $X$ constructed in Theorem 2.1.
   The transfinite construction of Theorem 2.1 separates $X \setminus E$ from any $Y$ with
   $|Y| < \kappa$ via an $F_\sigma$-rectangle $E = E_1 \times E_2$ meeting $X$ in cardinality
   $< \mathfrak{c}$ (`Papers.arxiv_2406_12609.exists_hurewicz_master_cantorSquare`), which leaves
   the small intersection $X \cap E$ inside $E$. Because $\pi[X] = 2^\omega$ forces
   $|X| = \mathfrak{c}$ and a second-countable space has at most $\mathfrak{c}$ $G_\delta$-subsets,
   making every $Y$ with $|Y| < \kappa$ relatively $G_\delta$ in $Y \cup X$ requires
   $2^\mu \le \mathfrak{c}$ for all $\mu < \kappa$:
   - `Papers.arxiv_2406_12609.two_power_le_continuum_of_forall_card_lt_nonFsigmaNull_isGδ` proves
     this necessary cardinal bound under standard Lean axioms.
   - `Papers.arxiv_2406_12609.not_exists_proj_univ_forall_card_lt_nonFsigmaNull_isGδ` shows that
     whenever $\kappa_0 < \mathrm{nonFsigmaNull}$ satisfies $\mathfrak{c} < 2^{\kappa_0}$ (which is
     consistent with $\mathrm{cov}(\mathcal{N}) = \mathfrak{b} = \mathfrak{c}$), no $X$ with
     $\pi[X] = 2^\omega$ satisfies the unqualified relative-$G_\delta$ conclusion.
   - `Papers.arxiv_2406_12609.exists_hurewicz_forall_card_lt_nonFsigmaNull_isGδ` proves the
     repaired relative-$G_\delta$ conclusion when subsets of $2^\omega \times 2^\omega$ of
     cardinality $< \mathfrak{c}$ are Q-sets, and
     `Papers.arxiv_2406_12609.exists_hurewicz_lambdaPrime_totallyImperfect_of_ch` instantiates it
     unconditionally under the Continuum Hypothesis $\mathfrak{c} = \aleph_1$.

2. **Corollary 4.3 (`SmallHM_final.tex`, lines 546–555) — `\cof(\cN)` vs. `\cov(\cN)` macro typo.**
   Line 547 states `Assume that \cof(\cN) = \fb = \fc`, whereas the first line of the proof (line
   552) writes `Let X be a set from Theorem 2.1`, whose hypothesis (line 129) is
   `\cov(\cN) = \fb = \fc`. The proof directly applies Theorem 2.1 together with Lemma 4.2 and the
   Pol--Zakrzewski theorem, so `\cof(\cN)` on line 547 is a macro typo for `\cov(\cN)`:
   - `Papers.arxiv_2406_12609.exists_hurewicz_totallyImperfect_not_isEverywhereMeager` proves
     Corollary 4.3 under the Theorem 2.1 hypothesis
     $\mathrm{cov}(\mathcal{N}) = \mathfrak{b} = \mathfrak{c}$ invoked on line 552.
   - `Papers.arxiv_2406_12609.exists_hurewicz_totallyImperfect_not_isEverywhereMeager_of_ch`
     (together with `Papers.arxiv_2406_12609.cofNull_eq_boundingNumber_and_continuum_of_ch`)
     instantiates the conclusion under the Continuum Hypothesis $\mathfrak{c} = \aleph_1$, where
     $\mathrm{cov}(\mathcal{N}) = \mathrm{cof}(\mathcal{N}) = \mathfrak{b} = \mathfrak{c}$.
   - `Papers.arxiv_2406_12609.isMeagre_of_card_lt_boundingNumber` and
     `Papers.arxiv_2406_12609.isEverywhereMeager_of_card_lt_boundingNumber` prove the related ZFC
     cardinal bound ($\mathfrak{b} \le \mathrm{non}(\mathcal{M})$ and that every subset of $2^\omega$
     of cardinality $< \mathfrak{b}$ is everywhere meager).

3. **Universally meager sets (`SmallHM_final.tex`, lines 506 and 557) — perfect Polish codomain.**
   Lines 506 and 557 state Zakrzewski's characterization of universally meager sets in terms of
   Borel isomorphisms onto a Polish space $Y$, leaving implicit the standard hypothesis that $Y$ has
   no isolated points (otherwise a Borel isomorphism mapping a point of $A$ to an isolated point of
   $Y$ makes the image non-meager, rendering every nonempty set non-universally-meager). Following
   Zakrzewski (`[zak, Theorem 2.1]`), `Papers.arxiv_2406_12609.IsUniversallyMeager` includes
   `[PerfectSpace Y]`, under which countable sets are universally meager
   (`Papers.arxiv_2406_12609.isUniversallyMeager_countable`) and homeomorphism invariance holds
   (`Papers.arxiv_2406_12609.isUniversallyMeager_image_homeomorph_iff`).

## Source & Attribution

- **Title:** *Small Hurewicz and Menger sets which have large continuous images*
- **Authors:** Piotr Szewczak, Tomasz Weiss, and Lyubomyr Zdomskyy
- **Source:** `arXiv:2406.12609` (<https://arxiv.org/abs/2406.12609>), published in *Annals of Pure
  and Applied Logic* (2026), DOI: <https://doi.org/10.1016/j.apal.2026.103746>
- **Copyright:** Copyright © 2026 Piotr Szewczak, Tomasz Weiss, and Lyubomyr Zdomskyy
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>; full legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties:** Provided without warranties of any kind, as set forth in Section 5
  of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation & Non-Endorsement Notice:** This directory contains an AI-generated Lean 4
  formalization and accompanying documentation adapted from `arXiv:2406.12609`. Mathematical
  definitions, statements, and proofs were translated into Lean 4 syntax on shared library carriers;
  no endorsement by the original authors is implied.
