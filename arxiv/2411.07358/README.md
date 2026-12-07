# When Does an Infinite Ring Have a Finite Compressed Commuting Graph?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ivan-Vanja Boroja, Damjana Kokol Bukovšek, and Nik Stopar, *When does an infinite ring have a finite compressed commuting graph?*, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *When does an infinite ring have a finite compressed commuting graph?*
- **Author(s)**: Ivan-Vanja Boroja, Damjana Kokol Bukovšek, Nik Stopar
- **Copyright**: Copyright © 2024 Ivan-Vanja Boroja, Damjana Kokol Bukovšek, Nik Stopar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07358v1 (`arXiv:2411.07358v1`); DOI: https://doi.org/10.1142/s0219498826501483; Journal of Algebra and Its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All definitions, lemmas, propositions, theorems, corollaries, and worked examples (including the diagram in Figure 1) from Sections 2–6 of the source preprint (`arXiv:2411.07358v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including self-contained proofs of the external results invoked in the text (Laffey's 1972 theorem on infinite commutative subrings of infinite rings and the compressed commuting graphs of finite fields $GF(p^n)$).

## Module Structure

- **`Papers/arxiv_2411_07358.lean`** — Top-level module re-exporting all formalization modules below.
- **`Papers/arxiv_2411_07358/Defs.lean`** (Section 2):
  - Undirected graphs allowing loops (`LoopGraph`), graph operations (`LoopGraph.completeLoopless`, `LoopGraph.completeLooped`, `LoopGraph.join`, `LoopGraph.sigma`, `LoopGraph.replicate`), homomorphisms (`LoopGraphHom`), and isomorphisms (`LoopGraphIso`).
  - Nonunital compressed commuting graph $\Lambda(R)$ (`compressedCommutingGraph`, Definition 1), unital compressed commuting graph $\Lambda^1(R)$ (`unitalCompressedCommutingGraph`, Definition 2), functoriality, and embedding preservation.
  - Nonunital ring characteristic (`nonUnitalRingChar`), minimal unitization $R^1 = \mathbb{Z}_m \times R$ (`unitizeRing`), and the canonical isomorphism $\Lambda(R) \simeq \Lambda^1(R^1)$ (`compressedCommutingGraphIsoUnitize`, Proposition 3).
- **`Papers/arxiv_2411_07358/Nonunital.lean`** (Section 3):
  - Integrality over $\mathbb{Z}$ from primitive polynomial annihilation in positive characteristic (`claim1_prime_pow_polynomial_eval`, `isIntegral_int_of_isPrimitive_aeval_eq_zero`, `isIntegral_int_of_gcd_coeff_eq_one_aeval_eq_zero`, Lemma 4).
  - Cardinality dichotomy for unital compressed commuting graphs of infinite unital rings (`mk_unitalCompressedCommutingVertex_eq_or_countable_charZero_linear`, Proposition 5).
  - Main theorem for infinite nonunital rings: $|V(\Lambda(R))| = |R|$ (`mk_compressedCommutingVertex_eq`, Theorem 6).
- **`Papers/arxiv_2411_07358/Semidirect.lean`** (Section 4, part 1):
  - Two-sided $Z$-rings (`TwoSidedZRing`), ring semidirect products $Z \ltimes I$ (`RingSemidirectProduct`), split exact sequence reconstruction (`splitExact_existsUnique_lsmul`, `splitExact_existsUnique_rsmul`, `splitExact_add_and_inter`, `TwoSidedZRing.ofSplitExact`, `splitExactRingEquivSemidirect`, `splitExactUnitalRingEquivSemidirect`), unitality criterion (`exists_isOne_ringSemidirectProduct_iff`, `IsUnitalSemidirect`, `isOne_ringSemidirectProduct_iff`, `isUnitalSemidirect_of_isOne`, `UnitalRingSemidirectProduct`, `unitalSemidirectZeroActionEquivProd`), and unitization identification $R^1 \simeq \mathbb{Z}_m \ltimes R$ (`unitizeRingEquivSemidirect`).
  - Example $\mathbb{Z}[1/m]$ (`unitalCompressedCommutingGraph_localizationAway_int`, `compressedCommutingGraph_localizationAway_int`) and direct product example $\mathbb{Z} \times \mathbb{Z}$ (`unitalCompressedCommutingGraph_int`, `infinite_unitalCompressedCommutingGraph_int_prod_int`).
- **`Papers/arxiv_2411_07358/SemidirectFinite.lean`** (Section 4, part 2):
  - Finiteness and vertex bound $|V(\Lambda^1(\mathbb{Z}[1/m] \ltimes I))| \le |V(\Lambda^1(\mathbb{Z}[1/m]))| \cdot |I|$ for finite $\mathbb{Z}[1/m]$-rings $I$ (`finite_unitalCompressedCommutingGraph_semidirect`, `natCard_unitalCompressedCommutingGraph_semidirect_le`, Theorem 9).
  - Quotient ring example $\mathbb{Z}[x]/(2(2x-1), x(2x-1)) \simeq \mathbb{Z}[1/2] \times \mathbb{Z}_2$ with $\Lambda^1(R) \simeq K^\circ_3$ (`quotientIdealDirectProductEquiv`, `unitalCompressedCommutingGraph_quotientIdealDirectProduct`).
- **`Papers/arxiv_2411_07358/UnitalClassification.lean`** (Section 5, theorems & corollaries):
  - Structural classification of infinite unital rings with $|V(\Lambda^1(R))| \neq |R|$ (`compressedCommutingGraphIsoIntAddSubring`, `prop_inf_ring_1_classification`, Proposition 11) and combined dichotomy (`thm_inf_ring_3_classification`, `finite_unitalCompressedCommutingVertex_iff`, Theorem 14).
  - Corollaries on singly generated nonunital subrings (`infinite_range_nonUnitalSubring_closure`, Corollary 15), singly generated unital subrings (`finite_range_subring_closure_iff`, Corollary 16), and finiteness of all unital subrings (`finite_subring_of_unitalSemidirect`, `natCard_subring_le_two_pow_unitalCompressedCommutingGraph`, `finite_subring_iff`, Corollary 17).
- **`Papers/arxiv_2411_07358/UnitalExamples.lean`** (Section 5, examples & Figure 1):
  - Quotient ring $\mathbb{Z}[x]/(3(2x-1), (2x-1)^2) \simeq \mathbb{Z}[1/2] \ltimes I$ ($|I|=3$) with $\Lambda^1(R) \simeq K^\circ_4$ (`quotientIdealSemidirectThreeEquiv`, `unitalCompressedCommutingGraph_quotientIdealSemidirectThree`).
  - Noncommutative semidirect product $\mathbb{Z} \ltimes \mathcal{T}_2(\mathbb{F}_2)$ with $\Lambda^1(R) \simeq K^\circ_2 \vee 3 K^\circ_2$ (`compressedCommutingGraphIsoIntSemidirect`, `unitalCompressedCommutingGraph_int_semidirect_upperTriangular2F2`, Figure 1), demonstrating tightness of the vertex bound.
- **`Papers/arxiv_2411_07358/Fields.lean`** (Section 6):
  - Finite fields $GF(p^n)$: $\Lambda^1(GF(p^n)) \simeq K^\circ_{d(n)}$ and $\Lambda(GF(p^n)) \simeq K^\circ_{d(n)+1}$ (`unitalCompressedCommutingGraph_finiteField`, `compressedCommutingGraph_finiteField`, Theorem 18).
  - Infinite fields: $\Lambda(\mathbb{F}) \simeq \Lambda^1(\mathbb{F}) \simeq K^\circ_{|\mathbb{F}|}$ (`not_isField_unitalSemidirect_localizationAway`, `unitalCompressedCommutingGraph_infiniteField`, `compressedCommutingGraph_infiniteField`, Theorem 19).
  - Realization of $K^\circ_\alpha$ for every cardinal $\alpha \ge 1$ (`exists_ring_compressedCommutingGraph_iso_completeLooped`, `exists_ring_unitalCompressedCommutingGraph_iso_completeLooped`).

## Shared Library Extensions

- **`PaperLib/RingTheory/NonUnitalSubring/ZeroProductSequence.lean`**: Infinite Ramsey extraction for monochrome tuples and zero-product sequences in non-unital rings (`NonUnitalRing.exists_infinite_isMulCommutative_of_injective_tuple_mul_finite`).
- **`PaperLib/RingTheory/NonUnitalSubring/CommutativeSubring.lean`**: Laffey's 1972 theorem proving that every infinite associative non-unital or unital ring contains an infinite commutative subring (`NonUnitalRing.exists_infinite_isMulCommutative_nonUnitalSubring`, `Ring.exists_infinite_isMulCommutative_subring`).
