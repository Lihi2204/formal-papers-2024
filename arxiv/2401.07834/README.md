# Exponent-Critical Groups (`arXiv:2401.07834`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Simon R. Blackburn, William Cocke, Andrew Misseldine, and Geetha Venkataraman, *Exponent-Critical Groups* (`arXiv:2401.07834`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

## Formalization Notes

Source: Simon R. Blackburn, William Cocke, Andrew Misseldine, and Geetha Venkataraman, *Exponent-Critical Groups*, `arXiv:2401.07834` (`main.tex`).

### 1. Omitted Side Conditions in Corollary 4.7

- **Location**: Corollary 4.7 (`main.tex`, lines 496–501, `arXiv:2401.07834`).
- **Published statement**: "There is a unique largest non-abelian exponent-critical $p$-group of exponent $p^m$ of type $\mathcal{A}$. This $p$-group has cardinality $p^{(m-1)(p+1)}$." The proof states: "The corollary follows since $D \in \mathcal{N}$."
- **Issue**: Without restricting $(p, m)$, the statement fails when $m \le 1$ and when $(p, m) = (2, 2)$:
  1. When $m = 1$, no finite non-abelian exponent-critical $p$-group of exponent $p$ has type $\mathcal{A}$ (proved in `Papers.arxiv_2401_07834.not_exists_isTypeA_exponent_prime` and `Papers.arxiv_2401_07834.two_le_of_isTypeA_exponent_eq_pow`).
  2. When $(p, m) = (2, 2)$, although $D \in \mathcal{N}$ and $|U / D| = 8 = 2^{(2 - 1)(2 + 1)}$, the quotient $U(2, 2) / D(2, 2)$ is minimal non-abelian of order $8$ and therefore has type $\mathcal{B}$ rather than type $\mathcal{A}$, and in fact Theorem E(iii) states that no exponent-critical $2$-group of exponent $2^2$ has type $\mathcal{A}$.
- **Verified counterexamples**:
  - `Papers.arxiv_2401_07834.not_isTypeA_quotient_universalSubgroupD_two_two` (`Papers/arxiv_2401_07834/PGroupsTypeA.lean`): proves $D(2, 2) \in \mathcal{N}(2, 2)$, $|U(2, 2) / D(2, 2)| = 8$, `IsTypeB (UniversalGroupU 2 2 ⧸ universalSubgroupD 2 2)`, and `¬ IsTypeA (UniversalGroupU 2 2 ⧸ universalSubgroupD 2 2)`.
  - `Papers.arxiv_2401_07834.not_exists_isTypeA_two_exponent_four` and `Papers.arxiv_2401_07834.not_exists_isTypeA_exponent_prime` (`Papers/arxiv_2401_07834/PGroupsTypeA.lean`).
- **Formalized statement**: Assuming $2 \le m$ and ($p \ne 2 \lor 3 \le m$) — matching the explicit remark after Theorem E (`main.tex`, line 131) and Theorem E(iii) (`main.tex`, line 128) — the quotient $U / D$ is the unique largest finite non-abelian exponent-critical $p$-group of exponent $p^m$ and type $\mathcal{A}$, and has cardinality $p^{(m-1)(p+1)}$. This is proved in `Papers.arxiv_2401_07834.exists_unique_largest_isTypeA` (alongside the unconditional upper bound `Papers.arxiv_2401_07834.natCard_le_of_isTypeA`).

## Source & Attribution

- **Title**: *Exponent-Critical Groups*
- **Author(s)**: Simon R. Blackburn, William Cocke, Andrew Misseldine, Geetha Venkataraman
- **Copyright**: Copyright © 2025 Simon R. Blackburn, William Cocke, Andrew Misseldine, Geetha Venkataraman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.07834 (`arXiv:2401.07834v2`); DOI: https://doi.org/10.1515/jgth-2024-0177; Journal of Group Theory (Rank #196)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

A finite group $G$ is *exponent-critical* if its exponent $\exp(G)$ is not equal to the least common multiple of the exponents of its proper non-abelian subgroups. The paper classifies all finite non-abelian exponent-critical groups by the number of distinct prime divisors of $|G|$:

1. **At most three primes (Theorem A)** and **exactly three primes (Theorem 2.1, Theorem B)**: $|G|$ is divisible by at most three distinct primes, and when three primes divide $|G|$, $G$ is a direct product of a cyclic Sylow subgroup and a minimal non-abelian complement.
2. **Exactly two primes (Lemmas 3.1–3.4, Theorem C)**: $G$ belongs to one of four explicit families (direct product of a cyclic Sylow subgroup with a minimal non-abelian Sylow subgroup; semidirect product of a homocyclic or cyclic-times-elementary-abelian normal Sylow $p$-subgroup by a cyclic Sylow $q$-subgroup with irreducible action; or semidirect product of a special normal Sylow $q$-subgroup by a non-normal cyclic Sylow $p$-subgroup).
3. **Finite $p$-groups (Theorems 4.1, D, 4.2, Lemmas 4.3–4.6, Theorem E, Corollary 4.7)**: Every non-abelian exponent-critical $p$-group is $2$-generated of derived length $2$ and splits into Type $\mathcal{B}$ (more than one abelian maximal subgroup, characterized as $2$-generated with $|P'| = p$, with explicit canonical presentations) and Type $\mathcal{A}$ (unique abelian maximal subgroup, realized as quotients $U / N$ of a universal semidirect product $U = W \rtimes \langle b_0 \rangle$ for $N \in \mathcal{N}$).

## Supporting Reusable Library Modules

Two paper-independent finite group theory modules were added to `PaperLib/` and proved under standard Lean axioms:

- `PaperLib.GroupTheory.Finite.MinimalNonAbelian`: Core-free abelian maximal subgroups as cyclic Frobenius complements and Miller–Moreno minimal non-abelian groups (`Group.IsMinimalNonAbelian`), including solvability (via Herstein's theorem in `PaperLib.GroupTheory.SubgroupCover.Splitting`), nilpotency equivalences, and the prime-divisor bound $|\pi(|G|)| \le 2$.
- `PaperLib.GroupTheory.PGroup.CoprimeCritical`: Automorphism-invariant, centralized, and irreducible subgroup actions (`Subgroup.IsAutInvariant`, `Subgroup.IsAutCentralized`, `Subgroup.IsIrreducibleAutAction`) and Philip Hall's theorem (Gorenstein, *Finite Groups*, Theorem 5.3.7) that a finite $q$-group admitting a nontrivial coprime automorphism action centralizing every proper invariant subgroup is special with irreducible action on $Q / Q'$, together with internal conjugation corollaries on `Subgroup.conjNormalHom`.

## Module Map

All declarations for this paper live inside `namespace Papers.arxiv_2401_07834` and are re-exported by `Papers/arxiv_2401_07834.lean`:

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2401_07834/Defs.lean` | Definitions 1.1–1.2 (`IsExponentCritical`, `IsPWitness`), Type $\mathcal{A}$ / $\mathcal{B}$ (`IsTypeA`, `IsTypeB`), Section 1 observations (including solvability via Herstein's theorem), $D_{16}$ and $D_{24}$ examples |
| `Papers/arxiv_2401_07834/ThreePrimes.lean` | Section 2: Theorem A, Theorem 2.1, Theorem B, and $C_5 \times S_3$ witness |
| `Papers/arxiv_2401_07834/TwoPrimesConverse.lean` | Section 3: Family (i)–(iv) definitions (`IsTwoPrimeFamilyI`–`IV`) and Lemmas 3.1–3.4 |
| `Papers/arxiv_2401_07834/TwoPrimesPartI.lean` | Section 3 Part I: normal Sylow $p$-subgroup classification into Families (i)–(iii) |
| `Papers/arxiv_2401_07834/TwoPrimes.lean` | Section 3 Part II (via Burnside transfer and Hall's Theorem 5.3.7), Theorem C, and concrete witnesses for all four families |
| `Papers/arxiv_2401_07834/ClassTwoPresentationDefs.lean` | Section 4: presented $2$-generated class-$2$ $p$-groups `ClassTwoPresentedGroup p α β ρ σ`, universal lift, normal form, cardinality $p^{\alpha+\beta+1}$ |
| `Papers/arxiv_2401_07834/ClassTwoPresentationBase.lean` | Section 4: derived subgroup, abelianization, exponents, canonical odd/$2$-group parameter predicates (`IsOddClassTwoParam`, `IsTwoClassTwoParam`), and pairwise non-isomorphism |
| `Papers/arxiv_2401_07834/ClassTwoPresentation.lean` | Section 4: existence and uniqueness of canonical class-$2$ presentations for $2$-generated $p$-groups with $|P'| = p$ |
| `Papers/arxiv_2401_07834/PGroupsTypeB.lean` | Section 4: Theorem 4.1, Theorem D, Theorem 4.2, and $D_8, Q_8$ witnesses |
| `Papers/arxiv_2401_07834/RightCommutator.lean` | Section 4: right-handed iterated commutators (`rightComm`, `iterRightComm`) and Lemma 4.4 |
| `Papers/arxiv_2401_07834/UniversalGroupBase.lean` | Section 4: Definition 1.3 ($W, \phi, U, D, \mathcal{N}$), Lemma 4.5, and Lemma 4.6(i),(ii),(iv)–(vi) |
| `Papers/arxiv_2401_07834/UniversalGroup.lean` | Section 4: Lemma 4.6(iii),(vi),(vii) (presentation of $U$ and minimal normal subgroup in $U'$) and Eq. (4.4) element-order bound in $U / D$ |
| `Papers/arxiv_2401_07834/PGroupsTypeA.lean` | Section 4: Lemma 4.3, Theorem E(i)–(iii), amended Corollary 4.7 with $(2, 2)$ counterexample, and $D_{16}, U(3,2)/D(3,2)$ witnesses |
| `Papers/arxiv_2401_07834.lean` | Umbrella re-exporting all 13 modules |

## Statement Mapping

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2401_07834.*`) |
| --- | --- |
| Definition 1.1 (lines 45–47) | `IsExponentCritical`, `properNonAbelianExpLcm` |
| Examples $D_{16}, D_{24}$ (line 48) | `isExponentCritical_dihedralGroup_eight`, `not_isExponentCritical_dihedralGroup_twelve` |
| Section 1 observations (lines 50–54) | `properExpLcm_ne_exponent_iff`, `isExponentCritical_iff_nontrivial_of_isMulCommutative`, `isExponentCritical_of_isMinimalNonAbelian`, `exists_abelian_isCoatom_of_isExponentCritical`, `isSolvable_of_isExponentCritical` |
| Definition 1.2 & remark (lines 72–76) | `IsPWitness`, `isExponentCritical_iff_exists_prime_no_pWitness` |
| Type $\mathcal{A}$ / Type $\mathcal{B}$ (line 89) | `IsTypeA`, `IsTypeB`, `not_isTypeA_and_isTypeB`, `isTypeA_or_isTypeB_of_isExponentCritical` |
| Theorem A (lines 60–62, 141–144) | `card_primeFactors_le_three_of_isExponentCritical` |
| Theorem 2.1 (lines 147–152) | `exists_central_cyclic_sylow_and_all_sylow_abelian_of_three_primes` |
| Theorem B (lines 66–68, 156–160) | `isExponentCritical_iff_directProduct_of_three_primes`, `exists_mulEquiv_prod_cyclic_sylow_minimalNonAbelian_of_three_primes` |
| Lemmas 3.1–3.4 (lines 166–202) | `isExponentCritical_of_isTwoPrimeFamilyI`, `isExponentCritical_of_isTwoPrimeFamilyII`, `isExponentCritical_of_isTwoPrimeFamilyIII`, `isExponentCritical_of_isTwoPrimeFamilyIV` |
| Theorem C (lines 77–85, 206–247) | `twoPrimes_classification_of_no_pWitness`, `twoPrimes_iff_families`, `twoPrimes_classification`, `isExponentCritical_twoPrimes_iff` |
| Theorem 4.1 (lines 256–264) | `exists_twoGen_maxOrder_and_derivedLength_two` |
| Theorem D (lines 91–93, 267–272) | `isTypeB_iff_twoGen_and_card_commutator_eq_prime` |
| Theorem 4.2 (lines 276–310) | `exists_mulEquiv_classTwoPresentedGroup_of_isTypeB`, `existsUnique_oddClassTwoParam_mulEquiv_of_isTypeB`, `existsUnique_twoClassTwoParam_mulEquiv_of_isTypeB` |
| Lemma 4.3 (lines 314–330) | `isTypeA_maximal_abelian_normal_contains_maxOrder`, `isTypeA_maximal_isComplement_cyclic_prod`, `isTypeA_maximal_mulEquiv_cyclic_prod`, `isTypeA_commutator_abelian_exponent_dvd` |
| Lemma 4.4 (lines 332–385) | `abelianMaximalCommHom`, `mul_pow_eq_of_isCoatom`, `conj_pow_eq_of_isCoatom`, `iterRightComm_prime_eq_of_isCoatom` |
| Definition 1.3 (lines 97–121) | `UniversalBaseW`, `universalAutPhi`, `UniversalGroupU`, `universalSubgroupD`, `universalNormalSetN` |
| Lemma 4.5 (lines 389–400) | `orderOf_universalAutPhi` |
| Lemma 4.6 (lines 402–435) | `uGenA_eq_iterRightComm`, `closure_uGenA_zero_uGenB`, `natCard_universalGroupU`, `presentedUniversalGroupUEquiv`, `derivedLength_universalGroupU`, `isCoatom_universalMaximalM`, `commutator_universalGroupU_eq_closure_uGenA`, `exponent_commutator_universalGroupU`, `natCard_commutator_universalGroupU`, `frattini_universalGroupU_eq_closure`, `iterRightComm_pow_mem_of_normal_le_commutator` |
| Theorem E (lines 123–130, 437–495) | `exists_mem_universalNormalSetN_mulEquiv_of_isTypeA`, `isExponentCritical_quotient_of_mem_universalNormalSetN`, `not_exists_isTypeA_two_exponent_four`, `isTypeA_quotient_of_mem_universalNormalSetN` |
| Corollary 4.7 (lines 496–501) | `exists_unique_largest_isTypeA`, `natCard_le_of_isTypeA` (repaired; see `## Formalization Notes`) |
