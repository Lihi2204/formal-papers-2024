# Covering Conditions for Ideals in Semirings (`arXiv:2411.10725`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peyman Nasehpour, *"Covering conditions for ideals in semirings"*,
`arXiv:2411.10725` (updated `2025-07-08`; DOI: `10.1142/S0219498826502555`, *Journal of Algebra and
Its Applications*, 2025).

## Formalization Notes

All line numbers and theorem numbers below refer to the staged source `main.tex` of Peyman
Nasehpour, *"Covering conditions for ideals in semirings"*, `arXiv:2411.10725` (arXiv version
updated `2025-07-08`; DOI `10.1142/S0219498826502555`). Each discrepancy listed below is a minor
omission or typographic slip in the stated formulation whose intended repair matches the source
proof; every discrepancy is accompanied by a compiling Lean counterexample inside
`namespace Papers.arxiv_2411_10725`.

---

### 1. Typographic slip in Lemma 2.19 (`main.tex`, lines 378–384)

- **Source statement**: For a prime ideal $P$ of a ringoid $R$ and $a, b \notin P$, the lemma states
  that there exist $a' \in (a)$ and $b' \in (b)$ with $a'b' \notin (a)(b)$.
- **Note**: By definition of the product set $(a)(b) = \{uv : u \in (a), v \in (b)\}$, every
  element $a'b'$ with $a' \in (a)$ and $b' \in (b)$ lies in $(a)(b)$. The proof (line 383) and the
  applications in Theorem 2.20 (line 406) and Theorem 2.21 (line 414) use $a'b' \notin P$, which is
  clearly the intended conclusion.
- **Formalized counterexample**: `primeidealringoid_literal_absurd` (universal disproof in any
  ringoid) and `primeidealringoid_literal_false` (concrete witness in $\mathbb{Z}$ with $P = \{0\}$
  and $a = b = 1$) in `Papers/arxiv_2411_10725/RingoidIdeals.lean`.
- **Formalized statement**: `RingoidIdeal.IsPrime.exists_mul_notMem` in
  `Papers/arxiv_2411_10725/RingoidIdeals.lean`, concluding
  `∃ a' ∈ RingoidIdeal.principal a, ∃ b' ∈ RingoidIdeal.principal b, a' * b' ∉ P`.

---

### 2. Boundary condition $n \ge 2$ in Theorem 2.21 (`main.tex`, lines 409–415)

- **Source statement**: Let $\{P_i\}_{i=1}^n$ be a finite family of prime ideals of a ringoid $R$
  and $I$ an ideal of $R$ such that for each $i \in \mathbb{N}_n$ there exists $a_i \in I$ with
  $a_i \in P_i$ and $a_i \notin P_k$ for all $k \neq i$. Then for each $l \in \mathbb{N}_n$ there
  exists $b_l \in I$ belonging to every $P_i$ except $P_l$.
- **Note**: For $n = 1$, the hypothesis only requires $I \cap P_1 \neq \emptyset$ (since
  there is no $k \neq 1$), whereas the conclusion requires $b_1 \in I \setminus P_1$. The proof
  (line 414) constructs $b_n$ from $a_1, \dots, a_{n-1}$, which implicitly assumes $n \ge 2$ (and in
  the application to prime avoidance on line 502, Theorem 2.21 is invoked only for $n \ge 3$).
- **Formalized counterexample**: `behrens_lemma_n_one_false` in
  `Papers/arxiv_2411_10725/RingoidIdeals.lean`, witnessed on $R = \mathbb{Z}$ with $n = 1$ and
  $P_1 = I = 2\mathbb{Z}$: $a_1 = 0 \in I \cap P_1$ satisfies the hypotheses, while no
  $b_1 \in I \setminus P_1$ exists.
- **Formalized statement**: `behrens_lemma` in `Papers/arxiv_2411_10725/RingoidIdeals.lean` adds the
  boundary assumption `hn : 2 ≤ n`.

---

### 3. Boundary condition $n \ge 2$ in Example 3.4 (`main.tex`, lines 521–523)

- **Source statement**: Let $R$ be a semi-local commutative ring with $1 \neq 0$ having exactly $n$
  maximal ideals $\{\mathfrak{m}_i\}_{i=1}^n$. In the austere semiring extension $S = R \cup \{z\}$,
  set $I = (\bigcup_{i=1}^n \mathfrak{m}_i) \cup \{z\}$ and $M_i = \mathfrak{m}_i \cup \{z\}$. The
  example states that $I \subseteq \bigcup_{i=1}^n M_i$ while $I \nsubseteq M_i$ for each
  $i \in \mathbb{N}_n$.
- **Note**: When $n = 1$ (a local ring $R$, such as a field), $I = \mathfrak{m}_1 \cup \{z\}
  = M_1$, so $I \subseteq M_1$ holds. The example requires $n \ge 2$ pairwise distinct maximal
  ideals.
- **Formalized counterexample**: `nosubtractivenoPAL_n_one_false` in
  `Papers/arxiv_2411_10725/PrimeAvoidance.lean`, witnessed on $R = \mathbb{Q}$ with $n = 1$ and
  $\mathfrak{m}_1 = (0)$, where $I \le M_1$.
- **Formalized statement**: `nosubtractivenoPAL` in `Papers/arxiv_2411_10725/PrimeAvoidance.lean`
  adds `hn : 2 ≤ n` and injectivity of the family `m : Fin n → Ideal R` of maximal ideals, together
  with the concrete $n = 2$ witness `nosubtractivenoPAL_zmod6` on $\mathbb{Z}/6\mathbb{Z}$.

---

### 4. Properness of $M$-annihilator ideals in Theorem 3.7 (`main.tex`, lines 533–539)

- **Source statement**: Let $S$ be a semiring and $M$ an $S$-semimodule such that $S$ satisfies
  a.c.c. on $M$-annihilator ideals of $S$. If $I$ is an ideal of $S$ contained in a finite union of
  $M$-annihilator ideals of $S$, then $I$ is contained in a prime $M$-annihilator ideal of $S$.
- **Note**: Because $M$-annihilator ideals are defined as $\operatorname{Ann}(X)$ for
  nonempty $X \subseteq M$ (line 452), choosing $X = \{0\}$ always gives
  $S = \operatorname{Ann}(\{0\})$ as an $M$-annihilator ideal. If the covering family is allowed to
  include the improper ideal $S$, then every ideal $I$ is covered by $\{S\}$, even when $I$ is not
  contained in any proper (hence prime) $M$-annihilator ideal. In the proof (line 538), maximal
  annihilators are invoked via Theorem 2.26 (which applies to annihilators of nonzero
  subsemimodules, i.e. proper $M$-annihilator ideals).
- **Formalized counterexample**: `containedannihilatorcontainedprime_unrepaired_false` in
  `Papers/arxiv_2411_10725/PrimeAvoidance.lean`, witnessed on $S = \mathbb{Z}$,
  $M = \mathbb{Z}/2\mathbb{Z}$, $I = 3\mathbb{Z}$, and the 1-element family $A_1 =
  \operatorname{Ann}(\{0\}) = \mathbb{Z}$: $\mathbb{Z}$ satisfies a.c.c. on $M$-annihilator ideals
  (the only ones are $2\mathbb{Z}$ and $\mathbb{Z}$), $I \subseteq A_1$, yet no prime
  $M$-annihilator ideal contains $3\mathbb{Z}$.
- **Formalized statement**: `contained_proper_annihilator_union_contained_prime` in
  `Papers/arxiv_2411_10725/PrimeAvoidance.lean` requires each $M$-annihilator ideal $A_i$ in the
  finite covering to be proper (`A i ≠ ⊤`).

---

### 5. Relativized intersection in Lemma 4.1 (`main.tex`, lines 568–574)

- **Source statement**: Let $n \ge 3$, and let $I$ and $\{A_i\}_{i=1}^n$ be subtractive ideals of a
  commutative semiring $S$ such that $I \subseteq \bigcup_{i=1}^n A_i$ is efficient. Then the
  intersection of any $n - 1$ of the ideals $A_i$ coincides with $\bigcap_{i=1}^n A_i$.
- **Note**: In the proof (line 573), the author observes $I = \bigcup_{i=1}^n (I \cap A_i)$
  and assumes without loss of generality that $I = \bigcup_{i=1}^n A_i$. Replacing $A_i$ by
  $I \cap A_i$ preserves efficiency and subtractivity, so the proof establishes
  $$I \cap \bigcap_{i \neq j} A_i = I \cap \bigcap_{i=1}^n A_i$$
  for every $j$ (and $\bigcap_{i \neq j} A_i = \bigcap_{i=1}^n A_i$ when $I = \bigcup_{i=1}^n A_i$).
  When $I \subsetneq \bigcup_{i=1}^n A_i$, however, an element $x \in \bigcap_{i \neq j} A_i$ lying
  outside $I$ need not satisfy $x + a_j \in I$, and need not belong to $A_j$. Note that Theorem 4.2
  (`mccoy_finite_intersection_thm`) holds verbatim as stated, because its proof reduces
  $I \subseteq \bigcup_{i=1}^n A_i$ to $I = \bigcup_{i=1}^n (I \cap A_i)$ before invoking the lemma.
- **Formalized counterexample**: `finiteintersectionmccoy_literal_false` and
  `finiteintersectionmccoy_literal_neg` in `Papers/arxiv_2411_10725/FiniteUnions.lean`, constructed
  in the 16-element commutative ring
  $S = \mathrm{TrivSqZeroExt}(\mathbb{Z}/2\mathbb{Z}, (\mathbb{Z}/2\mathbb{Z})^3)$ (where every
  ideal is subtractive): taking $e_0, e_1, e_2$ as the standard basis of the square-zero ideal,
  $I = (e_0, e_1)$ is efficiently covered by $A_0 = (e_0, e_2)$, $A_1 = (e_1, e_2)$, and
  $A_2 = (e_0 + e_1)$, yet $e_2 \in A_0 \cap A_1$ while $e_2 \notin A_2$, so
  $A_0 \cap A_1 \neq A_0 \cap A_1 \cap A_2$.
- **Amended statements**: `mccoy_finite_intersection_eq` (assuming
  `(I : Set S) = ⋃ i, (A i : Set S)` and concluding `(⨅ i ≠ j, A i) = ⨅ i, A i`) and
  `mccoy_finite_intersection_inf` (assuming `IsEfficientCovering I A` and concluding
  `I ⊓ (⨅ i ≠ j, A i) = I ⊓ ⨅ i, A i`) in `Papers/arxiv_2411_10725/FiniteUnions.lean`.

## Source & Attribution

- **Title**: *Covering conditions for ideals in semirings*
- **Author(s)**: Peyman Nasehpour
- **Copyright**: Copyright © 2025 Peyman Nasehpour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.10725 (`arXiv:2411.10725v3`, updated `2025-07-08`); DOI: https://doi.org/10.1142/S0219498826502555; *Journal of Algebra and Its Applications* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All six sections of `main.tex` (arXiv version updated `2025-07-08`) are formalized inside
`namespace Papers.arxiv_2411_10725` and exported via `Papers/arxiv_2411_10725.lean`. Every theorem,
proposition, lemma, corollary, and formalized example is proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Five minor statement discrepancies in `main.tex` — each repaired with minimal hypotheses matching
the source proof and accompanied by a compiling Lean counterexample — are documented in
`## Formalization Notes`.

## Canonical Types Used

Statements are formulated directly on canonical types from `Mathlib` and `PaperLib`:

- **Ringoids, hemirings, semirings, and semifields**: `Distrib`, `NonUnitalNonAssocSemiring`,
  `NonAssocSemiring`, `Semiring`, `CommSemiring`, `Semifield`, `NoZeroDivisors`, `AddHom`,
  `AddMonoidHom`, `BoolSemifield` and `IsZeroSumFree` (`PaperLib.Algebra.Semimodule.Boolean`),
  `DistribLattice`, `BoundedOrder`, `LinearOrder`, `ZMod`, `TrivSqZeroExt`.
- **Ideals, subtractivity, and spectra**: `Ideal`, `Ideal.IsTwoSided`, `Ideal.IsPrime`,
  `Ideal.IsMaximal`, `Ideal.radical`, `Ideal.IsRadical`, `Ideal.IsSubtractive`
  (`PaperLib.Algebra.Semiring.BourneQuotient`), `Ideal.IsTwoSidedPrime` and
  `TwoSidedPrimeSpectrum` (`PaperLib.Algebra.Semiring.TwoSidedPrime`),
  `Ideal.IsTwoAbsorbing` (`PaperLib.RingTheory.Submodule.TwoAbsorbing`), `PrimeSpectrum`.
- **Semimodules, localization, and monoid semirings**: `Module`, `Submodule`, `Submodule.colon`,
  `Submodule.annihilator`, `nonZeroDivisors`, `Localization`, `IsLocalization`, `IsFractionRing`,
  `IsNoetherianRing`, `MonoidAlgebra`, `CancelCommMonoid`, `IsMulTorsionFree`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2411_10725.lean` | Root module re-exporting all submodules |
| `Papers/arxiv_2411_10725/Defs.lean` | Shared algebraic definitions and predicates for Sections 1–6 |
| `Papers/arxiv_2411_10725/Ringoids.lean` | Section 1: medial endomorphism ringoids, products/sums, semifield hemialgebras, Boolean cross product, polynomials/power series, Newman algebras |
| `Papers/arxiv_2411_10725/RingoidIdeals.lean` | Section 2 (part 1): ringoid ideals, intersections, sums, products, subtractive ideals, austere extension, parenthesized sums, two-ideal avoidance, annihilators, prime ideals, Behrens' lemma |
| `Papers/arxiv_2411_10725/SemiringIdeals.lean` | Section 2 (part 2): two-sided span, semiring primeness criteria, semimodule annihilators, maximal annihilators, Krull's separation lemma, semiprime and `T`-semiprime ideals |
| `Papers/arxiv_2411_10725/PrimeAvoidance.lean` | Section 3: prime avoidance for ringoids, NA-semirings, and semirings; necessity of subtractivity; annihilator coverings; Zariski-topological interpretation; Davis' prime avoidance |
| `Papers/arxiv_2411_10725/FiniteUnions.lean` | Section 4: McCoy's finite-intersection lemma and theorem, McAdam's radical ideal avoidance, McCoy's semiprime avoidance, `T`-semiprime `2`-absorbing ideal avoidance |
| `Papers/arxiv_2411_10725/CompactlyPacked.lean` | Section 5: compactly packed semirings, five-way radical-of-principal-ideal characterization, examples (bounded distributive lattices, finite chains) and non-example (`ℕ`), topological interpretation |
| `Papers/arxiv_2411_10725/ZeroDivisors.lean` | Section 6 (part 1): semimodule annihilators, radical decomposition of `Z(M)`, chain conditions and (very) few zero-divisors, Kaplansky's theorem, total quotient semirings, Kasch semirings |
| `Papers/arxiv_2411_10725/McCoyMonoid.lean` | Monoid semimodules `M[G]`, content ideals `c(f)`, extended ideals `P[G]`, Levi orderability, and McCoy's theorem for monoid semimodules |
| `Papers/arxiv_2411_10725/MonoidSemimodules.lean` | Section 6 (part 2): zero-divisors of monoid semimodules over compactly packed and Noetherian commutative semirings, plus joint intended-domain witness |

## Source Correspondence

All Lean declarations below live in `namespace Papers.arxiv_2411_10725`. Line references refer to
`main.tex` (where Section 0 is the Introduction and Sections 1–6 carry the numbered results).

### Section 1: Ringoids and some examples (lines 144–237)

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Definitions 1.4, 1.8 (lines 146, 174, 202–216) | `Distrib`, `RingoidWithZero`, `NonUnitalNonAssocSemiring`, `IsAddMedial`, `IsMulIdempotent`, `IsComplementedRingoid`, `NonAssocSemiring`, `Semiring` | `Defs.lean` |
| Proposition 1.1 (L148) | `medialEndDistrib`, `medialEndMonoid`, `medialEnd_isAddMedial`, `endomorphism_ringoid_medial_magma` | `Ringoids.lean` |
| Proposition 1.2 (L160) | `medialEndZeroRingoidWithZero`, `medialEndZeroMonoid`, `medialEndZero_isAddMedial` | `Ringoids.lean` |
| Proposition 1.3 (L170) | `prodRingoid`, `instRingoidWithZeroPi`, `RingoidDirectSum`, `instRingoidWithZeroRingoidDirectSum` | `Ringoids.lean` |
| Theorem 1.5 (L182) | `SemifieldAlgebra`, `SemifieldAlgebra.instNonUnitalNonAssocSemiring`, `finitedimensional_hemiring_over_semifield` | `Ringoids.lean` |
| Example 1.6 (L192) | `boolCrossGamma`, `BoolCrossHemiring`, `boolCross_not_assoc` | `Ringoids.lean` |
| Proposition 1.7 (L198) | `HemiringPoly`, `HemiringPowerSeries` | `Ringoids.lean` |
| Theorem 1.9 (L230) | `NewmanAlgebra`, `NewmanAlgebra.toNonAssocSemiring`, `newman_algebras_na_semirings` | `Ringoids.lean` |

### Section 2: Some remarks on ideals of ringoids (lines 238–494)

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Proposition 2.1 (L240), Corollary 2.2 (L248) & Remark 2.3 (L252) | `RingoidLeftIdeal.iInter`, `RingoidRightIdeal.iInter`, `RingoidIdeal.iInter`, `RingoidLeftIdeal.span`, `RingoidRightIdeal.span`, `RingoidIdeal.span`, `zero_mem_of_mul_zero` | `Defs.lean`, `RingoidIdeals.lean` |
| Definitions 2.4 (L256), 2.5 (L262) | `RingoidIdeal.principal`, `IsPrincipalIdealRingoid`, `IsAddMedial` | `Defs.lean` |
| Proposition 2.6 (L266) & Corollary 2.7 (L274) | `RingoidLeftIdeal.add`, `RingoidRightIdeal.add`, `RingoidIdeal.add`, `RingoidLeftIdeal.addOfAddComm`, `RingoidRightIdeal.addOfAddComm`, `RingoidIdeal.addOfAddComm` | `RingoidIdeals.lean` |
| Proposition 2.8 (L284) | `mul_subset_inter_of_right_left` | `RingoidIdeals.lean` |
| Definition 2.9 (L294) & Proposition 2.10 (L298) | `RingoidLeftIdeal.IsSubtractive`, `RingoidRightIdeal.IsSubtractive`, `RingoidIdeal.IsSubtractive`, `RingoidLeftIdeal.iInter_isSubtractive`, `RingoidRightIdeal.iInter_isSubtractive`, `RingoidIdeal.iInter_isSubtractive` | `Defs.lean`, `RingoidIdeals.lean` |
| Definition 2.11 (L306) & Proposition 2.12 (L312) | `NoZeroDivisors` (`Mathlib`), `IsZeroSumFree` (`PaperLib`), `IsLeftAustere`, `IsRightAustere`, `AustereExtension`, `austereExtension_isZeroSumFree`, `austereExtension_noZeroDivisors`, `austereExtension_isLeftAustere` | `Defs.lean`, `RingoidIdeals.lean` |
| Proposition 2.13 (L334) | `AddTree`, `parenthesizedSums`, `general_subtractivity_left`, `general_subtractivity_right`, `general_subtractivity`, `general_subtractivity_fin` | `RingoidIdeals.lean` |
| Theorem 2.14 (L344) | `avoidance_of_subtractive_leftIdeals`, `avoidance_of_subtractive_rightIdeals`, `avoidance_of_subtractive_ideals` | `RingoidIdeals.lean` |
| Theorem 2.15 (L352), Definition 2.16 (L360) & Proposition 2.17 (L364) | `leftAnnihilator`, `rightAnnihilator`, `leftAnnihilator_isSubtractive`, `rightAnnihilator_isSubtractive`, `IsLeftAnnihilatorIdeal`, `IsRightAnnihilatorIdeal`, `intersection_leftAnnihilatorIdeals`, `intersection_rightAnnihilatorIdeals` | `RingoidIdeals.lean` |
| Definition 2.18 (L374) & Lemma 2.19 (L378, see `## Formalization Notes`) | `RingoidIdeal.IsPrime`, `RingoidIdeal.IsPrime.exists_mul_notMem`, `primeidealringoid_literal_absurd`, `primeidealringoid_literal_false` | `Defs.lean`, `RingoidIdeals.lean` |
| Theorem 2.20 (L386) | `RingoidIdeal.isPrime_tfae`, `RingoidIdeal.isPrime_iff_mul_subset`, `RingoidIdeal.isPrime_iff_span_mul_subset` | `RingoidIdeals.lean` |
| Theorem 2.21 (L409, see `## Formalization Notes`) | `behrens_lemma`, `behrens_lemma_n_one_false` | `RingoidIdeals.lean` |
| Generated two-sided ideal (L421) | `twoSidedSpan`, `mem_twoSidedSpan_iff_exists_sum` | `SemiringIdeals.lean` |
| Theorem 2.23 (L423) | `isTwoSidedPrime_tfae`, `isTwoSidedPrime_iff_left_ideal_mul_le`, `isTwoSidedPrime_iff_right_ideal_image2_mul` | `SemiringIdeals.lean` |
| Proposition 2.24 (L443) | `annihilator_isTwoSided_and_isSubtractive` | `SemiringIdeals.lean` |
| Theorem 2.26 (L455) | `maximal_annihilator_isSubtractive_isTwoSidedPrime`, `maximal_proper_annihilator_isSubtractive_isTwoSidedPrime`, `maximal_proper_isModuleAnnihilatorIdeal_isSubtractive_isTwoSidedPrime` | `SemiringIdeals.lean` |
| Lemma 2.27 (L465) | `isPrime_of_maximal_disjoint`, `exists_maximal_disjoint_isPrime` | `SemiringIdeals.lean` |
| Definition 2.28 (L477), Example 2.29 (L481) & Theorem 2.30 (L487) | `IsSemiprimeIdeal`, `Ideal.IsTwoAbsorbing` (`PaperLib`), `IsTSemiprime`, `isSemiprimeIdeal_iff_ne_top_and_sq`, `isTSemiprime_of_isSemiprimeIdeal`, `isTSemiprime_iff_exists_colon_isSemiprimeIdeal` | `Defs.lean`, `SemiringIdeals.lean` |

### Section 3: Prime avoidance for ringoids (lines 495–563)

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Theorem 3.1 (L497) | `prime_avoidance_ringoid`, `prime_avoidance_ringoid_subset` | `PrimeAvoidance.lean` |
| Corollary 3.2 (L507) | `prime_avoidance_nonAssocSemiring` | `PrimeAvoidance.lean` |
| Theorem 3.3 (L513) | `prime_avoidance_semiring`, `prime_avoidance_semiring_finset`, `prime_avoidance_commSemiring` | `PrimeAvoidance.lean` |
| Example 3.4 (L521, see `## Formalization Notes`) | `nosubtractivenoPAL`, `nosubtractivenoPAL_zmod6`, `nosubtractivenoPAL_n_one_false` | `PrimeAvoidance.lean` |
| Theorem 3.7 (L533, see `## Formalization Notes`) | `contained_proper_annihilator_union_contained_prime`, `containedannihilatorcontainedprime_unrepaired_false` | `PrimeAvoidance.lean` |
| Theorem 3.8 (L545) | `principalOpen`, `prime_avoidance_topology` | `PrimeAvoidance.lean` |
| Theorem 3.9 (L553) | `davis_prime_avoidance`, `davis_prime_avoidance_commSemiring` | `PrimeAvoidance.lean` |

### Section 4: Finite unions of subtractive ideals (lines 564–614)

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Efficient covering (L112, L569) | `IsEfficientCovering` | `FiniteUnions.lean` |
| Lemma 4.1 (L568, see `## Formalization Notes`) | `mccoy_finite_intersection_eq`, `mccoy_finite_intersection_inf`, `finiteintersectionmccoy_literal_false`, `finiteintersectionmccoy_literal_neg` | `FiniteUnions.lean` |
| Theorem 4.2 (L578) | `mccoy_finite_intersection_thm`, `mccoy_finite_intersection_thm_witness` | `FiniteUnions.lean` |
| Corollary 4.3 (L593) | `mcadam_radical_ideal_avoidance`, `mcadam_radical_ideal_avoidance_of_ge_two` | `FiniteUnions.lean` |
| Corollary 4.4 (L602) | `mccoy_semiprime_avoidance`, `mccoy_semiprime_avoidance_of_ge_two` | `FiniteUnions.lean` |
| Theorem 4.5 (L607) | `semiprime_avoidance_twoAbsorbing`, `semiprime_avoidance_twoAbsorbing_span_mul`, `semiprime_avoidance_twoAbsorbing_colon` | `FiniteUnions.lean` |

### Section 5: Compactly packed semirings (lines 615–693)

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Definition 5.1 (L617) | `IsCompactlyPacked`, `isCompactlyPacked_commSemiring_iff` | `Defs.lean`, `CompactlyPacked.lean` |
| Example 5.2 (L626) | `isCompactlyPacked_of_isWeakGaussian_finite_primes`, `isCompactlyPacked_of_isPrincipalIdealSemiring`, `not_isCompactlyPacked_nat` | `CompactlyPacked.lean` |
| Theorem 5.3 (L639) | `compactlyPacked_tfae`, `isCompactlyPacked_iff_prime_eq_radical_span_singleton`, `isCompactlyPacked_iff_radical_eq_radical_span_singleton` | `CompactlyPacked.lean` |
| Proposition 5.5 (L668) | `LatticeSemiring`, `latticeSemiring_isZeroSumFree`, `latticeSemiring_isCompactlyPacked`, `latticeSemiring_bool_proper_compactlyPacked` | `CompactlyPacked.lean` |
| Proposition 5.6 (L676) | `ChainNullSemiring`, `chainNullSemiring_isCompactlyPacked`, `chainNullSemiring_fin3_proper_compactlyPacked` | `CompactlyPacked.lean` |
| Theorem 5.7 (L686) | `compactlyPacked_topology`, `compactlyPacked_topology_primeSpectrum` | `CompactlyPacked.lean` |

### Section 6: Zero-divisors of semimodules over commutative semirings (lines 694–829)

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Proposition 6.1 (L696) | `colon_bot_isSubtractive_of_commSemiring`, `colon_bot_isModuleAnnihilatorIdeal`, `iInf_colon_bot_eq_colon_bot_iUnion`, `iInf_isModuleAnnihilatorIdeal` | `ZeroDivisors.lean` |
| Proposition 6.2 (L710) | `zeroDivisors_eq_iUnion_radical_annihilator` | `ZeroDivisors.lean` |
| Theorem 6.4 (L724) | `hasVeryFewZeroDivisors_of_acc_dcc` | `ZeroDivisors.lean` |
| Corollary 6.5 (L734) | `dccOnAnnihilators_of_accOnAnnihilators`, `hasVeryFewZeroDivisors_self_of_acc` | `ZeroDivisors.lean` |
| Theorem 6.6 (L744) & Remark 6.7 (L752) | `exists_mem_classicalAss_le_of_subset_zeroDivisors`, `hasPropertyA_of_acc_dcc` | `ZeroDivisors.lean` |
| Definition 6.8 (L758) & Remark 6.9 (L762) | `HasFewZeroDivisors`, `hasFewZeroDivisors_of_hasVeryFewZeroDivisors`, `hasFewZeroDivisors_of_acc` | `Defs.lean`, `ZeroDivisors.lean` |
| Theorem 6.10 (L770) | `isSemilocal_of_hasFewZeroDivisors`, `isSemilocal_localization_of_hasFewZeroDivisors` | `ZeroDivisors.lean` |
| Theorem 6.11 (L778) | `map_colon_bot_singleton_eq_colon_bot_algebraMap`, `localization_map_colon_bot_singleton_eq` | `ZeroDivisors.lean` |
| Definition 6.12 (L790) & Corollary 6.13 (L794) | `IsKaschSemiring`, `isSemilocal_and_isKaschSemiring_and_hasVeryFewZeroDivisors_of_acc`, `localization_isSemilocal_and_isKaschSemiring_and_hasVeryFewZeroDivisors_of_acc` | `Defs.lean`, `ZeroDivisors.lean` |
| Monoid semimodules & McCoy's theorem (L806–825) | `MonoidSemimodule`, `content`, `idealExtension`, `exists_strict_linearOrder_mul`, `mccoy_monoidSemimodule`, `mccoy_monoidSemimodule_content` | `McCoyMonoid.lean` |
| Theorem 6.14 (L808) | `zeroDivisors_monoidSemimodule_of_propertyA` | `MonoidSemimodules.lean` |
| Theorem 6.15 (L818) | `zeroDivisors_monoidSemimodule_of_isNoetherianRing`, `monoidSemimodule_chainNull_fin3_witness` | `MonoidSemimodules.lean` |
