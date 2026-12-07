# A Universal Property of the Spectrum of a Ring and the Semiring of its Ideals

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of William Bernardoni, *"A Universal Property of the Spectrum of a Ring and
the Semiring of its Ideals"*, `arXiv:2404.10937v1` (submitted 2024-04-16).

## Formalization Notes

The notes below record statement and proof-remark discrepancies identified while formalizing
William Bernardoni, *"A Universal Property of the Spectrum of a Ring and the Semiring of its
Ideals"*, `arXiv:2404.10937v1` (`template.tex`, submitted
2024-04-16), in Lean 4 under standard Lean axioms. Every item below is accompanied by a compiling
counterexample on the commutative principal ideal domain $R = \mathbb{Z}$ in
`Papers/arxiv-2404.10937/Errata.lean` together with the amended statement proved in the
main modules.

---

### 1. Infinitary Idempotence in Complete Idempotent Semirings

- **Compiled source location (`arXiv:2404.10937v1`)**:
  - Section 2.1, Definition of *complete semiring* (`template.tex`, lines 306–324);
  - Section 4, proof of Theorem 4.12 (`template.tex`, line 735:
    $\sum_{x \in J} \gamma = \gamma$);
  - Section 4, factoring theorem for $N : I(R) \to \Gamma$ (`template.tex`, lines 755–757) and
    Corollary 4.14 (`template.tex`, lines 790–794).
- **Note**:
  The completeness definition (`template.tex`, lines 306–317) axiomatizes an infinitary sum
  operator $\sum_{i \in I} b_i$ via empty sums, singletons, binary sums, disjoint-partition
  associativity, and two-sided distributivity of multiplication over $\sum$, and remarks on lines
  323–324 that in an additively idempotent semiring these infinitary sums are greatest lower bounds
  (meets) with respect to the canonical order $a \le b \iff a + b = a$. Finite additive idempotence
  $a + a = a$ and partition associativity do not, however, determine the value of a countably or
  arbitrarily infinite constant sum $\sum_{i \in I} a$. Without nonempty constant-sum idempotence
  ($\sum_{i \in I} a = a$ for $I \neq \emptyset$), infinitary sums need not equal greatest lower
  bounds, the step $\sum_{x \in J} \gamma = \gamma$ (`template.tex`, line 735) can fail on infinite
  ideals $J$, and $N((1)) = \sum_{x \in R} \nu(x)$ need not equal $\nu(1) = 1_\Gamma$.
- **Counterexample on $R = \mathbb{Z}$ (`Papers/arxiv-2404.10937/Errata.lean`)**:
  `ThreeElemOmegaSemiring` ($\{\omega < 1 < 0\}$ with $+ = \min$, $0_{\text{sr}} = 0$,
  $1_{\text{sr}} = 1$, and $\omega \cdot \omega = \omega \cdot 1 = \omega$) equipped with the
  support-based summation `omegaISum` (returning $\omega$ whenever $\omega$ appears or infinitely
  many nonzero terms appear, $1$ on finite nonempty sets of $1$s, and $0$ on all-zero families) is
  a commutative, totally ordered, additively idempotent semiring satisfying all partition-sum and
  distributivity axioms (`instPartitionCompleteSemiringThreeElemOmega`), yet
  `omegaISum_const_int_one` gives $\sum_{n \in \mathbb{Z}} 1 = \omega \neq 1$. For the positive
  valuation `intOmegaValuation` ($0 \mapsto 0$, $n \neq 0 \mapsto 1$), we have
  $N((1)) = \omega \neq 1 = \nu(1)$ (`omegaISum_intOmegaValuation_span_one_ne`), and no unital
  semiring homomorphism $(I(\mathbb{Z}))^{\mathrm{op}} \to \mathrm{ThreeElemOmegaSemiring}$
  commutes with $\mathbb{Z}$-indexed infima (`not_exists_ringHom_ideal_int_map_iInf_omegaISum`).
- **Formalized statement**:
  `isGLB_isum_iff_isum_const` (`Papers/arxiv-2404.10937/Errata.lean`) proves that a
  partition-complete Baker semiring has greatest-lower-bound infinitary sums
  `IsGLB (Set.range b) (isum b)` for all families $b$ if and only if nonempty constant sums are
  idempotent (`∀ {I} [Nonempty I] (a : S), isum (fun _ : I ↦ a) = a`). Accordingly,
  `IsCompleteBakerSemiring` and `IsCardCompleteBakerSemiring`
  (`Papers/arxiv-2404.10937/SemiringValuation.lean`) formulate infinitary sums directly as greatest
  lower bounds (`sInf` / `csum`), under which Theorem 4.12, the factoring
  theorem for $N$, and Corollary 4.14 hold in full generality
  (`galoisConnection_idealOfVal_valOfIdeal`, `galoisConnection_idealOfVal_cardValOfIdeal`,
  `existsUnique_completeHom_principalIdealVal`, and
  `existsUnique_cardCompleteHom_principalIdealVal` in
  `Papers/arxiv-2404.10937/PositiveValuation.lean`).

---

### 2. Non-Unit Properness in Prime Elements and Prime Filters

- **Compiled source location (`arXiv:2404.10937v1`)**:
  - Section 4, Definition of *prime element* (`template.tex`, lines 846–850) and Proposition
    4.17 (`template.tex`, lines 852–855);
  - Section 4, Definition of *prime filter* (`template.tex`, line 867), distributive-lattice
    comparison (`template.tex`, line 876), and Proposition 4.19
    (`template.tex`, lines 878–880).
- **Note**:
  Line 849 states that $p \in \Gamma$ is a prime element if $ab \ge p \implies a \ge p$ or
  $b \ge p$, without excluding elements satisfying $p \le 1_\Gamma$ (and line 867 omits
  $1_\Gamma \notin F$ from prime filters). In the semiring of ideals $I(R)$ ordered by reverse
  inclusion ($I \le J \iff J \subseteq I$), the multiplicative identity $1_{I(R)} = (1) = R$ is the
  minimum element ($1_{I(R)} \le A$ for every ideal $A$), so $p = 1_{I(R)}$ vacuously satisfies
  $ab \ge p \implies a \ge p \lor b \ge p$, whereas standard ring theory (and Section 5's
  $\tau(1) = \{\mathfrak{p} \text{ prime} : 1 \in \mathfrak{p}\} = \emptyset$, lines 995 and 1000)
  excludes the improper ideal $R$ from prime ideals and excludes $\bot = 1_\Gamma$ from join-prime
  elements of distributive lattices.
- **Counterexample on $R = \mathbb{Z}$ (`Papers/arxiv-2404.10937/Errata.lean`)**:
  `top_ideal_int_weakPrime_not_prime` proves that `OrderDual.toDual (⊤ : Ideal ℤ)` satisfies the
  unguarded condition `IsWeakSemiringPrimeElem` while `¬ (⊤ : Ideal ℤ).IsPrime`, and
  `univ_filter_ideal_int_weakPrime_not_proper` proves that the unit principal filter
  `Set.univ = principalFilter (OrderDual.toDual (⊤ : Ideal ℤ))` satisfies the unguarded
  multiplicative filter implication while `¬ IsProperFilter Set.univ` and `1 ∈ Set.univ`.
- **Formalized statement**:
  Including `¬ (p ≤ 1)` in `IsSemiringPrimeElem` and `(1 : Γ) ∉ F` in `IsPrimeFilter`
  (`Papers/arxiv-2404.10937/PrimeFilter.lean`) makes Krull's characterization for two-sided and
  commutative ideals (`isSemiringPrimeElem_twoSidedIdeal_iff`, `isSemiringPrimeElem_ideal_iff`),
  distributive-lattice `SupPrime` equivalence (`isSemiringPrimeElem_coframeSemiring_iff`),
  principal prime filter characterization (`isPrimeFilter_principalFilter_iff`), and the radical
  ideal / radical filter equivalence (`ideal_isRadical_iff_isRadicalFilter_principal`,
  `twoSidedIdeal_isSemiprime_iff_isRadicalFilter_principal`) hold unconditionally.

---

### 3. Proof Remark on Injectivity and Multiplicativity of $\gamma \mapsto I(\gamma)$

- **Compiled source location (`arXiv:2404.10937v1`)**:
  - Section 4, remark inside the proof of Theorem 4.12 (`template.tex`,
    line 727).
- **Proof-remark discrepancy**:
  In an aside inside the proof of Theorem 4.12 (whose theorem statement
  itself is unaffected), line 727 states that $\gamma \mapsto I(\gamma) = \{r \in R: \nu(r) \ge
  \gamma\}$ is a monic map and is guaranteed to be multiplicative whenever $R$ is a principal ideal
  domain or a commutative Noetherian ring. In general, however, $I(0_\Gamma)$ need not be an
  idempotent ideal even on $R = \mathbb{Z}$, and distinct elements of $\Gamma$ that are not fixed
  by the closure operator $N \circ I$ can share the same upward-level ideal.
- **Counterexample on $R = \mathbb{Z}$ (`Papers/arxiv-2404.10937/Errata.lean`)**:
  On the principal ideal domain and commutative Noetherian ring $R = \mathbb{Z}$
  (`int_isPrincipalIdealRing_and_isNoetherianRing`), the positive valuation `evenBoolValuation`
  ($n \mapsto 0$ if $2 \mid n$, else $1$) into `BoolSemiring` satisfies
  $I(0 \cdot 0) = I(0) = (2) \neq (4) = I(0) \cdot I(0)$ (`evenIdealOfVal_not_mul`), and the
  positive valuation `evenThreeChainValuation` into the $3$-element coframe `CoframeSemiring
  ThreeChain` has a non-injective level-ideal map (`not_injective_evenThreeChainIdealOfVal`).
- **Impact on main results**:
  None of the theorem statements in Section 4 or Section 5 rely on this aside; Theorem
  4.12 uses only monotonicity of $I$ and $N$ together with the adjunction
  equivalence $\gamma \le N(J) \iff I(\gamma) \le J$.

## Source & Attribution

- **Title**: *A Universal Property of the Spectrum of a Ring and the Semiring of its Ideals*
- **Author(s)**: William Bernardoni
- **Copyright**: Copyright © 2024 William Bernardoni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.10937 (`arXiv:2404.10937` / `arXiv:2404.10937v1`); arXiv math.AC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every definition, proposition, theorem, corollary, and concrete example across Sections 2–5 of
`arXiv:2404.10937v1` (`template.tex`) is formalized in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatic pillars
and no conditional open-conjecture assumptions. All paper-specific declarations reside inside
`namespace Papers.arxiv_2404_10937` and are exported through `Papers/arxiv-2404.10937.lean`.

Note on conventions: Bernardoni uses the absorptive ("Baker") partial order $a \le b \iff a + b = a$
on additively idempotent semirings, opposite to Mathlib's `IdemSemiring` order $a \le b \iff a + b
= b$. We model this order via the mixin `IsBakerSemiring` (and canonical wrapper `WithBakerOrder`),
identifying the semiring of $\mathbb{Z}$-submodules, two-sided ideals, and commutative ideals with
`(Submodule ℤ R)ᵒᵈ`, `(TwoSidedIdeal R)ᵒᵈ`, and `(Ideal R)ᵒᵈ` so that $M \le N \iff N \subseteq M$,
$0 = (0)$, $1 = (1)$, and infinitary sums coincide with greatest lower bounds (`sInf` / `csum`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Section 2 (Algebraic Preliminaries: Semirings & Valuations) | `Papers/arxiv-2404.10937/SemiringValuation.lean` | Additively idempotent & Baker semirings (`1 + 1 = 1` characterization, automatic monotonicity of semiring homomorphisms), complete and $\kappa$-complete Baker semirings, coframes and closed/open topology semirings, $(\min,+)$ / $(\max,+)$ / $(\max,\times)$ tropical semirings, Boolean semiring $\mathbb{B}$, monoid powerset semirings, congruences, non-central expression and polynomial semirings $S\langle X\rangle$ and $S[X]$, generalized valuations $\nu : R \to \Gamma$, meet-of-sum identity $\nu(a) + \nu(a + b) = \nu(a) + \nu(b)$, $p$-adic valuations on $\mathbb{Q}$, and rational absolute-value / GCD valuations (`NNRatGcdSemiring`). |
| Section 3 (Universal Valuations) | `Papers/arxiv-2404.10937/UniversalValuation.lean` | Construction of the universal valuation semiring $\Gamma_R$ for any unital ring $R$, initiality in the slice category of valuations (`ValuationSliceCat`, `isInitialUniversalVal`), the additive structure theorem $\sum_{a \in A} x_a = \sum_{b \in B} x_b \iff \mathrm{Span}_{\mathbb{Z}}(A) = \mathrm{Span}_{\mathbb{Z}}(B)$ (`univVal_sum_eq_iff_span_eq`), isomorphism $\Gamma_R \cong \mathrm{SubMod}^0_{\mathbb{Z}}(R)^{\mathrm{op}}$ and complete universal property of $\mathrm{SubMod}_{\mathbb{Z}}(R)^{\mathrm{op}}$, and the $8$-element upper-triangular matrix ring $R \subseteq M_2(\mathbb{F}_2)$ (`UpperTriF2`) with its $6 \times 6$ multiplication table and $7$ Fano-plane additive lines. |
| Section 4, Part 1 (Positive Valuations, lines 616–843) | `Papers/arxiv-2404.10937/PositiveValuation.lean` | Positive valuations ($\nu(r) \ge 1_\Gamma$), positive subring $R_+$ (`positiveSubring_univVal` identifying $(\Gamma_R)_+ = \mathrm{im}(\mathbb{Z} \to R)$), $1$-comparable valuations on $\mathrm{Frac}(R)$ and equivalence with classical `ValuationRing R`, universal positive valuation semiring $\Gamma_R^+ = \Gamma_R / \langle x_r + 1 = 1 \rangle$, Galois correspondence $I(R) \dashv \Gamma$ (`galoisConnection_idealOfVal_valOfIdeal`, `galoisConnection_idealOfVal_cardValOfIdeal`), initiality of $(I(R), r \mapsto (r))$ across complete, $|R|$-complete, and Noetherian settings (`idealDualEquivUniversalPosVal`), $p$-adic closure/kernel examples on $\mathbb{Z}$, and the $5$ two-sided ideals of `UpperTriF2` with $\Gamma_R^+ \cong I(R) / \langle (j) \sim (0) \rangle$. |
| Section 4, Part 2 (Prime Elements and Filters, lines 844–893) | `Papers/arxiv-2404.10937/PrimeFilter.lean` | Prime elements of Baker semirings and Krull's characterization of two-sided and commutative prime ideals (`isSemiringPrimeElem_twoSidedIdeal_iff`, `isSemiringPrimeElem_ideal_iff`), filters, prime/radical/principal/maximal filters, equivalence of principal prime filters with prime elements (`isPrimeFilter_principalFilter_iff`), equivalence of radical/semiprime ideals with radical principal filters (`ideal_isRadical_iff_isRadicalFilter_principal`), and semiring-isomorphism invariance. |
| Section 5 (Positive, Multiplicatively Idempotent Valuations) | `Papers/arxiv-2404.10937/ZariskiSpectrum.lean` | Affine zero-locus valuation on $k[x_1,\dots,x_n]$ and Hilbert's Nullstellensatz (`affineZeroLocusVal`, `ofDual_idealOfVal_valOfIdeal_affineZeroLocusVal`), multiplicatively idempotent positive valuations and coframe equivalence, radical lower bound $\sqrt{J} \subseteq I(N(J))$, universal semiring $\Gamma_R^{\mathrm{id}}$, Zariski closed-set valuation $\tau : R \to \mathrm{Closeds}(\mathrm{Spec}(R))$ (`zariskiVal`), radical closure characterization $I(N(J)) = \sqrt{J}$ (`ofDual_idealOfVal_noethValOfIdealHom_univMulIdempPosVal`, `ofDual_idealOfVal_valOfIdeal_zariskiVal`), and initiality and coframe uniqueness of $\mathrm{Spec}(R)$ across complete, $|R|$-complete, and Noetherian rings (`existsUnique_completeHom_zariskiVal`, `existsUnique_cardCompleteHom_zariskiVal`, `univMulIdempPosValEquivZariski`, `existsUnique_ringEquiv_of_isUniversalCoframeValuation`). |
| Source Notes & Counterexamples | `Papers/arxiv-2404.10937/Errata.lean` & `## Formalization Notes` | Self-contained counterexamples on $R = \mathbb{Z}$ and equivalence theorems documenting the statement and proof-remark discrepancies noted in `## Formalization Notes`. |
