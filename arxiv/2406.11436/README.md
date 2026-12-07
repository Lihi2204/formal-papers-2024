# Wedderburn Decomposition of Commutative Semisimple Group Algebras Using the Combinatorial Nullstellensatz

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies and standing-convention clarifications encountered when formalizing Robert Christian Subroto, *Wedderburn decomposition of commutative semisimple group algebras using the Combinatorial Nullstellensatz* (`arXiv:2406.11436v2`, `CiA_paper4_v1.tex`).

### 1. Divisor-Quotient Indexing in Local Orbit Counts (Section 4.4)

- **Source location**: `CiA_paper4_v1.tex` (`arXiv:2406.11436v2`), Section 4.4, Proposition 4.10 (lines 1004–1025) and Theorem 4.11(2) (lines 1037–1041).
- **Note**: By Lemma 4.3 and Remark 4.4(2) (line 875), the stratum $\mathbb{Z}_{\vec{m}}(\vec{d})$ is in bijection with $\mathbb{Z}^*_{\vec{m}/\vec{d}}$ and has cardinality $\prod_{i=1}^n \varphi(m_i / d_i)$. In Proposition 4.10 and Theorem 4.11(2), the numerator of the local orbit count on $\mathbb{Z}_{\vec{m}}(\vec{d})$ is written as $\prod_{i=1}^n \varphi(m_i)$ rather than $\prod_{i=1}^n \varphi(m_i / d_i)$.
- **Standing-assumption counterexample**: In [`ModularOrbit.lean`](Papers/arxiv_2406_11436/ModularOrbit.lean), `Papers.arxiv_2406_11436.local_orbit_count_unedited_counterexample` checks the standing parameters $n = 2$, $\vec{m} = (5, 5)$, $q = \#\mathbb{F}_2 = 2$, and $\vec{d} = (5, 5) \in \mathrm{Div}_{(5,5)}$. The stratum $\mathbb{Z}_{(5,5)}(5, 5) = \{0\}$ consists of a single orbit of length $1$, whereas evaluating $\bigl(\prod_{i=1}^2 \varphi(m_i)\bigr) / \mathrm{lcm}_{1 \le i \le 2} \mathrm{ord}_{m_i/d_i}(q)$ yields $\varphi(5)^2 / 1 = 16 \ne 1$.
- **Amended formalization**: `Papers.arxiv_2406_11436.natCard_orbits_gcdStratum` in [`ModularOrbit.lean`](Papers/arxiv_2406_11436/ModularOrbit.lean) proves that the number of $\langle \vec{q} \rangle$-orbits in $\mathbb{Z}_{\vec{m}}(\vec{d})$ equals $\bigl(\prod_{i=1}^n \varphi(m_i / d_i)\bigr) / \mathrm{lcm}_{1 \le i \le n}\, \mathrm{ord}_{m_i/d_i}(q)$.

### 2. Mixed Divisor/Quotient Indexing in the Total Orbit Count (Section 4.4)

- **Source location**: `CiA_paper4_v1.tex` (`arXiv:2406.11436v2`), Section 4.4, Theorem 4.11(3) (lines 1042–1045).
- **Note**: Summing the local orbit counts over $\vec{d} \in \mathrm{Div}_{\vec{m}}$ yields $\sum_{\vec{d} \in \mathrm{Div}_{\vec{m}}} \frac{\prod_{i=1}^n \varphi(m_i / d_i)}{\mathrm{lcm}_{1 \le i \le n}\, \mathrm{ord}_{m_i/d_i}(q)}$, or equivalently (under the involution $\vec{d} \mapsto \vec{m} / \vec{d}$) $\sum_{\vec{d} \in \mathrm{Div}_{\vec{m}}} \frac{\prod_{i=1}^n \varphi(d_i)}{\mathrm{lcm}_{1 \le i \le n}\, \mathrm{ord}_{d_i}(q)}$. The displayed formula in Theorem 4.11(3) mixes the two indexings as $\sum_{(d_1, \dots, d_n) \in \mathrm{Div}_{\vec{m}}} \frac{\prod_{i=1}^n \varphi(d_i)}{\mathrm{lcm}_{1 \le i \le n}\, \mathrm{ord}_{m_i/d_i}(q)}$.
- **Standing-assumption counterexample**: In [`ModularOrbit.lean`](Papers/arxiv_2406_11436/ModularOrbit.lean), `Papers.arxiv_2406_11436.total_orbit_count_unedited_counterexample` evaluates $n = 2$, $\vec{m} = (5, 5)$, $q = \#\mathbb{F}_2 = 2$. The total number of $\langle \vec{2} \rangle$-orbits on $\mathbb{Z}_5 \times \mathbb{Z}_5$ is $7$ (matching Subsection 4.5, line 1122), whereas the mixed-index sum evaluates to $\frac{1}{4} + \frac{4}{4} + \frac{4}{4} + \frac{16}{1} = \frac{73}{4} \ne 7$ in $\mathbb{Q}$ (and $18 \ne 7$ under natural-number division).
- **Amended formalization**: `Papers.arxiv_2406_11436.natCard_orbits_eq_sum_div` and `Papers.arxiv_2406_11436.natCard_orbits_eq_sum_totient_div` in [`ModularOrbit.lean`](Papers/arxiv_2406_11436/ModularOrbit.lean) prove both consistent forms of the total orbit count.

### 3. Multiplicity Numerator in the Finite-Field Wedderburn Decomposition (Section 4.4)

- **Source location**: `CiA_paper4_v1.tex` (`arXiv:2406.11436v2`), Section 4.4, Theorem 4.13 (lines 1072–1080).
- **Note**: Inheriting the numerator from Proposition 4.10, Theorem 4.13 defines $\eta_{\vec{m}/\mathbb{F}_q}(\vec{d}) := \frac{\prod_{i=1}^n \varphi(m_i)}{\nu_{\vec{m}, q}(\vec{d})}$ rather than $\frac{\prod_{i=1}^n \varphi(m_i / d_i)}{\nu_{\vec{m}/\mathbb{F}_q}(\vec{d})}$.
- **Standing-assumption counterexample**: In [`FiniteFieldWedderburn.lean`](Papers/arxiv_2406_11436/FiniteFieldWedderburn.lean), `Papers.arxiv_2406_11436.CirculantRing.finiteField_wedderburn_unedited_counterexample` verifies that for $\vec{m} = (5, 5)$, $q = \#\mathbb{F}_2 = 2$, and $\vec{d} = (5, 5)$, the multiplicity of the $\mathbb{F}_2$ factor is $1$, whereas $\prod_{i=1}^2 \varphi(5) / \nu_{(5,5)/\mathbb{F}_2}(5, 5) = 16 / 1 = 16$.
- **Amended formalization**: `Papers.arxiv_2406_11436.orbitCount`, `Papers.arxiv_2406_11436.CirculantRing.finiteFieldWedderburnEquiv`, and `Papers.arxiv_2406_11436.CirculantRing.wedderburn_finiteField` in [`FiniteFieldWedderburn.lean`](Papers/arxiv_2406_11436/FiniteFieldWedderburn.lean) state and prove the finite-field Wedderburn decomposition with $\eta_{\vec{m}/\mathbb{F}_q}(\vec{d}) = \bigl(\prod_{i=1}^n \varphi(m_i / d_i)\bigr) / \nu_{\vec{m}/\mathbb{F}_q}(\vec{d})$.

### 4. Swapped Table Rows in the Worked Example (Section 4.5)

- **Source location**: `CiA_paper4_v1.tex` (`arXiv:2406.11436v2`), Subsection 4.5, Table 1 (lines 1105–1118).
- **Note**: In Table 1 for $\mathcal{C}_{(5,5)/\mathbb{F}_2}$, the row $\vec{d} = (1, 1)$ lists $(\nu, \eta) = (1, 1)$ and the row $\vec{d} = (5, 5)$ lists $(\nu, \eta) = (4, 4)$. With $\nu_{(5,5)/\mathbb{F}_2}(\vec{d}) = \mathrm{lcm}_{1 \le i \le 2} \mathrm{ord}_{5/d_i}(2)$ and $\eta_{(5,5)/\mathbb{F}_2}(\vec{d}) = \bigl(\prod_{i=1}^2 \varphi(5/d_i)\bigr) / \nu_{(5,5)/\mathbb{F}_2}(\vec{d})$, the values at $\vec{d} = (1, 1)$ are $(\nu, \eta) = (4, 4)$ and the values at $\vec{d} = (5, 5)$ are $(\nu, \eta) = (1, 1)$. The total number of components $4 + 1 + 1 + 1 = 7$ and the decomposition $\mathcal{C}_{(5,5)/\mathbb{F}_2} \cong \mathbb{F}_2 \oplus (\mathbb{F}_{2^4})^6$ (lines 1120–1127) remain valid.
- **Formalization**: `Papers.arxiv_2406_11436.CirculantRing.workedExample_nu_eta_values`, `workedExample_num_components`, and `workedExample_wedderburnEquiv` in [`FiniteFieldWedderburn.lean`](Papers/arxiv_2406_11436/FiniteFieldWedderburn.lean) verify the exact table values, the component count $7$, and the $\mathbb{F}_2$-algebra decomposition.

### 5. Formalization Notes on Standing Assumptions

- **Section 2.2, Theorem 2.4 (lines 409–416)**: Uniqueness of the invariant-factor tuple $(m_1, \dots, m_n)$ with $m_i \mid m_{i+1}$ assumes the standard lower bound $m_i > 1$ (without which prepending $1$ produces distinct divisibility chains such as $[2]$ and $[1, 2]$ for $\mathbb{Z}/2\mathbb{Z}$; see `not_existsUnique_dvd_chain_without_one_lt` and `existsUnique_invariantFactorTuple` in [`Semisimplicity.lean`](Papers/arxiv_2406_11436/Semisimplicity.lean)).
- **Section 3, Lemma 3.1 (lines 430–440)**: When $\mathrm{char}(k) = 0$, literal integer coprimality $\gcd(m_i, 0) = 1$ holds only for $m_i = 1$, whereas $\mathcal{C}_{\vec{m}/k}$ is semisimple for all positive $m_i$ whenever each $m_i$ is invertible in $k$ (equivalently coprime to the exponential characteristic of $k$; see `isSemisimpleRing_rat_two`, `isSemisimpleRing_iff_forall_natCast_ne_zero`, and `isSemisimpleRing_iff_forall_coprime_expChar` in [`Semisimplicity.lean`](Papers/arxiv_2406_11436/Semisimplicity.lean)).

## Source & Attribution

- **Title**: *Wedderburn decomposition of commutative semisimple group algebras using the Combinatorial Nullstellensatz*
- **Author(s)**: Robert Christian Subroto
- **Copyright**: Copyright © 2024 Robert Christian Subroto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.11436 (`arXiv:2406.11436v2`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This repository formalizes the complete mathematical development of `arXiv:2406.11436v2` (Sections 1.2, 2.1–2.2, 3.1–3.3, and 4.1–4.5) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

All definitions and theorems are stated on canonical Mathlib algebraic and field-theoretic carriers (`MvPolynomial`, `Ideal.Quotient`, `AddMonoidAlgebra`, `MonoidAlgebra`, `AlgebraicClosure`, `IntermediateField`, `MulAction`, `ZMod`, `FiniteField.Extension`) and isolated inside `namespace Papers.arxiv_2406_11436`.

A small number of indexing typos and standing-assumption edge cases in `arXiv:2406.11436v2` are documented with compiling counterexamples and amended statements in `## Formalization Notes`:
- Divisor-quotient indexing $\prod_{i=1}^n \varphi(m_i / d_i)$ in the local and global orbit counts (Proposition 4.10, Theorem 4.11(2)–(3), Theorem 4.13) and swapped $(\nu, \eta)$ table entries for $(1, 1)$ and $(5, 5)$ in Subsection 4.5.
- Explicit normalization $m_i > 1$ for uniqueness in the invariant-factor decomposition (Theorem 2.4) and invertibility $(m_i : k) \ne 0$ / exponential-characteristic coprimality in characteristic $0$ (Lemma 3.1).

## Module Structure & Source Correspondence

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`CirculantRing.lean`](Papers/arxiv_2406_11436/CirculantRing.lean) | §1.2 (Ex. 1.1), §2.1 (Def. 2.1), §2.2 (Thm. 2.3) | `subrotoDegreeExample`, `cyclotomicIdeal`, `CirculantRing`, `CirculantRing.mk`, `CirculantRing.groupAlgebraEquiv`, `CirculantRing.mulGroupAlgebraEquiv` |
| [`Semisimplicity.lean`](Papers/arxiv_2406_11436/Semisimplicity.lean) | §2.1 (Prop. 2.2), §2.2 (Thm. 2.4), §3 (Lem. 3.1) | `standardRepresentatives`, `CirculantRing.monomialBasis`, `CirculantRing.finrank_eq_prod`, `existsUnique_invariantFactorTuple`, `CirculantRing.exists_algEquiv_of_finite_addCommGroup`, `CirculantRing.isSemisimpleRing_iff_forall_natCast_ne_zero`, `CirculantRing.isSemisimpleRing_iff_forall_coprime_expChar` |
| [`SplitWedderburn.lean`](Papers/arxiv_2406_11436/SplitWedderburn.lean) | §3.1 (Thm. 3.2, Lem. 3.3, Thm. 3.4) | `exists_sum_mul_prod_X_sub_C`, `CirculantRing.muSet`, `CirculantRing.vanishingSet`, `CirculantRing.vanishingSet_eq_pi_muSet`, `CirculantRing.generalSplitWedderburnEquiv`, `CirculantRing.splitWedderburnEquiv` |
| [`GaloisAction.lean`](Papers/arxiv_2406_11436/GaloisAction.lean) | §3.2 (Defs. 3.5–3.7, Rem. 3.8, Def. 3.9, Lem. 3.10, Cor. 3.11, Lems. 3.12–3.13) | `CirculantRing.cyclotomicExt`, `CirculantRing.isAbelianGalois_cyclotomicExt`, `CirculantRing.toCyclotomicExt`, `CirculantRing.range_toCyclotomicExt_eq_fixedPoints`, `CirculantRing.galois_evalExt`, `CirculantRing.prod_orbit_evalExt_mem_range`, `CirculantRing.pointField`, `CirculantRing.finrank_pointField_eq_natCard_orbit` |
| [`Wedderburn.lean`](Papers/arxiv_2406_11436/Wedderburn.lean) | §3.3 (Thm. 3.14, Lem. 3.15, Thms. 3.16–3.17, Rem. 3.18) | `CirculantRing.exists_orbitIndicator`, `CirculantRing.orbitIndicator`, `CirculantRing.exists_evalAlgClosure_eq`, `CirculantRing.IsOrbitTransversal`, `CirculantRing.exists_mvPolynomial_aeval_eq`, `CirculantRing.wedderburnEquiv`, `CirculantRing.wedderburn_decomposition`, `CirculantRing.etale_of_isSemisimpleRing` |
| [`ModularStrata.lean`](Papers/arxiv_2406_11436/ModularStrata.lean) | §4.1, §4.2 (Def. 4.1, Prop. 4.2, Lem. 4.3, Rem. 4.4), §4.3 (Def. 4.5) | `divisorTuples`, `divTuple`, `gcdStratum`, `biUnion_gcdStratum_eq_univ`, `pairwiseDisjoint_gcdStratum`, `unitsDivEquivGcdStratum`, `natCard_gcdStratum`, `qUnitTuple`, `qSubgroup`, `instMulActionQSubgroup` |
| [`ModularOrbit.lean`](Papers/arxiv_2406_11436/ModularOrbit.lean) | §4.4 (Lems. 4.8–4.9, Prop. 4.10, Thm. 4.11, Rem. 4.12) | `orbit_subset_gcdStratum`, `quotientQDivSubgroupEquivOrbits`, `orbitLength`, `natCard_orbit_gcdStratum`, `natCard_orbits_gcdStratum`, `existsUnique_divisorTuple_orbit_subset`, `natCard_orbits_eq_sum_div`, `natCard_orbits_eq_sum_totient_div`, `sum_totient_divisors_via_orbits` |
| [`FiniteFieldWedderburn.lean`](Papers/arxiv_2406_11436/FiniteFieldWedderburn.lean) | §4.3 (Thm. 4.6, Rem. 4.7), §4.4 (Thm. 4.13), §4.5 (Worked Example) | `CirculantRing.galoisEquivQSubgroup`, `CirculantRing.vanishingSetEquivPiZMod`, `CirculantRing.vanishingSetEquivPiZMod_smul`, `CirculantRing.exists_ne_vanishingSetEquivPiZMod`, `orbitCount`, `CirculantRing.finiteFieldWedderburnEquiv`, `CirculantRing.wedderburn_finiteField`, `CirculantRing.workedExample_wedderburnEquiv` |
