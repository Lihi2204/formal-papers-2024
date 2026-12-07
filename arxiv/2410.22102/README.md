# Ideal Membership Problem for Boolean Minority and Dual Discriminator

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Ideal Membership Problem for Boolean Minority and Dual
Discriminator* by Arpitha P. Bharathi and Monaldo Mastrolilli (`arXiv:2410.22102`,
DOI: `10.1137/23m1556010`, 2025), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Ideal Membership Problem for Boolean Minority and Dual Discriminator*
- **Author(s)**: Arpitha P. Bharathi, Monaldo Mastrolilli
- **Copyright**: Copyright © 2025 Arpitha P. Bharathi, Monaldo Mastrolilli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22102 (`arXiv:2410.22102v1`); DOI: https://doi.org/10.1137/23m1556010
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All declarations of the paper package reside in `namespace Papers.arxiv_2410_22102`. The
formalization covers every definition, example, remark, lemma, algorithm, theorem, and corollary
in Sections 1–4 and Appendix A of `arXiv:2410.22102` under standard Lean axioms:

1. **Preliminaries (Section 2)**: multivariate ideals, radical ideals, affine varieties, ideal
   intersections and sums (`MvPolynomial.vanishingIdeal`, `MvPolynomial.zeroLocus`), finite-domain
   constraint satisfaction problems (`Language`, `Instance`, `Instance.solutions`), minority and
   dual discriminator polymorphisms (`Cslib.Logic.IsPolymorphism`,
   `PaperLib.Polymorphism.IsMinorityOp`, `PaperLib.Polymorphism.IsDualDiscriminatorOp`), Example
   2.10 (`example_csp_solution`, `example_csp_dualDiscriminatorClosed`), combinatorial ideals over
   `ℚ` (`Instance.combinatorialIdeal`, finite-domain Strong and Weak Nullstellensatz), `lex` and
   `degLex` Gröbner bases (`MonomialOrder.IsGroebnerBasis`,
   `MonomialOrder.IsReducedGroebnerBasis`), non-uniqueness of multivariate division, Buchberger's
   S-polynomial criterion, relatively prime leading monomials, `IMP(Γ)` and `IMP_d(Γ)`, bounded-
   degree and Gröbner ideal membership proofs, `d`-truncated Gröbner bases
   (`PaperLib.MonomialOrder.IsTruncatedGroebnerBasis`,
   `PaperLib.MonomialOrder.IsTruncatedReducedGroebnerBasis`), and Remark 2.25
   (`lex_remainder_degree_unbounded`).
2. **Boolean Minority Polymorphism (Section 3 & Appendix A)**: affine `GF(2)` characterization of
   minority-closed Boolean relations (reusing
   `Cslib.Logic.PL.isPolymorphism_parity_iff_exists_affineSystem`), Gauss–Jordan RREF over `GF(2)`,
   canonical `{0, 1} → ℚ` polynomial lifts `rrefPoly` and regular expansion `regLift`, Example 3.2
   (`example_min1`), Lemma 3.3 (`lemma_groebner_lex`), Example 3.4
   (`example_groebner_lex_three_vars`), `{±1}`-character expansion and Lemma 3.5
   (`lem_q_in_boolean_terms`), Algorithm 1 (`minorityRawGB` / `minorityTruncatedGB`), Lemma 3.6
   (`lemma_C`), Theorem 3.7 (`thm_correctness_algorithm`), Theorem 1.1 (`thm_MainTheorem` —
   explicit `n^{O(d)}` Turing-machine time bound via
   `CslibFrontier.Complexity.ComputableInTimeAndSpace` and `ComputableInPolyTime`), Corollary 1.2
   (`thm_Corollary_minority` — polynomial-time membership proof computation and
   `IMPd Γ d ∈ Cslib.Complexity.P`), Appendix A worked example
   (`appendix_minority_example_verified`), and the unconditional 5-variable non-vacuity witness
   `minority_headline_nonvacuity`.
3. **Dual Discriminator Polymorphism over Arbitrary Finite Domains (Section 4)**: polynomial-time
   path-consistency closure (`stabilizePC`, `stabilizePC_exact`, `polytime_stabilizePC`),
   Baker–Pixley binary decomposability and Jeavons–Cohen–Cooper three-type binary classification
   (`PaperLib.Polymorphism.IsMajorityOp.mem_iff_pairwise_proj`,
   `PaperLib.Polymorphism.IsDualDiscriminatorOp.isBinaryPolymorphism_iff`), Algorithm 2
   (`buildPermClasses` / `cpcClasses`), Lemma 4.2 (`lem_X_CPCi_are_independent`), the `|D|!`
   distinct-column bound (`cpcColumnSplit_card_le_factorial`), bounded-dimension FGLM Gröbner basis
   computation (`fglmRun`, `fglmRun_spec`), Lemma 4.3 (`lem_GB_of_I_CPC`), Definition 4.4 (`setD`,
   `setF`, `setL`), Lemma 4.5 (`lem_red_GB_of_D_union_F`), Algorithm 3 (`dualDiscRawGB` /
   `dualDiscGB`), Theorem 4.6 (`thm_majority_maintheorem`), Theorem 1.3 (`thm_main_dualdisc` —
   polynomial time in `n` and degree bound `≤ |D|!`), Corollary 1.4 (`thm_corollary_dualdisc` —
   polynomial-time membership proof computation and `IMPd Γ d ∈ Cslib.Complexity.P`), and the
   unconditional 4-variable ternary-domain non-vacuity witness
   `dualDiscriminator_headline_nonvacuity`.

## Reusable `PaperLib` Foundations

Two general, paper-independent library modules were added under `namespace PaperLib`:

- `PaperLib/Algebra/Universal/DualDiscriminator.lean`: minority, majority, and dual
  discriminator polymorphisms, Baker–Pixley binary decomposability, the three-type classification
  of dual-discriminator-invariant binary relations, and global solvability of finite
  path-consistent majority-closed binary networks.
- `PaperLib/RingTheory/Groebner/Truncated.lean`: S-polynomial reduction for disjoint-support
  leading monomials, Gröbner bases of disjoint-variable ideal sums, finite-domain Strong and Weak
  Nullstellensatz via Lagrange indicator polynomials, and `d`-truncated (reduced) `degLex` Gröbner
  bases.

## Source-to-Lean Correspondence

| Source item | Declaration in `namespace Papers.arxiv_2410_22102` |
| :--- | :--- |
| Theorem 1.1 (`thm:MainTheorem`) | `thm_MainTheorem` |
| Corollary 1.2 (`thm:Corollary_minority`) | `thm_Corollary_minority` |
| Theorem 1.3 (`thm:main_dualdisc`) | `thm_main_dualdisc` |
| Corollary 1.4 (`thm:corollary_dualdisc`) | `thm_corollary_dualdisc` |
| Definitions 2.1–2.3, 2.5 (`def:ideal`, `def:V(I)`, `def:ideal_sum`) | `generatedIdeal`, `IsRadicalIdeal`, `affineVariety`, `idealSum` |
| Theorems 2.4, 2.7 & Corollary 2.6 (`th:ideal_intersection`, `cor:ideal_sum`, `th:ideal_sum`) | `zeroLocus_inf`, `span_finset_eq_sum_singleton`, `zeroLocus_add` |
| Definitions 2.8–2.9, 3.1, 4.1 (`def:csp`, `def:polymorph`, `def:minority`, `def:dual discriminator`) | `Relation`, `Language`, `Constraint`, `Instance`, `Instance.solutions`, `Relation.PreservedBy`, `Language.IsMinorityClosed`, `Language.IsDualDiscriminatorClosed`, `booleanMinorityOp` |
| Example 2.10 (`example:CSP`) | `example_csp_solution`, `example_csp_dualDiscriminatorClosed` |
| Section 2.3 combinatorial ideal & Nullstellensatz | `domainPolynomial`, `Instance.combinatorialIdeal`, `Instance.zeroLocus_combinatorialIdeal`, `Instance.isRadical_combinatorialIdeal`, `Instance.eq_combinatorialIdeal_of_zeroLocus_eq`, `Instance.one_mem_combinatorialIdeal_iff` |
| Section 2.4 (`th:gbprop`, `th:imp`, `th:crit`, `th:rel_prime`) | `example_nonunique_division`, `groebner_division_unique`, `groebner_mem_iff`, `buchberger_criterion`, `sPolynomial_remainder_zero_of_relPrime` |
| Section 2.5 (`def:IMP`, `def:dTruncated GB`, `rm:order`) | `IMPInput`, `IMP`, `IMPdInput`, `IMPd`, `IsMembershipProof`, `IsGroebnerMembershipProof`, `mem_combinatorialIdeal_iff_truncated_degLex`, `lex_remainder_degree_unbounded` |
| Example 3.2 (`ex:min1`) | `example_min1` |
| Lemma 3.3 (`lemma:Groebnerlex`) & Example 3.4 | `lemma_groebner_lex_rref`, `lemma_groebner_lex`, `example_groebner_lex_three_vars` |
| Lemma 3.5 (`lem:q in Boolean Terms`) | `prod_eq_boolean_term_expansion`, `lem_q_in_boolean_terms` |
| Algorithm 1 (`alg:conversion`), Lemma 3.6 (`lem:C`) & Theorem 3.7 (`thm:correctness_algorithm`) | `minorityRawGB`, `minorityTruncatedGB`, `lemma_C`, `minorityTruncatedGB_isTruncatedReducedGroebnerBasis`, `thm_correctness_algorithm` |
| Appendix A (`sec:example`, `tab:example`) | `appendix_minority_example_verified` |
| Algorithm 2 (`alg:BuildingCPC`) & Lemma 4.2 (`rem:X_CPCi are independent`) | `buildPermClasses`, `cpcClasses`, `lem_X_CPCi_are_independent`, `cpcColumnSplit_card_le_factorial` |
| Lemma 4.3 (`lem:GB of I_CPC_i`) | `allCPCRawGB`, `cpcClassIdeal`, `lem_GB_of_I_CPC` |
| Definition 4.4 (`def:DFL`) & Lemma 4.5 (`lem:red GB of D union F`) | `setD`, `setF`, `setL`, `Language.IsCompleteOrTwoFan`, `lem_red_GB_of_D_union_F` |
| Algorithm 3 (`alg:CalculatingGB`) & Theorem 4.6 (`thm:majority_maintheorem`) | `dualDiscRawGB`, `dualDiscGB`, `dualDiscGB_isGroebnerBasis`, `thm_majority_maintheorem` |
| Headline joint non-vacuity witnesses | `minority_headline_nonvacuity`, `dualDiscriminator_headline_nonvacuity` |
