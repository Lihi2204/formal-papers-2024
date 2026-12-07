# Equivalence of Constacyclic Codes with Shift Constants of Different Orders (`arXiv:2403.04600v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Reza Dastbasteh, Farzad Padashnick, Pedro M. Crespo, Markus Grassl, and
Javad Sharafi, *Equivalence of constacyclic codes with shift constants of different orders*
([`arXiv:2403.04600v1`](https://arxiv.org/abs/2403.04600)), in `namespace Papers.arxiv_2403_04600`
under [`Papers/arxiv_2403_04600/`](Papers/arxiv_2403_04600/).

## Source & Attribution

- **Title**: *Equivalence of constacyclic codes with shift constants of different orders*
- **Author(s)**: Reza Dastbasteh, Farzad Padashnick, Pedro M. Crespo, Markus Grassl, Javad Sharafi
- **Copyright**: Copyright © 2024 Reza Dastbasteh, Farzad Padashnick, Pedro M. Crespo, Markus Grassl, Javad Sharafi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.04600 (`arXiv:2403.04600v1`); DOI: https://doi.org/10.1007/s10623-024-01512-9; arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Fidelity Notes

- **Canonical carriers**: Built directly over `TauCeti.LinearCode`, `TauCeti.IsMonomialEquivalent`,
  `TauCeti.IsConstacyclicCode`, `TauCeti.singleParityCheckCode`, `Submodule.hermitianDual`,
  `QuantumCode.IsStabilizerSubgroup`, `QuantumCode.stabilizerCodespace`,
  `QuantumCode.stabilizerMinDist`, and `cyclotomicCoset` from `Mathlib`, `TauCeti`, and
  `PaperLib`.
- **Section 5 minimum-distance hypotheses**: All algebraic statements in Section 5 (equivalence-graph
  reductions, explicit $q$-cyclotomic cosets and cardinalities, constacyclicity, exact dimensions,
  strict inclusions, intersections, splitting-field root existence, Hermitian duals, and dual
  containment) are proved without extra assumptions; in Example 5.6(1), the upper bound
  `d(C^{⊥_H}) ≤ 28` (`d ∈ {26, 28}` for the `[111, 54, d]_4` Hermitian dual) is also proved
  unconditionally via explicit weight-28 codeword certificates (`example_4_6_1_dual_minDist_le_28`).
  The code-parameter propagation theorems in [`ExamplesA.lean`](Papers/arxiv_2403_04600/ExamplesA.lean)
  and [`ExamplesB.lean`](Papers/arxiv_2403_04600/ExamplesB.lean) (retaining declaration prefixes
  `example_4_1_*`–`example_4_6_*` for Examples 5.1–5.6) take explicit minimum-distance
  lower-bound hypotheses matching the Magma-computed base code distances reported in
  `arXiv:2403.04600v1` (which exceed algebraic bounds and required multi-day to 70-CPU-year
  searches in Magma), and derive every derived classical and binary quantum parameter in Examples
  5.1–5.6 and Tables 1–2 inside Lean.
- **Unenumerated secondary codes and minor notation slip**: In Section 5, the source text notes
  in prose the existence of 56 additional classical codes (lines 793–797), further "trivially
  derived" codes (lines 906–908), and 90 additional binary quantum codes via secondary
  constructions (lines 1015–1023) without listing concrete parameters beyond Tables 1 and 2. In
  Example 5.5(3) (line 898), $\mathcal{Z}_0 \cup (0) \cup Z(37)$ is formalized with the intended
  coset `Z(0)`.
- **Construction XX distance formula discrepancy**: The source formula in Section 5 (lines 852–863)
  swaps $\delta_1$ and $\delta_2$ in the intermediate distance terms ($d_1 + \delta_1, d_2 + \delta_2$
  instead of $d_1 + \delta_2, d_2 + \delta_1$). Both the literal encoded distance formula and the
  literal existence claim are refuted under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) in [`Constructions.lean`](Papers/arxiv_2403_04600/Constructions.lean)
  (`constructionXX_literal_counterexample_direct` and
  `not_exists_binary_linearCode_length_nineteen_dim_three_dist_eleven`), and the sharp repaired
  formula (`le_hammingMinDist_constructionXXCode`, `exists_constructionXX_code_repaired`) proves
  every downstream Construction XX result (Examples 5.5(2) and 5.5(3)). See
  [Formalization Notes](#formalization-notes) for full details.

## Module and Result Map

| Module | Source Coverage (`arXiv:2403.04600v1`) | Key Declarations |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2403_04600/Defs.lean) | Sec. 1–2, Def. 2.2 (lines 121–275) | `IsIsometricEquivalent`, `AreConstacyclicFamiliesMonomiallyEquivalent`, `constacyclicCodeEquivMonicDvd`, `card_constacyclicCodes_eq_two_pow_of_nodup_irreducible`, `constacyclicRootSet`, `cyclotomicCosetMod`, `isConstacyclicCode_constacyclicCodeOfDefiningSet` |
| [`IsometricEquiv.lean`](Papers/arxiv_2403_04600/IsometricEquiv.lean) | Sec. 2, Thm. 2.3 (MacWilliams equivalence) | `isMonomialEquivalent_iff_isIsometricEquivalent`, `isMonomialEquivalent_iff_isIsometricEquivalent_fin` |
| [`ConstacyclicEquiv.lean`](Papers/arxiv_2403_04600/ConstacyclicEquiv.lean) | Sec. 2–3, Thms. 2.4, 2.5, 3.1, Cors. 3.2, 3.6, Exs. 3.3–3.5, Sec. 3 remark | `monomiallyEquivalent_of_orderOf_eq`, `diagPowEquiv`, `constacyclicQuotientAlgEquiv_mk`, `monomiallyEquivalent_pow_of_dvd_gcd`, `monomiallyEquivalent_of_orderOf_dvd`, `monomiallyEquivalent_one_of_coprime_orderOf`, `example_F5_four_two`, `example_F7_six_five`, `example_F5_Bierbrauer`, `monomiallyEquivalent_pow_mul_one`, `dvd_gcd_orderOf_pow_mul_remark` |
| [`SmallFields.lean`](Papers/arxiv_2403_04600/SmallFields.lean) | Sec. 4, Figs. 1–4, Props. 4.2 & 4.4 ($\mathbb{F}_5$ and $\mathbb{F}_7$), Exs. 4.1 & 4.3 ($n=10$ & $n=12$ counterexamples) | `equivGraph_F3_edge`, `not_equiv_zmod3_10`, `equivGraph_F4_{omega_sq,one_omega,one_omega_sq}`, `proposition_F5_2_4`, `not_equiv_zmod5_12`, `equivGraph_F5_four_one_of_gcd`, `proposition_F7` |
| [`Constructions.lean`](Papers/arxiv_2403_04600/Constructions.lean) | Sec. 5, Construction X, Construction XX (repaired bound & counterexamples), shortening/puncturing/lengthening | `constructionXCode`, `le_hammingMinDist_constructionXCode`, `exists_constructionX_code`, `constructionXXCode`, `le_hammingMinDist_constructionXXCode`, `exists_constructionXX_code_repaired`, `constructionXX_literal_counterexample_direct`, `not_exists_binary_linearCode_length_nineteen_dim_three_dist_eleven`, `exists_{subcode,lengthen,puncture,shorten}_parameters` |
| [`QuantumBridge.lean`](Papers/arxiv_2403_04600/QuantumBridge.lean) | Sec. 5, CRSS stabilizer bridge & Dastbasteh–Lisoněk Hermitian self-dual extension | `pauliSymplecticWeight_gf4SymplecticEquiv`, `symplecticPairing_gf4SymplecticEquiv`, `calderbank_quantum_code_of_hermitianDual_le`, `calderbank_quantum_code_of_isHermitianSelfDual`, `dastbasteh_lisonek_selfDual_extension` |
| [`DefiningSets.lean`](Papers/arxiv_2403_04600/DefiningSets.lean) | Sec. 2 (Rem. 2.1), Sec. 5 defining-set generator/dimension, $\mathbb{F}_4$ DFT Hermitian duals | `cyclotomicCosetMod_eq_toFinset_of_cycle`, `exists_isPrimitiveRoot_pow_eq_unit`, `finrank_constacyclicCodeOfDefiningSet`, `constacyclicCodeOfDefiningSet_strictAnti`, `hermitianDual_constacyclicCodeOfDefiningSet`, `hermitianDual_lt_constacyclicCodeOfDefiningSet` |
| [`ExamplesA.lean`](Papers/arxiv_2403_04600/ExamplesA.lean) | Sec. 5, Exs. 5.1–5.4, Table 1 (L921, L923–929, L931, L934–939), Table 2 (L1005) | `example_4_1_*`, `example_4_2_*`, `example_4_3_*`, `example_4_4_1_*`, `example_4_4_2_*` |
| [`F4PolyWitness.lean`](Papers/arxiv_2403_04600/F4PolyWitness.lean) | Sec. 5, Ex. 5.6(1) explicit $\mathbb{F}_4$ weight-28 codeword certificates | `e461_dual_minDist_le_28_of_dual_eq` |
| [`ExamplesB.lean`](Papers/arxiv_2403_04600/ExamplesB.lean) | Sec. 5, Exs. 5.5–5.6, Table 1 (L930, L932, L941–947), Table 2 (L1006–1008) | `example_4_5_1_*`, `example_4_5_2_*`, `example_4_5_3_*`, `example_4_6_1_*`, `example_4_6_1_dual_minDist_le_28`, `example_4_6_2_*` |

## Formalization Notes

Source: Reza Dastbasteh, Farzad Padashnick, Pedro M. Crespo, Markus Grassl, and Javad Sharafi,
*Equivalence of constacyclic codes with shift constants of different orders*,
[`arXiv:2403.04600v1`](https://arxiv.org/abs/2403.04600)
(`Equivalence_of_constacyclic_codes_with_shift_constants_of_different_orders.tex`).

### Construction XX Minimum-Distance Formula (Section 5, lines 852–863)

#### Statement in the Source Preprint

In Section 5 (`Equivalence_of_constacyclic_codes_with_shift_constants_of_different_orders.tex`,
lines 852–863), given an $[n, k, d]_q$ linear code $C$ with subcodes $C_1$ ($[n, k - k_1, d_1]_q$)
and $C_2$ ($[n, k - k_2, d_2]_q$), and auxiliary codes $D_1$ ($[n_1, k_1, \delta_1]_q$) and $D_2$
($[n_2, k_2, \delta_2]_q$), Construction XX is stated to produce an

$$[n + n_1 + n_2,\, k,\, \min(\delta_0, d_1 + \delta_1, d_2 + \delta_2, d + \delta_1 + \delta_2)]_q$$

linear code over $\mathbb{F}_q$, where $\delta_0 = d(C_1 \cap C_2)$.

#### Discrepancy and Counterexamples

The intermediate distance terms $d_1 + \delta_1$ and $d_2 + \delta_2$ have their auxiliary distances
$\delta_1$ and $\delta_2$ swapped relative to the underlying coset encoding:

- For a codeword $c \in C_1 \setminus C_2$, $c$ lies in the zero coset of $C / C_1$ (contributing $0$
  to the $D_1$ block) and in a nonzero coset of $C / C_2$ (contributing at least $\delta_2$ to the
  $D_2$ block), so its encoded weight is bounded below by $d_1 + \delta_2$, not $d_1 + \delta_1$.
- Symmetrically, for $c \in C_2 \setminus C_1$, the encoded weight is bounded below by
  $d_2 + \delta_1$, not $d_2 + \delta_2$.

Both the literal encoded Construction XX distance and the abstract existence claim are refuted
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
[`Papers/arxiv_2403_04600/Constructions.lean`](Papers/arxiv_2403_04600/Constructions.lean):

1. `Papers.arxiv_2403_04600.constructionXX_literal_counterexample_direct`:
   Over $\mathbb{F}_2$, taking $C = [7,3,2]_2$, $C_1 = [7,2,2]_2$, $C_2 = [7,2,4]_2$ with
   $C_1 \cap C_2 = [7,1,6]_2$, and $D_1 = [4,1,4]_2$, $D_2 = [1,1,1]_2$, the literal formula
   gives $\min(6, 2 + 4, 4 + 1, 2 + 4 + 1) = 5$, whereas the Construction XX code has exact
   minimum distance $3 < 5$.
2. `Papers.arxiv_2403_04600.not_exists_binary_linearCode_length_nineteen_dim_three_dist_eleven`:
   Over $\mathbb{F}_2$, taking $C = [12,3,6]_2$, $C_1 = [12,2,6]_2$, $C_2 = [12,1,12]_2$
   ($C_1 \cap C_2 = C_2$), and $D_1 = [5,1,5]_2$, $D_2 = [2,2,1]_2$, the literal formula yields
   $\min(12, 6 + 5, 12 + 1, 6 + 5 + 1) = 11$, yet no $[19, 3, \ge 11]_2$ binary linear code
   exists at all by the binary Plotkin bound ($7d \le 76 \implies d \le 10$), independent of the
   choice of coset isomorphisms.

#### Sharp Repair and Downstream Impact

The repaired minimum-distance bound (Alltop 1984, Theorem 1) is

$$d(E) \ge \min(\delta_0,\, d_1 + \delta_2,\, d_2 + \delta_1,\, d + \delta_1 + \delta_2),$$

proved in `Papers.arxiv_2403_04600.le_hammingMinDist_constructionXXCode` and
`Papers.arxiv_2403_04600.exists_constructionXX_code_repaired`. All downstream Construction XX
applications in the paper (Examples 5.5(2) and 5.5(3), `[60,44,10]_7` and `[76,38,22]_7`) use
symmetric subcode distances $d_1 = d_2$ and $D_1 = D_2 = [1,1,1]_7$ ($\delta_1 = \delta_2 = 1$), so
both bounds agree numerically and all downstream results hold under the repaired theorem (subject
to the explicit Magma base-code minimum-distance hypotheses documented above).
