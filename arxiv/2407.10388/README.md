# Formalization of *String C-groups of order $4p^m$* (`arXiv:2407.10388`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies observed when formalizing Dong-Dong Hou, Yan-Quan Feng,
Dimitri Leemans, and Hai-Peng Qu, *String C-groups of order $4p^m$* (`arXiv:2407.10388`,
`main.tex`), in Lean 4 under standard Lean axioms.

### 1. Printed Presentation in Theorem 2 (`\label{maintheorem2}`, lines 210–211)

In the statement of Theorem 2 (`\label{maintheorem2}`, `main.tex`,
lines 207–218), for a tight non-degenerate rank-3 string C-group of order $4p^m$ and Schläfli type
$\{2p^{l_1}, p^{l_2}\}$ with $1 \le l_1 \le l_2$ and $m = l_1 + l_2$, lines 210–211 display:

$$G = (\langle x \rangle \times \langle y \rangle) \rtimes \langle \rho_0, \rho_2 \rangle = \langle \rho_0, \rho_1 = x y \rho_0, \rho_2 \rangle =$$
$$\langle x, y, \rho_0, \rho_2 \mid x^{p^{l_1}}, y^{p^{l_2}}, \rho_0^2, \rho_2^2, [x,y], [\rho_0, \rho_2], x^{\rho_0} = x, x^{\rho_2} = x^{-1}, y^{\rho_0} = y^{-1}, y^{\rho_2} = y^{-1} \rangle.$$

Comparing directly against the Section 4 derivation (`\label{sec4}`, lines 433–449) shows two
printed index swaps in lines 210–211 under the stated conjugation action
($x \in B$, $y \in D$, i.e., $x^{\rho_0} = x$, $x^{\rho_2} = x^{-1}$, $y^{\rho_0} = y^{-1}$,
$y^{\rho_2} = y^{-1}$):

1. **Middle involution $\rho_1 = x y \rho_0$ vs. $\rho_1 = x y \rho_2$**:
   Under $x^{\rho_0} = x$ and $y^{\rho_0} = y^{-1}$, one has
   $$(x y \rho_0)^2 = x y (x y)^{\rho_0} = x y x y^{-1} = x^2 \neq 1$$
   whenever $x \neq 1$, so $x y \rho_0$ is not an involution. In Section 4 (lines 438 and 449),
   the $B \times D$ branch uses $\rho_1 = x y \rho_2$ (which satisfies
   $(x y \rho_2)^2 = x y x^{-1} y^{-1} = 1$), whereas $\rho_1 = x y \rho_0$ belongs to the dual
   $C \times D$ branch ($x^{\rho_0} = x^{-1}, x^{\rho_2} = x$).

2. **Swapped cyclic exponents $x^{p^{l_1}}, y^{p^{l_2}}$ vs. $x^{p^{l_2}}, y^{p^{l_1}}$**:
   With $\rho_1 = x y \rho_2$ and the $B \times D$ conjugation action, Section 4 (lines 440–447)
   computes
   $$o(\rho_0 \rho_1) = 2 \, o(y), \qquad o(\rho_1 \rho_2) = \max\{o(x), o(y)\}, \qquad o(y) \le o(x),$$
   so $o(\rho_1 \rho_2) = o(x)$. Thus, realizing the ordered Schläfli type $\{2p^{l_1}, p^{l_2}\}$ with
   $l_1 \le l_2$ requires $o(y) = p^{l_1}$ and $o(x) = p^{l_2}$, i.e.,
   $x^{p^{l_2}} = y^{p^{l_1}} = 1$. Using $x^{p^{l_1}} = y^{p^{l_2}} = 1$ with $l_1 < l_2$ instead
   gives $o(\rho_1 \rho_2) = o(xy) = \max\{p^{l_1}, p^{l_2}\} = p^{l_2}$, hence Schläfli type
   $\{2p^{l_2}, p^{l_2}\}$, and violates the string C-group intersection property because
   $y^{p^{l_1}} \in \langle \rho_0, \rho_1 \rangle \cap \langle \rho_1, \rho_2 \rangle \setminus \langle \rho_1 \rangle$.

#### Counterexamples and Amended Form in Lean

Both discrepancies are formalized as explicit counterexamples on `TightStringCGroup 3 2 1`
(defined in `TightFamily.lean`; order $4 \cdot 3^3 = 108$, parameters $p = 3, l_1 = 1, l_2 = 2$) in
`Papers/arxiv_2407_10388/Section4.lean`:

- `Papers.arxiv_2407_10388.erratum_maintheorem2_literal_not_involution` verifies that for
  $x = \mathtt{tightX}\,3\,2\,1$ (order $3^1$) and $y = \mathtt{tightY}\,3\,2\,1$ (order $3^2$)
  with $x^{\rho_0} = x, x^{\rho_2} = x^{-1}, y^{\rho_0} = y^{-1}, y^{\rho_2} = y^{-1}$, the
  literal generator $\rho_1^{\mathrm{lit}} = x y \rho_0$ satisfies $(\rho_1^{\mathrm{lit}})^2 \neq 1$
  and `¬ Group.IsStringCGroup ![r₀, r₁_lit, r₂]`.
- `Papers.arxiv_2407_10388.erratum_maintheorem2_swapped_exp_not_stringCGroup` verifies that
  with $\rho_1 = x y \rho_2$ and swapped exponents $x^{3^1} = y^{3^2} = 1$, the resulting triple
  has Schläfli type $\{18, 9\}$, satisfies
  $\langle \rho_0, \rho_1 \rangle \cap \langle \rho_1, \rho_2 \rangle \neq \langle \rho_1 \rangle$
  (containing $y^3$), and fails `Group.IsStringCGroup`.

The repaired presentation uses `TightStringCGroup p l₁ l₂` with $x^{p^{l_2}} = 1$,
$y^{p^{l_1}} = 1$, $1 \le l_1 \le l_2$, and $\rho_1 = x y \rho_2$ (or the dual $C \times D$ form
with $\rho_1 = x y \rho_0$), proved to form a tight non-degenerate rank-3 string C-group of
Schläfli type $\{2p^{l_1}, p^{l_2}\}$ in `isTightStringCGroup_tightTuple`,
`isNondegenerateStringCGroup_tightTuple` (`TightFamily.lean`), `maintheorem2`, and
`tightStringCGroup_unique` (`Section4.lean`).

## Source & Attribution

- **Title**: *String C-groups of order $4p^m$*
- **Author(s)**: Dong-Dong Hou, Yan-Quan Feng, Dimitri Leemans, Hai-Peng Qu
- **Copyright**: Copyright © 2025 Dong-Dong Hou, Yan-Quan Feng, Dimitri Leemans, Hai-Peng Qu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.10388 (`arXiv:2407.10388v1`); DOI: https://doi.org/10.1080/00927872.2025.2459858; Communications in Algebra (Rank #239)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, constructions, and theorems in
`main.tex` (`arXiv:2407.10388`) are formalized in Lean 4 under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms
or `sorry`s:

- **Section 2 (Background)**: Proposition `\label{intersection}` is provided via
  `Group.isStringCGroup_fin_three_iff` (from `PaperLib.GroupTheory.StringCGroup.RankThree`),
  and commutator identities, Burnside's basis theorem, eigenspace decompositions under involutive automorphisms, Sylow's third theorem,
  and binomial identities are formalized in `GroupPrelims.lean`.
- **Section 3 (Theorem 1)**: Sylow $p$-subgroup normality, semidirect product decomposition
  $P \rtimes \langle \rho_0, \rho_2 \rangle \simeq^* G$, Schläfli-type divisibility up to
  duality, and rank $d(P) = 2$ (`maintheorem`) are proved in `Section3.lean`.
- **Section 4 (Theorem 2 & Classification)**: Tightness $\iff$ abelian Sylow $p$-subgroup,
  explicit canonical family `TightStringCGroup p l₁ l₂` $\simeq^* (C_{p^{l_1}} \times
  C_{p^{l_2}}) \rtimes (C_2 \times C_2)$, presentation universal property, and ordered/duality
  uniqueness (`maintheorem2`, `tightStringCGroup_unique`) are proved across `TightFamily.lean`,
  `TightPresentation.lean`, `AbelianSylowTight.lean`, and `Section4.lean`. In particular, the
  converse implication (`isMulCommutative_of_isTightStringCGroup`) is proved directly without
  external axioms. Two printed index swaps in lines 210–211 of `main.tex` are documented with
  explicit counterexamples in `## Formalization Notes`.
- **Section 5 (Theorems 3 & 4)**: The maximal-class $p$-group `MaximalClassPGroup p m` of
  order $p^m$ ($p$ odd prime, $m \ge 3$), its Hughes subgroup characterization, Lemma 1, the Klein-four automorphism subgroup $\langle \sigma, \tau \rangle$
  (Table 1 `\label{tableU}`), and the infinite family `Section5Group p m hp` of nonabelian-Sylow
  string C-groups of order $4p^m$ and Schläfli type $\{p, 2p\}$ (`maintheorem4`, `maintheorem3`)
  are formalized across `MaximalClassConstruction.lean`, `Section5Lemma1.lean`,
  `Section5Automorphisms.lean`, and `Section5.lean`.

Empirical group-count statistics mentioned in the introductory prose of `main.tex` (lines
229–234, citing Magma/Conder counts for groups of order at most $2000$) are non-theorem
background commentary outside the mathematical claims.

## Module Map

| File | Contents & Main Declarations |
|:--- |:--- |
| [`../arxiv-2407.10388.lean`](Papers/arxiv_2407_10388/) | Root umbrella re-exporting all paper modules |
| [`GroupPrelims.lean`](Papers/arxiv_2407_10388/GroupPrelims.lean) | `rightConj`, `invCommutator`, Burnside basis, eigenspaces, Sylow III, `binom`, `isMulCommutative_of_zpowers_mul_aut` |
| [`Section3.lean`](Papers/arxiv_2407_10388/Section3.lean) | `sylow_normal_of_natCard_eq_four_mul_prime_pow`, `sylow_semidirect_closure_zero_two`, `schlafliType_dvd_dualTuple_of_natCard_eq_four_mul_prime_pow`, `sylow_rank_eq_two_of_natCard_eq_four_mul_prime_pow`, `maintheorem` |
| [`TightFamily.lean`](Papers/arxiv_2407_10388/TightFamily.lean) | `tightAction`, `TightStringCGroup`, `tightTuple`, `isTightStringCGroup_tightTuple`, `isNondegenerateStringCGroup_tightTuple`, `tightStringCGroup_mulEquiv_prod` |
| [`TightPresentation.lean`](Papers/arxiv_2407_10388/TightPresentation.lean) | `stringCGroupIso_tightTuple_of_presentation`, Sylow and centralizer support lemmas |
| [`AbelianSylowTight.lean`](Papers/arxiv_2407_10388/AbelianSylowTight.lean) | `isTightStringCGroup_and_exists_tightTuple_of_isMulCommutative` |
| [`Section4.lean`](Papers/arxiv_2407_10388/Section4.lean) | `isMulCommutative_of_isTightStringCGroup`, `maintheorem2`, `tightStringCGroup_iso_of_schlafliType`, `tightStringCGroup_unique`, `erratum_maintheorem2_*` |
| [`MaximalClassConstruction.lean`](Papers/arxiv_2407_10388/MaximalClassConstruction.lean) | `MaximalClassPGroup`, `mcGenS`, `mcBeta`, `mcSeq`, `mcMaximalAbelian`, `hughesSubgroup`, `mcMulAutIdRight`, `mcMulAutInvRight` |
| [`Section5Lemma1.lean`](Papers/arxiv_2407_10388/Section5Lemma1.lean) | `mcAbelianSeq`, `rightConj_mcSeq_mcBeta_one_sub`, `map_mcSeq_of_eq_mcGenS_zero_mcBeta_inv`, `lemma1` |
| [`Section5Automorphisms.lean`](Papers/arxiv_2407_10388/Section5Automorphisms.lean) | `tauAut`, `mcSigmaEnd`, `sigmaAut`, `section5AutSubgroup`, `section5AutMulEquiv`, `isKleinFour_section5AutSubgroup` |
| [`Section5.lean`](Papers/arxiv_2407_10388/Section5.lean) | `Section5Group`, `section5Tuple`, `section5Sylow`, `not_isMulCommutative_section5Sylow`, `maintheorem4`, `maintheorem3` |

## Source Correspondence

| Compiled TeX label / lines (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| `\label{intersection}` (lines 246–248) | `Group.isStringCGroup_fin_three_iff` (upstream `PaperLib`) |
| `\label{commutator}` (lines 257–264) | `rightConj`, `invCommutator`, `invCommutator_mul_left`, `invCommutator_mul_right`, `rightConj_invCommutator_inv_*` |
| `\label{burnside}` (lines 269–278) | `burnside_quotient_frattini_equiv`, `burnside_frattini_le_of_elementary_abelian`, `burnside_minimal_generating_card`, `burnside_rank_eq` |
| `\label{Abeliangroupwithinvolutationauto}` (lines 280–296) | `fixedProdInvertedEquivOfOrderTwo`, `fixedProdInvertedEquiv`, `fourEigenEquiv`, `rank_eq_sum_eigenSubgroup` |
| `\label{sylow}` (lines 299–305) | `sylow_third_theorem`, `sylow_natCard_eq`, `sylow_index_eq` |
| `\label{enumeration}` (lines 309–318) | `binom`, `binom_of_neg`, `binom_symm_nat`, `binom_add_two_add_one`, `binom_mul_binom_nat`, `alternating_sum_binom_nat` |
| `\label{maintheorem}`, `\label{sec3}` (lines 196–203, 320–381) | `maintheorem`, `sylow_normal_of_natCard_eq_four_mul_prime_pow`, `sylow_semidirect_closure_zero_two`, `schlafliType_dvd_dualTuple_of_natCard_eq_four_mul_prime_pow`, `sylow_rank_eq_two_of_natCard_eq_four_mul_prime_pow` |
| `\label{maintheorem2}`, `\label{sec4}` (lines 207–218, 387–455) | `maintheorem2`, `TightStringCGroup`, `tightTuple`, `stringCGroupIso_tightTuple_of_presentation`, `isTightStringCGroup_and_exists_tightTuple_of_isMulCommutative`, `isMulCommutative_of_isTightStringCGroup`, `tightStringCGroup_unique` |
| `\label{sec5}` construction (lines 457–487, 500–505) | `MaximalClassPGroup`, `natCard_maximalClassPGroup`, `mcMaximalAbelian`, `hughesSubgroup`, `hughesSubgroup_eq_mcMaximalAbelian_of_two_le_mcExpBase`, `orderOf_eq_prime_of_notMem_mcMaximalAbelian` |
| `\label{lemma1}` (lines 509–546) | `rightConj_mcSeq_mcBeta_one_sub`, `map_mcSeq_of_eq_mcGenS_zero_mcBeta_inv`, `lemma1` |
| Unnamed Lemma & `\label{tableU}` (lines 548–662) | `tauAut`, `mcSigmaEnd`, `mcShiftHom_mcSigmaEnd_mcShiftHom`, `sigmaAut`, `section5AutMulEquiv`, `isKleinFour_section5AutSubgroup` |
| `\label{maintheorem4}`, `\label{maintheorem3}` (lines 492–496, 666–687, 223–225) | `Section5Group`, `section5Tuple`, `section5Sylow`, `not_isMulCommutative_section5Sylow`, `maintheorem4`, `maintheorem3` |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via scoped
`lake build`, `lake exe runLinter --no-build`,
`lake exe module-system 'Papers.arxiv_2407_10388'`, and `lake exe axioms --module 'Papers.arxiv_2407_10388'`.
