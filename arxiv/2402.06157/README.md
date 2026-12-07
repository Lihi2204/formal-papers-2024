# Formalization of `arXiv:2402.06157`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> David G. Costanzo, Mark L. Lewis, Stefano Schmidt, Eyob Tsegaye, Gabe Udell,
> *Characterizing finite groups whose enhanced power graphs have universal vertices*,
> arXiv:2402.06157 (2024).

## Formalization Notes

The notes below record statement discrepancies and minor slips observed in the LaTeX source
(`main.tex`, `arXiv:2402.06157`) during formalization in Lean 4.

### 1. Omitted non-cyclicity hypothesis in Theorem B and Theorem 3.2

- **Source location**: `main.tex` (`arXiv:2402.06157`),
  Theorem B (`\label{Main 2}`, lines 73–75) and Theorem 3.2 (`\label{pqdiameter2}`, lines 210–213).
- **Note**: Theorem B states that for distinct primes $p$ and $q$ and a finite
  $\{p, q\}$-group $G$, $\mathrm{diam}(\Delta(G)) = 2$ if and only if $|K(G)| > 1$; Theorem 3.2
  states that $\mathrm{diam}(\Delta(G)) = 2$ if and only if $G$ has a unique subgroup of order $p$
  or a unique subgroup of order $q$ and that subgroup is central in $G$. Neither statement
  explicitly excludes cyclic groups, even though the proof of Theorem 3.2 invokes non-cyclicity at
  line 223 (*"As $G$ is non-cyclic, we conclude that $\textnormal{diam}(\Delta(G)) = 2$"*).
- **Counterexample**: Let $G = \mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z}) \cong C_6$ with
  $p = 2$ and $q = 3$. Then $G$ is a finite $\{2, 3\}$-group with $2 \mid |G|$ and $3 \mid |G|$,
  $|K(G)| = 6 > 1$, and $G$ has unique central subgroups of orders $2$ and $3$; however, $\Delta(G)$
  is the complete graph on $5$ vertices, so $\mathrm{diam}(\Delta(G)) = 1 \neq 2$.
- **Formalization**:
  - Concrete counterexample and universe-polymorphic refutations in
    `Papers/arxiv_2402_06157/PQGroups.lean`:
    `Papers.arxiv_2402_06157.counterexample_cyclic_pqGroup_zmod_six`,
    `Papers.arxiv_2402_06157.not_theorem_three_two_without_noncyclic`, and
    `Papers.arxiv_2402_06157.not_theorem_B_without_noncyclic`.
  - Unconditional forward implications (not requiring non-cyclicity):
    `Papers.arxiv_2402_06157.unique_central_prime_subgroup_of_diam_enhancedPowerGraph_eq_two` and
    `Papers.arxiv_2402_06157.one_lt_card_K_of_diam_enhancedPowerGraph_eq_two`.
  - Sharp repaired equivalences under $\neg \mathrm{IsCyclic}(G)$:
    `Papers.arxiv_2402_06157.diam_enhancedPowerGraph_eq_two_iff_unique_central_prime_subgroup`,
    `Papers.arxiv_2402_06157.diam_enhancedPowerGraph_eq_two_iff_one_lt_card_K`, and
    `Papers.arxiv_2402_06157.diam_enhancedPowerGraph_eq_two_iff_exists_isUniversal`.
  - Unconditional full dichotomy for all finite $\{p, q\}$-groups:
    `Papers.arxiv_2402_06157.one_lt_card_K_iff_isCyclic_or_diam_eq_two`.

### 2. Quotient group typo in the proof of Theorem A ($G / O_3(G)$ vs. $G / O_{2'}(G)$)

- **Source location**: `main.tex` (`arXiv:2402.06157`), proof of
  Theorem A (`\label{K(G) main}`, line 175).
- **Note**: In the proof of the $3 \mid |K(G)|$ subcase of case (2b), line 175 writes
  *"Because $\widetilde{\textnormal{GL}}_2(3)$ does not have a normal Sylow $2$-subgroup,
  $G/O_3(G) \cong \textnormal{SL}_2(3)$"*. While the statement of Theorem A (line 65) correctly
  concludes $G / O_{2'}(G) \cong \mathrm{SL}_2(3)$, the quotient in line 175 should likewise be
  $G / O_{2'}(G)$ rather than $G / O_3(G)$ whenever $|G|$ has odd prime factors other than $3$ (such
  as a direct factor $C_5$). Note that Lemma 2.3 applies to $G / O_{2'}(G)$, and $3$-nilpotency
  provides a normal $3$-complement $O_{3'}(G)$, whereas $O_3(G)$ need not contain $O_{\{2, 3\}'}(G)$.
- **Counterexample**: Let $G = C_5 \times (Q_8 \rtimes C_9)$ of order $360$, where $C_9$ acts on
  $Q_8$ via its order-$3$ automorphism. Then $G$ is finite and solvable with $2 \mid |K(G)|$ and
  $3 \mid |K(G)|$, and $G / O_{2'}(G) \simeq_* \mathrm{SL}(2, 3)$, whereas $|O_3(G)| = 3$ (or
  $|G / O_3(G)|$ is divisible by $5$), so $G / O_3(G) \not\simeq_* \mathrm{SL}(2, 3)$.
- **Formalization**:
  - Concrete counterexample in `Papers/arxiv_2402_06157/SolvableWitnesses.lean`:
    `Papers.arxiv_2402_06157.counterexample_pCore_three_quotient`.
  - Faithful statement and proof of the intended $G / O_{2'}(G) \simeq_* \mathrm{SL}(2, 3)$
    conclusion in `Papers/arxiv_2402_06157/SolvableCharacterization.lean`:
    `Papers.arxiv_2402_06157.quotient_piCore_mulEquiv_sl2_three_of_three_dvd_card_K`.

## Source & Attribution

- **Title**: *Characterizing finite groups whose enhanced power graphs have universal vertices*
- **Author(s)**: David G. Costanzo, Mark L. Lewis, Stefano Schmidt, Eyob Tsegaye, Gabe Udell
- **Copyright**: Copyright © 2024 David G. Costanzo, Mark L. Lewis, Stefano Schmidt, Eyob Tsegaye, Gabe Udell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.06157 (`arXiv:2402.06157v1`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, witnesses, and counterexamples in `Papers.arxiv_2402_06157`
are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero external axiomatized theorems, and zero open-conjecture
hypotheses.

- **Solvable characterization (Section 2 & Theorem A)**: Every theorem, lemma, and structural step
  from Sections 1 and 2 is proved faithfully in full generality, including the concrete matrix
  model $\widetilde{\mathrm{GL}}_2(3)$ inside $\mathrm{SL}(2, \mathbb{F}_9)$, its isoclinism
  to $\mathrm{GL}(2, 3)$, its uniqueness, the Burnside–Roquette classification, Lemma 2.1–2.3, and
  Theorem A (`dvd_card_K_iff_of_isSolvable`, `ordProj_card_K_two_eq_two_of_case_two`, and
  `quotient_piCore_mulEquiv_sl2_three_of_three_dvd_card_K`). A minor quotient typo in the proof
  text of Theorem A (`main.tex:175`) is documented and clarified via
  `counterexample_pCore_three_quotient` in `## Formalization Notes`.
- **Diameter-$2$ $\{p, q\}$-group characterization (Section 3, Theorem 3.2 & Theorem B)**:
  Theorem B and Theorem 3.2 omit the hypothesis
  $\neg \mathrm{IsCyclic}(G)$ in their printed statements (though non-cyclicity is invoked in the
  proof at `main.tex:223`). As formalized in `counterexample_cyclic_pqGroup_zmod_six`,
  `not_theorem_three_two_without_noncyclic`, and `not_theorem_B_without_noncyclic`, the stated
  equivalences fail on `Multiplicative (ZMod 6)` (diameter $1 \ne 2$). The formalization provides
  the unconditional forward implications, the sharp equivalences under `¬ IsCyclic G`, and the
  unconditional cyclic/diameter-$2$ dichotomy `one_lt_card_K_iff_isCyclic_or_diam_eq_two`; see
  `## Formalization Notes`.

## Module Map

| File | Mathematical content |
|:--- |:--- |
| [EnhancedPowerGraph.lean](Papers/arxiv_2402_06157/EnhancedPowerGraph.lean) | $\Delta(G)$ on $G \setminus \{1\}$, $K(G)$ built on `Group.cyc`, centrality/cyclicity of $K(G)$, diameter-$2$ criteria, Lemma 2.1, Burnside–Isaacs $p$-nilpotency |
| [GeneralizedQuaternion.lean](Papers/arxiv_2402_06157/GeneralizedQuaternion.lean) | `IsGeneralizedQuaternion`, `IsNormalTwoComplement`, Burnside–Roquette classification, Lemma 2.2 (`\mathrm{Aut}(Q)$ is a $2$-group for $|Q| \ge 16$) |
| [TildeGL2ThreeCore.lean](Papers/arxiv_2402_06157/TildeGL2ThreeCore.lean) | Matrix model `TildeGL2Three` $\le \mathrm{SL}(2, \mathbb{F}_9)$, cardinalities, solvability, $2'$-cores, Sylow $2$-subgroups ($Q_{16}, Q_8$), commutators |
| [TildeGL2Three.lean](Papers/arxiv_2402_06157/TildeGL2Three.lean) | `IsIsoclinic`, proof of `IsIsoclinic TildeGL2Three (GL (Fin 2) (ZMod 3))`, $|\mathrm{Aut}(Q_8)| = 24$, $\mathrm{GL}(2, 3)/Z(\mathrm{GL}(2, 3)) \simeq_* S_4$, recognition of $\mathrm{SL}(2, 3)$ and $\widetilde{\mathrm{GL}}_2(3)$ |
| [SolvableCharacterization.lean](Papers/arxiv_2402_06157/SolvableCharacterization.lean) | Lemma 2.3, uniqueness of $\widetilde{\mathrm{GL}}_2(3)$, Theorem A with $|K(G)|_2 = 2$ and $3 \mid |K(G)|$ refinement |
| [SolvableWitnesses.lean](Papers/arxiv_2402_06157/SolvableWitnesses.lean) | Intended-domain witnesses for all Theorem A branches, $\mathrm{SL}(2, 5)$ non-solvable boundary, and `counterexample_pCore_three_quotient` |
| [PQGroups.lean](Papers/arxiv_2402_06157/PQGroups.lean) | Lemma 3.1, unconditional forward bounds, sharp amended Theorem 3.2 and Theorem B, unconditional dichotomy, `Multiplicative (ZMod 6)` disproofs, and `QuaternionGroup 3` witness |
| [../arxiv-2402.06157.lean](Papers/arxiv_2402_06157/) | Root export module importing all seven paper submodules |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2402_06157`.

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Enhanced power graph $\Delta(G)$, universal vertices, $K(G)$ (lines 40, 54–56, 84) | `enhancedPowerGraph`, `K`, `isUniversal_enhancedPowerGraph_iff`, `coe_K_eq_insert_universalVerts`, `K_le_center`, `isCyclic_K` |
| Lemma 2.1 (`\label{equiv}`, lines 90–111) | `exists_unique_central_subgroup_card_prime_iff_dvd_card_K`, `existsUnique_subgroup_card_prime_and_le_center_iff_dvd_card_K` |
| Lemma 2.2 (lines 123–149) | `isPGroup_two_mulAut_of_isGeneralizedQuaternion`, `isPGroup_two_mulAut_of_sixteen_le_natCard` |
| $\widetilde{\mathrm{GL}}_2(3)$ isoclinic to $\mathrm{GL}_2(3)$ (line 116) | `TildeGL2Three`, `isIsoclinic_tildeGL2Three_gl2_three`, `nonempty_mulEquiv_tildeGL2Three_of_isIsoclinic` |
| Lemma 2.3 (`\label{generalizedqua}`, lines 153–170) | `exists_isNormalTwoComplement_or_quotient_piCore_mulEquiv_sl2_or_tildeGL2Three`, `nonempty_mulEquiv_tildeGL2Three_of_quotient_center_mulEquiv_perm_fin_four` |
| Theorem A (`\label{K(G) main}`, lines 58–69, 174–181) | `dvd_card_K_iff_of_isSolvable`, `factorization_card_K_two_eq_one_of_case_two`, `ordProj_card_K_two_eq_two_of_case_two`, `quotient_piCore_mulEquiv_sl2_three_of_three_dvd_card_K`, `one_lt_card_K_iff_exists_branch_of_isSolvable` |
| Lemma 3.1 (`\label{elementsofprimeorderinapqgroup}`, lines 192–205) | `adj_of_orderOf_eq_prime_of_diam_eq_two`, `isCyclic_closure_of_orderOf_eq_prime_of_diam_eq_two`, `commute_of_orderOf_eq_prime_of_diam_eq_two` |
| Theorem 3.2 (`\label{pqdiameter2}`, lines 210–268; see `## Formalization Notes`) | `unique_central_prime_subgroup_of_diam_enhancedPowerGraph_eq_two`, `diam_enhancedPowerGraph_eq_two_iff_unique_central_prime_subgroup`, `not_theorem_three_two_without_noncyclic` |
| Theorem B (`\label{Main 2}`, lines 73–75, 272–278; see `## Formalization Notes`) | `one_lt_card_K_of_diam_enhancedPowerGraph_eq_two`, `diam_enhancedPowerGraph_eq_two_iff_one_lt_card_K`, `diam_enhancedPowerGraph_eq_two_iff_exists_isUniversal`, `one_lt_card_K_iff_isCyclic_or_diam_eq_two`, `not_theorem_B_without_noncyclic` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2402_06157'
lake exe axioms --module 'Papers.arxiv_2402_06157'
```
