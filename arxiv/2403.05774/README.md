# Formalization of arXiv:2403.05774 — *On CLT and non-CLT groups*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On CLT and non-CLT groups*
- **Author(s)**: Marius Tărnăuceanu
- **Copyright**: Copyright © 2024 Marius Tărnăuceanu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.05774 (`arXiv:2403.05774v1`); DOI: https://doi.org/10.1007/s10231-024-01450-2; Annali di Matematica Pura ed Applicata
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Source**: `main.tex` (`arXiv:2403.05774`, published as *Ann. Mat. Pura Appl.* DOI `10.1007/s10231-024-01450-2`).
- **Root umbrella**: `Papers/arxiv_2403_05774.lean` (all paper declarations live strictly inside `namespace Papers.arxiv_2403_05774`).
- **Reusable `PaperLib` modules authored**:
  - `PaperLib.GroupTheory.Finite.CLT` (reusing `Group.IsCLT`, `Group.isCLT_def`, `CommGroup.isCLT`, and `alternatingGroup.not_isCLT_fin_four` from `PaperLib.GroupTheory.SubsetProduct.GeneratingPair`)
  - `PaperLib.GroupTheory.Subgroup.IsoConjClasses`
  - `PaperLib.GroupTheory.Subgroup.FrobeniusSubgroup`
  - `PaperLib.GroupTheory.Subgroup.AffineFrobenius`
- **Upstream `PaperLib` / `TauCeti` foundations reused**:
  - `PaperLib.GroupTheory.SubsetProduct.GeneratingPair`, `PaperLib.GroupTheory.Nilpotent.{Supersolvable,FiniteSupersolvable}`, `PaperLib.GroupTheory.Finite.{Hall,Crown}`, `PaperLib.GroupTheory.PGroup.ElemAbelian`, `PaperLib.GroupTheory.SpecialLinearTwo.Subgroups`, `PaperLib.RepresentationTheory.BurnsideRing.OrbitType`, and `TauCeti.RepresentationTheory.FrobeniusGroup.{Basic,Affine}`.
- **Verification & Axioms**: All definitions, theorems, lemmas, and corollaries of the paper are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); the open problem $\lim_{n \to \infty} d_{\mathrm{CLT}}(S_n) = 0$ is stated as an explicit predicate `SymmetricGroupCLTDegreeTendstoZero : Prop` together with the unconditional subgroup-class inequalities and conditional implications.

## Mathematical Highlights

1. **CLT Groups, McLain/Hall Theorems, and Subgroup Classes (`PaperLib.GroupTheory.Finite.CLT`, `PaperLib.GroupTheory.Subgroup.IsoConjClasses`, `Defs.lean`)**:
   - Proves McLain's theorem (`Group.IsSupersolvable.isCLT`), Hall's converse theorem (`Group.isSolvable_of_forall_exists_pComplement` $\implies$ `Group.IsCLT.isSolvable`), and coprime product closure for `Group.IsCLT`, alongside `Subgroup.IsoClasses` and its comparison with `OrbitType` (with strict separation witnesses on $S_3$, $A_4$, $A_5$, and $D_8$).
   - Introduces Tărnăuceanu's subgroup-order count `subgroupOrderCount` ($D(G)$) and CLT degree `cltDegree` ($d_{\mathrm{CLT}}(G) = D(G) / \tau(|G|)$), proving Intro Bullets 1–3 ($0 < d_{\mathrm{CLT}}(G) \le 1$, $d_{\mathrm{CLT}}(G) = 1 \iff G\text{ is CLT}$, coprime product multiplicativity, and the normal-quotient inequality) and `subgroupOrderCount_le_natCard_isoClasses`.
2. **Frobenius Group Trichotomy & Prescribed Missing Composite Orders (`PaperLib.GroupTheory.Subgroup.{FrobeniusSubgroup,AffineFrobenius}`, `FrobeniusNonCLT.lean`)**:
   - Proves Frobenius's subgroup trichotomy (`Subgroup.IsFrobeniusKernel.subgroup_trichotomy`, Lemma 2.1), complement-order divisibility $|H| \mid |N| - 1$ (`Subgroup.IsFrobeniusKernel.card_dvd_sub_one`, Lemma 2.2), and affine/signed-translation Frobenius witnesses (`AGL(1, 9)` of order $72$ and its order-$18$ third-branch subgroup).
   - Separates $\text{Supersolvable} \subsetneq \text{CLT}$ via $A_4 \times C_2$, proves $\mathrm{SL}(2, \mathbb{F}_3)$ has order $24$ with no order-$12$ subgroup, proves prime-power divisors always occur as subgroup orders (`exists_subgroup_card_of_isPrimePow_of_dvd`), establishes **Theorem 1.1** (`exists_finite_solvable_not_exists_subgroup_card.{u}`) in arbitrary universe `Type u`, and verifies **Example 2.3** on $\mathrm{AGL}(1, 9) \times C_5$ of order $360$ at $d = 60$.
3. **Prime-Power Lower Bound, Classification & $(n+3)/(2n+2)$ Formula (`PrimePowerBound.lean`, `PrimePowerClassification.lean`, `PrimePowerFormula.lean`)**:
   - Proves Intro Bullet 4's lower bounds (`sum_factorization_add_two_le_subgroupOrderCount`, `sum_factorization_add_two_div_le_cltDegree`, `sum_add_two_div_prod_le_cltDegree`), characterizes equality via prime-power nontrivial proper subgroups, and classifies all equality cases into cyclic $C_{pq}$ ($p \ne q$) and irreducible $C_p^n \rtimes_\varphi C_q$ ($p \ne q$, $n \ge 1$, $\varphi \ne 1$).
   - Proves $d_{\mathrm{CLT}}(C_p^n \rtimes_\varphi C_q) = (n + 3) / (2n + 2)$ (`cltDegree_semidirectProduct_zmod_eq`) and verifies $A_4 \simeq_* C_2^2 \rtimes C_3$ ($d_{\mathrm{CLT}}(A_4) = 5/6$) and $C_6$.
4. **Dense CLT Degrees in $[0, 1]$, Corollaries & Open Problem (`SubsumDensity.lean`, `SemidirectFamily.lean`, `Density.lean`)**:
   - Proves **Lemma 3.1** (`closure_finset_sum_ge_one_eq_Ici`, `closure_finset_prod_three_mul_add_five_div_eq_Icc`) and pairwise-disjoint Dirichlet prime pairs $q_i \mid p_i + 1$.
   - Proves **Lemma 3.2** (`cltDegree_semidirect_prod_pi_zmod` $= (3n+5)/(3n+6)$, `exists_subgroup_card_semidirect_prod_pi_zmod_iff`, and explicit $\mathbb{F}_{p^2}^\times$ realization `DenseSemidirectGroup`), **Theorem 1.2** (`closure_range_cltDegree.{u}`: $\overline{\mathrm{Im}(d_{\mathrm{CLT}})} = [0, 1]$), and **Corollaries 1.3–1.4** (`not_exists_pos_lt_cltDegree.{u}`, `not_exists_lt_one_cltDegree_le_of_not_isCLT.{u}`).
   - States `SymmetricGroupCLTDegreeTendstoZero` (`def ... : Prop`) with the unconditional inequalities $d_{\mathrm{CLT}}(S_n) \le \#\mathrm{iso}(S_n)/\tau(n!) \le \#\mathrm{ccs}(S_n)/\tau(n!)$ and $S_3$ equality witness.

## Source-to-Lean Correspondence

(`main.tex` uses numbered environments without `\label` anchors.)

| Paper Item (`main.tex` lines) | Lean Module(s) | Key Declarations (`Papers.arxiv_2403_05774.*` / `PaperLib`) |
|:--- |:--- |:--- |
| Sec. 1, $\text{Supersolvable} \subsetneq \text{CLT} \subsetneq \text{Solvable}$, $A_4, \mathrm{SL}(2,3)$, prime powers (51–58) | `PaperLib.GroupTheory.Finite.CLT`, `FrobeniusNonCLT.lean` | `Group.IsSupersolvable.isCLT`, `Group.IsCLT.isSolvable`, `isCLT_alternatingGroup_fin_four_prod_zmod_two`, `not_isSupersolvable_alternatingGroup_fin_four_prod_zmod_two`, `natCard_sl_two_zmod_three`, `not_exists_subgroup_card_twelve_sl_two_zmod_three`, `not_isCLT_sl_two_zmod_three`, `exists_subgroup_card_of_isPrimePow_of_dvd` |
| Sec. 1 & 2, Theorem 1.1, Lemmas 2.1–2.2, Example 2.3 (62–64, 126–177) | `PaperLib.GroupTheory.Subgroup.{FrobeniusSubgroup,AffineFrobenius}`, `FrobeniusNonCLT.lean` | `Group.IsFrobeniusGroup`, `Subgroup.IsFrobeniusKernel`, `frobenius_subgroup_trichotomy`, `frobenius_complement_card_dvd_sub_one`, `exists_finite_solvable_not_exists_subgroup_card`, `orderOf_three_zmod_four`, `not_exists_subgroup_card_sixty_affineGroup_galoisField_three_two_prod_zmod_five` |
| Sec. 1, $D(G)$, $d_{\mathrm{CLT}}(G)$, Intro Bullets 1–3 (69–81) | `Defs.lean` | `subgroupOrderCount`, `cltDegree`, `cltDegree_pos`, `cltDegree_le_one`, `cltDegree_eq_one_iff`, `cltDegree_prod_of_coprime`, `cltDegree_pi_of_pairwise_coprime`, `subgroupOrderCount_quotient_le`, `cltDegree_quotient_le` |
| Sec. 1, Intro Bullet 4: prime-power bound, classification, $(n+3)/(2n+2)$, $A_4$, $C_6$ (82–89) | `PrimePowerBound.lean`, `PrimePowerClassification.lean`, `PrimePowerFormula.lean` | `sum_factorization_add_two_le_subgroupOrderCount`, `sum_factorization_add_two_div_le_cltDegree`, `cltDegree_eq_sum_factorization_add_two_div_iff`, `forall_proper_isPrimePow_iff`, `cltDegree_eq_sum_factorization_add_two_div_iff_classification`, `subgroupOrderCount_semidirectProduct_zmod_eq`, `cltDegree_semidirectProduct_zmod_eq`, `exists_mulEquiv_semidirectProduct_alternatingGroup_fin_four`, `cltDegree_alternatingGroup_fin_four_eq_formula`, `forall_proper_isPrimePow_multiplicative_zmod_six` |
| Sec. 1 & 3, Lemma 3.1, Lemma 3.2, Theorem 1.2, Corollaries 1.3–1.4 (93–110, 179–243) | `SubsumDensity.lean`, `SemidirectFamily.lean`, `Density.lean` | `closure_finset_sum_ge_one_eq_Ici`, `closure_finset_prod_three_mul_add_five_div_eq_Icc`, `exists_pairwise_disjoint_prime_pairs_dvd_succ`, `fixedPointFree_of_ne_one_semidirect_zmod`, `isFrobeniusGroup_semidirect_zmod`, `exists_subgroup_card_semidirect_prod_pi_zmod_iff`, `cltDegree_semidirect_prod_pi_zmod`, `DenseSemidirectGroup`, `cltDegree_denseSemidirectGroup`, `closure_range_cltDegree`, `not_exists_pos_lt_cltDegree`, `not_exists_lt_one_cltDegree_le_of_not_isCLT`, `denseSemidirectGroup_two_three_witness` |
| Sec. 1, Open problem & $S_n$ inequalities (115–121) | `PaperLib.GroupTheory.Subgroup.IsoConjClasses`, `Defs.lean`, `Density.lean` | `Subgroup.IsoClasses`, `OrbitType`, `subgroupOrderCount_le_natCard_isoClasses`, `SymmetricGroupCLTDegreeTendstoZero`, `cltDegree_perm_le_natCard_isoClasses_div`, `natCard_isoClasses_perm_div_le_orbitType_div`, `symmetricGroupCLTDegreeTendstoZero_of_isoClasses_tendsto_zero`, `symmetricGroupCLTDegreeTendstoZero_of_orbitType_tendsto_zero`, `perm_fin_three_cltDegree_iso_orbitType_eq_one` |
