# Extending the Definition of Single and Set Tolerances (`arXiv:2402.14542v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Extending the definition of single and set tolerances* (arXiv metadata title: *Extending the definition of set tolerances*)
- **Author(s)**: Gerold Jäger, Marcel Turkensteen
- **Copyright**: Copyright © 2024 Gerold Jäger, Marcel Turkensteen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.14542v2 (`arXiv:2402.14542v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Gerold Jäger and Marcel Turkensteen's paper *"Extending the definition of single and set tolerances"* (`arXiv:2402.14542v2`; listed on arXiv as *"Extending the definition of set tolerances"*) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, examples, observations, remarks, and theorems of the paper—including direct first-principles proofs of all externally cited tolerance theorems invoked in the proofs (`[GJM06b, Theorem 11]`, `[JT18, Theorem 9(b)]`, `[JT24, Theorems 3(b), 4, and 9(b)]`)—are proved unconditionally under standard Lean axioms, with clarified hypotheses and compiling counterexample witnesses documented in `## Formalization Notes` below.

## Module Structure

- `Papers/arxiv_2402_14542.lean`: top-level barrel module re-exporting the formalization.
- `Papers/arxiv_2402_14542/Defs.lean`: combinatorial minimization problems (`CMP`) of types `sum` (CSP), `product` (CPP), and `bottleneck` (CBP), admissible upper and lower cost perturbations, optimal solution sets (`ute`, `lte`, `uts`, `lts`, `Dplus`, `Dminus`, `setCost`, `bottleneckGap`), and all current, extended, and new single/set tolerance definitions.
- `Papers/arxiv_2402_14542/BasicProperties.lean`: Observation 1 (`obs_settol`), equivalence of solution-restricted and global-optimality tolerance definitions on `UTS` and `LTS`, Remarks 1 and 3 (`rem_newdef`, `rem_newdef2`), singleton identities, infimum characterizations, and finite attainment.
- `Papers/arxiv_2402_14542/Examples.lean`: Examples 1–4 (`examp0`–`examp3`), exact optimal solutions and values, Section 4.2 motivation proofs, and the quantifier-order comparison witness on Example 2.
- `Papers/arxiv_2402_14542/UpperTolerances.lean`: Section 5 results—Remark 2 (`usi_comp2`), Theorem 1 (`urg_comp2`), the unnumbered Remark after Theorem 1, and Theorem 2 (`urv_comp2`).
- `Papers/arxiv_2402_14542/LowerTolerances.lean`: Section 6 results—Theorem 3 (`thm_cons`), Theorem 4 (`thm_lt_newdef`), Observation 2 (`obs_bottl`), Theorem 5 (`lrg_comp2`), Theorem 6 (`lrv_comp2`), and compiling counterexample witnesses for product instances with `D_+(e) = ∅`.

## Correspondence with Source Results

All declarations live in `namespace Papers.arxiv_2402_14542`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Observation 1 (`obs_settol`, L253–271) | `CMP.obs_settol_a`, `CMP.obs_settol_b` |
| Section 2.2–2.5 equivalences & bounds | `CMP.extRegSetUpperTol_eq_old`, `CMP.extRevSetUpperTol_eq_old`, `CMP.regSetLowerTol_eq_old`, `CMP.revSetLowerTol_eq_old`, `CMP.extSingleUpperTol_attained`, `CMP.extSingleUpperTol_eq_inf`, `CMP.extRevSetUpperTol_singleton`, `CMP.extRevSetUpperTol_le_extRegSetUpperTol`, `CMP.newSingleLowerTol_eq_inf`, `CMP.newRevSetLowerTol_le_newRegSetLowerTol` |
| Example 1 (`examp0`, L532–542) | `examp0`, `examp0_optVal`, `examp0_isOptimal_iff` |
| Example 2 (`examp1`, L545–558) | `examp1`, `examp1_optVal`, `examp1_isOptimal_iff`, `examp1_extSingleUpperTol_v`, `examp1_extSingleUpperTol_w`, `examp1_extRegSetUpperTol_vw`, `examp1_optVal_addSingle_eq` |
| Example 3 (`examp2`, L559–570) | `examp2`, `examp2_optVal`, `examp2_isOptimal_iff`, `examp2_extSingleUpperTol_v`, `examp2_extSingleUpperTol_w`, `examp2_extRegSetUpperTol_vw` |
| Example 4 (`examp3`, L574–585) | `examp3`, `examp3_optVal`, `examp3_isOptimal_iff`, `examp3_y_not_mem_lte`, `examp3_newSingleLowerTol_y`, `examp3_singleLowerTol_y` |
| Remark 1 (`rem_newdef`, L739–750) | `CMP.rem_newdef_a`, `CMP.rem_newdef_b` |
| Remark 2 (`usi_comp2`, L757–774) | `CMP.usi_comp2_a`, `CMP.usi_comp2_b_forall`, `usi_comp2_b`, `CMP.usi_comp2_c_forall`, `usi_comp2_c`, `CMP.usi_comp2_d_forall`, `usi_comp2_d` |
| Theorem 1 (`urg_comp2`, L802–821) | `CMP.urg_comp2_a`, `urg_comp2_b_sum`, `urg_comp2_b_product`, `CMP.urg_comp2_c` |
| Unnumbered Remark after Theorem 1 (L910–921) | `CMP.urg_comp2_b_of_mem_uts`, `CMP.urg_comp2_b_of_not_subset_ute` |
| Theorem 2 (`urv_comp2`, L929–948) | `CMP.urv_comp2_a`, `CMP.urv_comp2_b`, `CMP.urv_comp2_c` |
| Remark 3 (`rem_newdef2`, L1021–1032) | `CMP.rem_newdef2_a`, `CMP.rem_newdef2_b` |
| Theorem 3 (`thm_cons`, L1037–1052) | `CMP.thm_cons_a`, `CMP.thm_cons_b`, `CMP.thm_cons_c` |
| Theorem 4 (`thm_lt_newdef`, L1107–1144) | `CMP.thm_lt_newdef_a`, `CMP.thm_lt_newdef_a_sum_or_product`, `CMP.thm_lt_newdef_b`, `CMP.thm_lt_newdef_c`, `CMP.thm_lt_newdef_c_empty`, `CMP.thm_lt_newdef_c_unified`, `CMP.thm_lt_newdef_d` |
| Observation 2 (`obs_bottl`, L1227–1237) | `CMP.obs_bottl`, `CMP.obs_bottl_subPerturb` |
| Theorem 5 (`lrg_comp2`, L1244–1258) | `CMP.lrg_comp2_a`, `CMP.lrg_comp2_b` |
| Theorem 6 (`lrv_comp2`, L1354–1368) | `CMP.lrv_comp2_a`, `CMP.lrv_comp2_b`, `CMP.lrv_comp2_a_uncond`, `CMP.lrv_comp2_b_uncond` |

## Formalization Notes

During formalization of `arXiv:2402.14542v2` (`main.tex`), several minor boundary and notation discrepancies were identified, verified with compiling witnesses under standard Lean axioms, and paired with sharp repaired statements:

1. **Product instances with elements absent from all feasible solutions (`D_+(e) = ∅`) in eq. (7) and Theorem 6 (`main.tex:667-675, 1354-1368`).**
   For a combinatorial product problem (CPP), admissible lower perturbations satisfy `0 ≤ α_l < δ(e_l) = c(e_l)` (`main.tex:198-205, 224-228, 629-635, 653-659`). Whenever `D_+(e) ≠ ∅`, the threshold `((f_c(D_+(e)) - f_c(𝒫)) / f_c(D_+(e))) · c(e)` is strictly less than `c(e)` (`CMP.thm_lt_newdef_c`), so the supremum (`l'_𝒫(e)`) and infimum (`l̄'_𝒫({e})`) characterizations agree. However, if `D_+(e) = ∅`, decreasing `c(e)` cannot change any feasible solution cost, so the supremum gives `l'_𝒫(e) = sup [0, c(e)) = c(e)` (`CMP.thm_lt_newdef_c_empty`, not attained as a maximum) whereas the infimum over the empty set gives `l̄'_𝒫({e}) = ∞`. Consequently, the unqualified inequalities in Theorem 6(a)–(b) fail on valid CPP instances with `D_+(e) = ∅`, as witnessed by:
   - `Papers.arxiv_2402_14542.lrv_comp2_product_counterexample`: 2-element CPP with `c = (1, 2)`, `D = {{0}}`, `E = {1} ∈ LTS_𝒫`, where `l'_𝒫(1) = 2` and `l̄'_𝒫({1}) = ∞`;
   - `Papers.arxiv_2402_14542.lrv_comp2_product_counterexample_two_elem`: 3-element CPP with `c = (1, 10, 2)`, `D = {{0}, {1}}`, `E = {1, 2} ∈ LTS_𝒫`, where finite `l̄'_𝒫(E) = 9 > 2 = min(l'_𝒫(1), l'_𝒫(2))`.

   Both sharp repairs are proved: `CMP.lrv_comp2_a` and `CMP.lrv_comp2_b` establish Theorem 6(a)–(b) under the natural hypothesis `P.objType = .product → ∀ e ∈ E, (P.Dplus e).Nonempty`, while `CMP.lrv_comp2_a_uncond` and `CMP.lrv_comp2_b_uncond` establish both statements unconditionally in terms of `l̄'_𝒫({e})`.

2. **Quantifier order in eq. (2) for regular set upper tolerances outside `UTS_𝒫` (`main.tex:364-378`).**
   The display eq. (2) writes "for each optimal `S*` for `𝒫`, `∃ α⃗ ...`, `S*` is optimal for `𝒫_{c_{α⃗, E}}`", whereas Section 2.6 (`main.tex:517-521`) and the proof of Theorem 1(b) (`main.tex:835-837, 845-849`) use a single perturbation vector `α⃗` keeping all optimal solutions simultaneously optimal (`∃ α⃗, ∀ S* ∈ D*`). On `UTS_𝒫`, Observation 1(a) implies that the two quantifier orders coincide (`CMP.extRegSetUpperTol_eq_alt`). Outside `UTS_𝒫`, however, they diverge: on Example 2 (`examp1`, `E = {v, w} ∉ UTS_𝒫`), `examp1_altRegSetUpperTol_vw` proves that the literal `∀ S*, ∃ α⃗` order yields `∞`, whereas `examp1_extRegSetUpperTol_vw` proves that the intended `∃ α⃗, ∀ S*` definition yields `2`, matching `main.tex:835-837`.

3. **Unnumbered Remark after Theorem 1 (`main.tex:910-914`).**
   Line 912 states the second case as `E ⊆ UTE_𝒫` with `E ∩ (ℰ \ UTE_𝒫) ≠ ∅`, which is vacuous; the accompanying proof (`main.tex:917-919`) applies to any `E ⊆ ℰ` containing at least one element of `ℰ \ UTE_𝒫`. We formalize the intended non-vacuous condition in `CMP.urg_comp2_b_of_not_subset_ute`.

4. **Additional minor display notes.**
   In the infimum display for single upper tolerances (`main.tex:298`), the perturbed instance should be `𝒫_{c_{α, e}}` (`+α`) rather than `𝒫_{c_{-α, e}}` (`CMP.extSingleUpperTol_eq_inf`). In Theorem 4(d) (`main.tex:1131-1140`), evaluating `g(e)` in `EReal` naturally assigns `max_{a ∈ ∅} c(a) = -∞ < c*` when a singleton `{e}` is feasible, ensuring the formula `c(e) - c*` holds uniformly for all feasible families.
