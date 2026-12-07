# Quotient Modules of Finite Length and Their Relation to Fredholm Elements in Semiprime Rings

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Niklas Ludwig, *"Quotient Modules of Finite Length and Their Relation to Fredholm Elements in Semiprime Rings"*, `arXiv:2404.09224v2`.

## Formalization Notes

No statement discrepancies were found in `article.tex` (`arXiv:2404.09224v2`): every compiled definition, lemma, proposition, theorem, and corollary holds as stated under standard Lean axioms. Two minor proof-level formalization notes are recorded below:

1. **Theorem at `article.tex` L293–L307 (`WeakFredholm.lean`, `varrho_lt_top_of_jacobson_eq_bot_of_isSemisimpleModule_quotient`)**:
   - In the base case $n = 1$ (`article.tex` L299), the proof uses $\mathrm{Rad}(\mathcal{A}) = \{0\}$ on $x \ne 0$ to pick $b \in \mathcal{A}$ with $1 - xb \notin \mathcal{A}^\times$ and concludes $\mathcal{A}(1 - xb) \subsetneq \mathcal{A}$. Since a non-unit in a general noncommutative ring could a priori still have a one-sided left inverse $u(1 - xb) = 1$, the Lean proof invokes Jacobson's left-invertibility characterization of $\mathrm{Rad}(\mathcal{A})$ (`TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left`) to obtain $b \in \mathcal{A}$ such that $1 - xb$ has no left inverse, ensuring $1 \notin \mathcal{A}(1 - xb)$ and hence $\mathcal{A}(1 - xb) \subsetneq \mathcal{A}$.

2. **Proposition at `article.tex` L522–L529 (`CStarFredholm.lean`, `isSemisimpleModule_quotient_of_isClosed_of_delta_lt_top`)**:
   - In `article.tex` L528, the proof bounds the length of an ascending chain of left ideals $L \subsetneq L_1 \subsetneq \dots \subsetneq L_n = \mathcal{A}$ via $\delta(L) > \delta(L_1) > \dots > \delta(L_n)$ using `article.tex` L509 (`eq_of_isClosed_of_delta_eq`), where strictness requires closedness of the smaller left ideal at each step. To avoid assuming arbitrary intermediate left ideals are norm-closed, the Lean proof inducts on $d = \delta(K) \in \mathbb{N}$ over norm-closed left ideals $K \supseteq L$, choosing a minimal norm-closed left ideal $K_1 \supsetneq K$ and applying Murphy (2014) Theorem 5.3.2 (`exists_pureState_leftKernelIdeal_ge_not_mem`) to exhibit a pure state $\varphi$ with $K_1 \cap L_\varphi = K$ and $K_1 / K \cong \mathcal{A} / L_\varphi$ simple, establishing $\mathrm{len}_{\mathcal{A}}(\mathcal{A}/L) \le \delta(L) < \infty$.

## Source & Attribution

- **Title**: *Quotient Modules of Finite Length and Their Relation to Fredholm Elements in Semiprime Rings*
- **Author(s)**: Niklas Ludwig
- **Copyright**: Copyright © 2024 Niklas Ludwig (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.09224 (`arXiv:2404.09224v2`, submitted 2024-04-14; latest non-withdrawn arXiv version `v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`article.tex`). Mathematical definitions, propositions, lemmas, theorems, corollaries, and proofs were translated and formalized in Lean 4 under `namespace Papers.arxiv_2404_09224`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Source Coverage (`article.tex`, `arXiv:2404.09224v2`) | Key Declarations |
|---|---|---|
| `Papers.arxiv_2404_09224.Defs` | Section 2 (`L57–L104`) + Barnes (1968/1969) | `lan`, `ran`, `IsRightAnnihilatorRing`, `socleTwoSided`, `IsFiniteOrder`, `idealOrder`, `IsFredholmElem`, `IsSemiPlusFredholm`, `IsSemiMinusFredholm`, `IsSemiFredholm`, `IsFredholmLeftIdeal`, `exists_idempotent_span_eq_of_isFiniteOrder` (`soc_idmp`), `exists_idempotent_span_one_sub_of_isSemiPlusFredholm` |
| `Papers.arxiv_2404_09224.IdealOrder` | Section 3 (`L106–L172`) | `varrho`, `xi`, `varrhoL`, `xiL`, `varrhoR`, `xiR`, `IsSemiMaximal`, `idealOrder_eq_length`, `rightIdealOrder_eq_length` (`order_len`), `length_rightSpan_eq_length_span_of_mem_socle` (`Lemma L152`) |
| `Papers.arxiv_2404_09224.FredholmIdeals` | Section 3 (`L106–L244`) | `isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub` (`ch_fred_idp`), `isSemiPlusFredholm_iff_isFredholmLeftIdeal_span` (`Cor L108`), `isFredholmLeftIdeal_iInf` (`inter_fred`), `isFredholmLeftIdeal_iff_xi_le_varrho` (`ch_fred_len`), `isFredholmLeftIdeal_tfae` (`ch_fred_th`), `isSemisimpleModule_quotient_tfae` (`ch_semisimple`), `IsFredholmLeftIdeal.isSemisimpleModule_quotient` (`Cor L221`), `rightAnnihilatorRing_tfae` (`Prop L228`) |
| `Papers.arxiv_2404_09224.WeakFredholm` | Section 4 (`L246–L307`) | `IsWeakPlusFredholm`, `IsWeakMinusFredholm`, `IsWeakFredholm`, `mulRightCLM`, `isWeakFredholm_iff_hasClosedFiniteCoker_mulRight` (`Example L252`), `IsWeakFredholm.mul` (`Prop L266`), `exists_isMaximal_add_span_one_sub_of_isSemisimpleModule_quotient` (`lemma_semi_min` `L280`), `varrho_lt_top_of_jacobson_eq_bot_of_isSemisimpleModule_quotient` (`Thm L293`) |
| `Papers.arxiv_2404_09224.EssentialSocleIndex` | Section 4 (`L309–L428`) | `HasEssentialSocle`, `hasEssentialSocle_tfae` (`ch_ess_soc`), `length_le_of_forall_idempotent_mem_socle_length_le` (`soc_bound_len`), `varrho_le_xi_of_hasEssentialSocle` (`Thm L348`), `varrhoL_lt_top_of_hasEssentialSocle_of_isWeakPlusFredholm` (`Cor L358`), `zetaL`, `zetaR`, `zetaL_eq_zero_iff_isSemiPlusFredholm` (`Prop L373`), `IsFredholmLinearMap`, `moduleInd`, `moduleInd_comp` (`atkinson_fred`), `zetaL_add_zetaR_mul` (`Thm L403`), `isFredholmElem_or_isSemiFredholm_of_zeta_le_one` (`Cor L417`), `isFredholmElem_of_forall_exists_root` (`Cor L424`) |
| `Papers.arxiv_2404_09224.CStarPureMaximal` | Section 5 (`L434`, Murphy 2014 §§5.3.2–5.3.3) | `isSemiprimeRing_of_cstarAlgebra`, `isClosed_of_isMaximal`, `leftKernelIdeal`, `isMaximal_leftKernel`, `exists_pureState_leftKernelIdeal_ge_not_mem`, `isClosed_iff_exists_iInf_isMaximal`, `isSemiMaximal_iff_isClosed` (`Remark L434`) |
| `Papers.arxiv_2404_09224.CStarProjections` | Section 5 (`L440`, `L542–L545`) | `exists_isStarProjection_span_eq_of_isClosed_of_fg` (`finite_proj`, Blecher–Kania 2014 Lemma 2.1), `exists_isStarProjection_socle_span_one_sub` (Davidson 1996 Prop. IV.1.1), `finiteDimensional_corner_of_mem_socle` (Alexander 1968 Thm. 7.2), `peirce_decomposition_of_span_one_sub` |
| `Papers.arxiv_2404_09224.CStarFredholm` | Section 5 (`L447–L546`) | `isFredholmLeftIdeal_of_fg_of_isNoetherian` (`fin_gen_proj` `Thm L447`), `exists_pi_ideal_iso_of_isNoetherian_of_finitePresentation` (`Cor L473`), `cstar_weakPlusFredholm_tfae` (`equiv_weak_semi` `Cor L495`), `cstar_isWeakFredholm_iff_isFredholmElem`, `delta` (`Def L505`), `delta_anti` & `eq_of_isClosed_of_delta_eq` (`Prop L509`), `isSemisimpleModule_quotient_of_isClosed_of_delta_lt_top` (`Prop L522`), `cstar_weakPlusFredholm_delta_tfae` (`Thm L531`) |
| `Papers.arxiv_2404_09224` | Top-level export | Re-exports all 8 modules above |
