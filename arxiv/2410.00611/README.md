# The Combinatorial Structure and Value Distributions of Plateaued Functions (`arXiv:2410.00611`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The combinatorial structure and value distributions of plateaued functions*
- **Author(s)**: Lukas Kölsch, Alexandr Polujan
- **Copyright**: Copyright © 2026 Lukas Kölsch, Alexandr Polujan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.00611 (`arXiv:2410.00611v3`);
  DOI: https://doi.org/10.1007/s00145-026-09578-5; *J. Cryptol.* 39, 21 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint
  (`REVISION3_publication.tex`). No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Module Map

| Module | Source Sections | Key Formalized Contents |
| :--- | :--- | :--- |
| [Papers/arxiv-2410.00611.lean](Papers/arxiv_2410_00611/) | Umbrella | Re-exports all nine modules of `Papers.arxiv_2410_00611` |
| [Defs.lean](Papers/arxiv_2410_00611/Defs.lean) | Sections 2, 3, 5.1 | `VecSpace`, dot/trace pairings, univariate polynomial & trace representations, character orthogonality, value distributions, `IsBalanced`, `IsDToOne`, monomial fibers, `IsAffine`, `IsQuadratic`, `diffUniformity`, `IsPlanar`, `IsAPN` |
| [WalshImbalance.lean](Papers/arxiv_2410_00611/WalshImbalance.lean) | Sections 2, 3 | `scalarWalshTransform`, `walshTransform`, Parseval, `linearity`, `IsTPlateaued`, `IsPlateaued`, `IsBentVectorial`, affine/bent plateauedness, `imbalance`, `imbalanceDefect`, `IsAlmostBalanced`, $\mathbb{F}_2^2$ witnesses |
| [PreimageBounds.lean](Papers/arxiv_2410_00611/PreimageBounds.lean) | Sections 2, 3, 5.1 | Collision & second-moment identities, imbalance bounds, Cauchy–Schwarz fiber bounds (`th_cs_general_vecSpace`, `prop_cs_vecSpace`), two-fiber characterization of `IsAlmostBalanced`, non-image counterexample, Walsh 4th-moment identity, `IsQuadratic.isPlateaued`, `isPlanar_iff_isBentVectorial` |
| [AlmostBalancedWalsh.lean](Papers/arxiv_2410_00611/AlmostBalancedWalsh.lean) | Sections 4, 5.2 | `thm_almostBalanced_surjective_vecSpace`, `cor_almostBalanced_plateaued_vecSpace`, `thm_surj_vecSpace`, `exists_linearMap_imbalance_add_le`, `thm_everything_surjective_vecSpace`, `prop_imageset_vecSpace`, surjective linear post-composition |
| [MaioranaMcFarland.lean](Papers/arxiv_2410_00611/MaioranaMcFarland.lean) | Sections 2, 5.2 | `maioranaMcFarland1` (`prop_mm1_case1`, `prop_mm1_case2`, `prop_mm1_case3`, $m = 1$ counterexample), `maioranaMcFarland2` (`isPlateaued_maioranaMcFarland2`, `prop_mm2`, `isAlmostBalanced_maioranaMcFarland2`), Nyberg's criterion `exists_isBentVectorial_vecSpace_two_iff` |
| [CyclotomicWalsh.lean](Papers/arxiv_2410_00611/CyclotomicWalsh.lean) | Section 5.1, Appendix A | Characteristic-$2$ Walsh integrality, odd-characteristic cyclotomic Walsh classification (`[Hyun16, Theorem 2]`), `walshTransform_zero_mem_int_of_isDToOne`, `lem_podd_vecSpace`, odd-characteristic witness |
| [PlateauedDToOne.lean](Papers/arxiv_2410_00611/PlateauedDToOne.lean) | Section 5.1 | `thm_platdto1`, planar $2$-to-$1$ classification, `cor_monom`, `cor_comp_pow_plateaued`, `thm_diff`, `diffUniformity_pow_prime_pow_add_one`, `thm_gcd1`, `cor_monom_coprime_diffUniformity`, $\mathbb{F}_3$, $\mathbb{F}_3^2$, and $\mathbb{F}_{2^3}$ witnesses |
| [GoldTrace.lean](Papers/arxiv_2410_00611/GoldTrace.lean) | Section 5.2 | `goldTraceMap`, `thm_gold` and `thm_gold_frobeniusPow` (with sharp odd quotient parity), $\mathbb{F}_{2^6} \to \mathbb{F}_{2^3}$ witness, $\mathbb{F}_{2^4} \to \mathbb{F}_{2^2}$ and $\mathbb{F}_{2^8} \to \mathbb{F}_{2^4}$ counterexamples |
| [PlateauedAPN.lean](Papers/arxiv_2410_00611/PlateauedAPN.lean) | Sections 2, 6 | `prop_kkk_vecSpace`, `isAPN_iff_sum_pow_four_walshTransform`, `prop_carlet_vecSpace`, `prop_apn_extreme_imbalance_vecSpace`, `lem_balanced_vecSpace`, `prop_bentComponents_mod_four_vecSpace`, `thm_kkk_vecSpace`, `thm_second_valueDist_impossible_vecSpace`, `thm_nobalanced_vecSpace`, $\mathbb{F}_2^2$ and $\mathbb{F}_{2^4}$ witnesses |

## Coverage & Key Results

Every definition, intermediate lemma, proposition, theorem, corollary, substantive remark, worked
example, and Appendix A proof in `REVISION3_publication.tex` is
formalized inside `namespace Papers.arxiv_2410_00611`. Section 7 (`Conclusion`) consists of open
research questions and prose without theorem statements.

| Source Item | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Sec. 2, Vector/field pairings & univariate representations | `VecSpace`, `vecDotPairing`, `tracePairing`, `prodTracePairing`, `existsUnique_univariate_poly_repr`, `exists_univariate_trace_repr`, `exists_ne_univariate_trace_repr` | [Defs.lean](Papers/arxiv_2410_00611/Defs.lean) |
| Sec. 2, Value distribution, balancedness, affine/quadratic, $\delta(F)$, planar, APN | `preimageCard`, `imageFinset`, `valueDistMultiset`, `IsBalanced`, `IsAffine`, `IsAffine.diffCount_eq_zero_or_card`, `IsQuadratic`, `diffUniformity`, `IsPlanar`, `IsAPN`, `diffCount_even_of_char_two` | [Defs.lean](Papers/arxiv_2410_00611/Defs.lean) |
| Sec. 2, Planar $\leftrightarrow$ vectorial bent & Nyberg `[KaiNy91]` ($n$ even, $2m \le n$) | `isPlanar_iff_isBentVectorial`, `exists_isBentVectorial_vecSpace_two_iff`, `exists_isPlanar_vecSpace_two_iff` | [PreimageBounds.lean](Papers/arxiv_2410_00611/PreimageBounds.lean), [MaioranaMcFarland.lean](Papers/arxiv_2410_00611/MaioranaMcFarland.lean) |
| Sec. 2, Walsh transforms, Parseval's identity, linearity $\mathcal{L}(F)$ | `scalarWalshTransform`, `walshTransform`, `sum_normSq_scalarWalshTransform`, `sum_normSq_walshTransform`, `linearity` | [WalshImbalance.lean](Papers/arxiv_2410_00611/WalshImbalance.lean) |
| Definition 2.1 (`t`-plateaued, semi-bent, bent, plateaued) & quadratic/affine/bent examples | `IsTPlateauedScalar`, `IsSemiBentScalar`, `IsBentScalar`, `IsTPlateaued`, `IsPlateaued`, `isPlateaued_iff_forall`, `IsBentVectorial`, `IsBentVectorial.isPlateaued`, `IsAffine.isTPlateaued`, `IsQuadratic.isPlateaued` | [WalshImbalance.lean](Papers/arxiv_2410_00611/WalshImbalance.lean), [PreimageBounds.lean](Papers/arxiv_2410_00611/PreimageBounds.lean) |
| Sec. 2, Walsh 4th-moment APN characterization | `isAPN_iff_sum_pow_four_walshTransform`, `isAPN_vecSpace_two_iff_sum_pow_four_walshTransform` | [PlateauedAPN.lean](Papers/arxiv_2410_00611/PlateauedAPN.lean) |
| Sec. 3, Eqs. (3.1)–(3.3) (`eq:first`, `eq:secondmoment`, `eq:walsh`) | `sum_walshTransform_zero_eq_card_mul`, `sum_walshTransform_zero_shift_eq_card_mul`, `card_collisions_eq_add_imbalance`, `sum_sq_preimageCard_eq_card_collisions` | [WalshImbalance.lean](Papers/arxiv_2410_00611/WalshImbalance.lean), [PreimageBounds.lean](Papers/arxiv_2410_00611/PreimageBounds.lean) |
| Proposition 3.1 (`prop:starting`) & Remark 3.2 (bent imbalance & 2nd moment) | `sum_sq_preimageCard_eq_add_imbalance`, `sum_sq_preimageCard_vecSpace`, `imbalance_of_isBentVectorial`, `sum_sq_preimageCard_of_isBentVectorial` | [PreimageBounds.lean](Papers/arxiv_2410_00611/PreimageBounds.lean) |
| Sec. 3, Imbalance bounds $0 \le \mathrm{Nb}_F \le p^{2n} - p^{2n-m}$ & equality cases | `imbalance_nonneg`, `imbalance_eq_zero_iff_isBalanced`, `isBalanced_iff_walshTransform_zero`, `imbalance_le_card_sq_sub`, `imbalance_eq_upper_iff_const`, `exists_nat_imbalance_of_le` | [PreimageBounds.lean](Papers/arxiv_2410_00611/PreimageBounds.lean) |
| Theorem 3.3 (`th:cs_general`) & Remark 3.4 (`eq: defect`) | `imbalanceDefect`, `preimageCard_bounds_imbalanceDefect`, `preimageCard_eq_of_eq_imbalanceDefect_bound`, `th_cs_general_vecSpace`, `imbalanceDefect_radicand_eq_sum_sq`, `not_isBalanced_of_imbalanceDefect_ne_zero` | [WalshImbalance.lean](Papers/arxiv_2410_00611/WalshImbalance.lean), [PreimageBounds.lean](Papers/arxiv_2410_00611/PreimageBounds.lean) |
| Proposition 3.5 (`prop: cs`) & Remark 3.6 (bent fiber bounds) | `preimageCard_bounds_imbalance`, `preimageCard_eq_of_eq_imbalance_bound`, `prop_cs_vecSpace`, `sqrt_one_sub_inv_mul_imbalance_of_isBentVectorial` | [PreimageBounds.lean](Papers/arxiv_2410_00611/PreimageBounds.lean) |
| Definition 3.7 (`def: AB`) & Remark 3.8 ($|\mathrm{im}(F)| = 2$ and two-fiber characterization) | `IsAlmostBalancedNeg`, `IsAlmostBalancedPos`, `IsAlmostBalanced`, `isAlmostBalanced_iff_exists_const_on_erase`, `isAlmostBalanced_of_card_imageFinset_eq_two` | [WalshImbalance.lean](Papers/arxiv_2410_00611/WalshImbalance.lean), [PreimageBounds.lean](Papers/arxiv_2410_00611/PreimageBounds.lean) |
| Theorem 4.1 (`thm:AB`) & Remark 4.2 | `surjective_isAlmostBalanced_zero_unique`, `thm_almostBalanced_surjective_vecSpace`, `norm_walshTransform_zero_const_of_surjective_isAlmostBalanced` | [AlmostBalancedWalsh.lean](Papers/arxiv_2410_00611/AlmostBalancedWalsh.lean) |
| Corollary 4.3 | `isTPlateaued_of_surjective_isAlmostBalanced_isPlateaued`, `cor_almostBalanced_plateaued_vecSpace` | [AlmostBalancedWalsh.lean](Papers/arxiv_2410_00611/AlmostBalancedWalsh.lean) |
| Theorem 4.4 (`thm:surj`) | `surjective_of_imbalance_lt`, `thm_surj_vecSpace` | [AlmostBalancedWalsh.lean](Papers/arxiv_2410_00611/AlmostBalancedWalsh.lean) |
| Lemma 4.5 (`lem:carlet`) | `exists_linearMap_imbalance_add_le`, `exists_linearMap_imbalance_add_le_vecSpace` | [AlmostBalancedWalsh.lean](Papers/arxiv_2410_00611/AlmostBalancedWalsh.lean) |
| Theorem 4.6 (`th: everything is surjective`) | `exists_linearMap_surjective_add`, `thm_everything_surjective_vecSpace` | [AlmostBalancedWalsh.lean](Papers/arxiv_2410_00611/AlmostBalancedWalsh.lean) |
| Proposition 4.7 (`prop:imageset`) | `card_imageFinset_ge_div_imbalance`, `prop_imageset_vecSpace` | [AlmostBalancedWalsh.lean](Papers/arxiv_2410_00611/AlmostBalancedWalsh.lean) |
| Sec. 5.1, $d$-to-$1$ functions & `[Hyun16, Theorem 2]` | `IsDToOne`, `card_imageFinset_eq_of_isDToOne`, `scalarWalshTransform_eq_of_isTPlateauedScalar_odd`, `scalarWalshTransform_eq_rpow_of_isTPlateauedScalar_odd` | [Defs.lean](Papers/arxiv_2410_00611/Defs.lean), [CyclotomicWalsh.lean](Papers/arxiv_2410_00611/CyclotomicWalsh.lean) |
| Lemma 5.1 (`lem:podd`) & Appendix A | `walshTransform_zero_mem_int_of_isDToOne`, `lem_podd_vecSpace` | [CyclotomicWalsh.lean](Papers/arxiv_2410_00611/CyclotomicWalsh.lean) |
| Theorem 5.2 (`thm:platdto1`) | `thm_platdto1`, `thm_platdto1_vecSpace`, `thm_platdto1_field` | [PlateauedDToOne.lean](Papers/arxiv_2410_00611/PlateauedDToOne.lean) |
| Remark 5.3(a)–(b) (planar $2$-to-$1$ & injective post-composition on $x^k$) | `isBentVectorial_and_isPlanar_of_isPlateaued_isDToOne_two`, `isDToOne_comp_pow_of_injOn`, `cor_comp_pow_plateaued` | [Defs.lean](Papers/arxiv_2410_00611/Defs.lean), [PlateauedDToOne.lean](Papers/arxiv_2410_00611/PlateauedDToOne.lean) |
| Corollary 5.4 (`cor:monom`) | `bijective_pow_of_gcd_eq_one`, `isDToOne_pow_of_one_lt_gcd`, `cor_monom` | [Defs.lean](Papers/arxiv_2410_00611/Defs.lean), [PlateauedDToOne.lean](Papers/arxiv_2410_00611/PlateauedDToOne.lean) |
| Theorem 5.5 (`thm:diff`) & quadratic monomial $x^{p^t + 1}$ example | `thm_diff`, `thm_diff_vecSpace`, `diffUniformity_pow_prime_pow_add_one` | [PlateauedDToOne.lean](Papers/arxiv_2410_00611/PlateauedDToOne.lean) |
| Theorem 5.6 (`thm:gcd1`) & Corollary 5.7 | `thm_gcd1`, `thm_gcd1_vecSpace`, `thm_gcd1_pos_two_valued`, `cor_monom_coprime_diffUniformity` | [PlateauedDToOne.lean](Papers/arxiv_2410_00611/PlateauedDToOne.lean) |
| Theorem 5.8 (`thm:gold`) | `goldTraceMap`, `thm_gold`, `thm_gold_frobeniusPow`, `gold_trace_n6_r1_witness` | [GoldTrace.lean](Papers/arxiv_2410_00611/GoldTrace.lean) |
| Proposition 5.9 (`prop: MM1`) | `maioranaMcFarland1`, `isTPlateaued_maioranaMcFarland1`, `prop_mm1_case1`, `prop_mm1_case2_preimageCard`, `prop_mm1_case2`, `prop_mm1_case3` | [MaioranaMcFarland.lean](Papers/arxiv_2410_00611/MaioranaMcFarland.lean) |
| Proposition 5.10 (`prop: MM2`) & surjective linear post-composition | `maioranaMcFarland2`, `maioranaMcFarland2_component_bent_or_semiBent`, `isPlateaued_maioranaMcFarland2`, `prop_mm2`, `isAlmostBalanced_maioranaMcFarland2`, `IsAlmostBalanced.comp_surjective_linearMap` | [MaioranaMcFarland.lean](Papers/arxiv_2410_00611/MaioranaMcFarland.lean), [AlmostBalancedWalsh.lean](Papers/arxiv_2410_00611/AlmostBalancedWalsh.lean) |
| Proposition 6.1 (`prop:KKK}`) | `imbalance_le_of_isAPN`, `prop_kkk_vecSpace` | [PlateauedAPN.lean](Papers/arxiv_2410_00611/PlateauedAPN.lean) |
| Proposition 6.2 (`prop:carlet`, `eq:carlet`) | `sum_pow_two_mul_componentAmplitudeExp_of_isAPN`, `card_bentComponentsFinset_ge_of_isAPN`, `prop_carlet_vecSpace` | [PlateauedAPN.lean](Papers/arxiv_2410_00611/PlateauedAPN.lean) |
| Proposition 6.3 (`prop: APNs with extreme imbalance`) | `imbalance_bounds_of_isPlateaued_isAPN`, `imbalance_eq_lower_iff_of_isPlateaued_isAPN`, `imbalance_eq_upper_iff_of_isPlateaued_isAPN`, `prop_apn_extreme_imbalance_vecSpace` | [PlateauedAPN.lean](Papers/arxiv_2410_00611/PlateauedAPN.lean) |
| Lemma 6.4 (`lem:balanced`) & Proposition 6.5 (`eq:def`) | `exists_nat_imbalance_mod_four_eq_two`, `imbalance_le_sub_six_of_balancedComponentsFinset_nonempty`, `lem_balanced_vecSpace`, `card_bentComponentsFinset_mod_four_eq_two`, `prop_bentComponents_mod_four_vecSpace` | [PlateauedAPN.lean](Papers/arxiv_2410_00611/PlateauedAPN.lean) |
| Theorem 6.6 (`thm:KKK`), Theorem 6.7 (`prop: 2nd impossible`), Theorem 6.8 (`thm:nobalanced`) | `card_imageFinset_ge_of_isAPN`, `valueDistMultiset_of_isAPN_card_imageFinset_eq`, `thm_kkk_vecSpace`, `valueDistMultiset_ne_second_of_isPlateaued_isAPN`, `thm_second_valueDist_impossible_vecSpace`, `balancedComponentsFinset_eq_empty_of_isPlateaued_isAPN_min_image`, `thm_nobalanced_vecSpace` | [PlateauedAPN.lean](Papers/arxiv_2410_00611/PlateauedAPN.lean) |

## Formalization Notes

Three minor statement discrepancies in `REVISION3_publication.tex`
are accompanied by kernel-checked counterexamples on the shared carrier together with sharp repaired
statements:

1. **Definition 3.7 (`def: AB`) and Theorem 3.3 (`th:cs_general`) — Non-empty preimage domain for almost balancedness**
   - **Source text**: *"Let $F \colon \mathbb{F}_p^n \to \mathbb{F}_p^m$ be a function with
     $\Xi(F) \neq 0$. We call $F$ **almost balanced** if there is a $\beta \in \mathbb{F}_p^m$ that
     achieves one of the bounds in (3.3) with equality."* (Theorem 3.3's "Moreover" clause
     similarly writes $\beta \in \mathbb{F}_p^m$ without repeating $|F^{-1}(\beta)| > 0$.)
   - **Counterexample & diagnosis**: The Cauchy–Schwarz bounds (3.3) of Theorem 3.3
     (`th:cs_general`) are proved only for $\beta \in \mathbb{F}_p^m$ with
     $|F^{-1}(\beta)| > 0$ (i.e. $\beta \in \mathrm{im}(F)$), and the "Moreover" clause of
     Theorem 3.3 likewise requires $|F^{-1}(\beta)| > 0$ ($\beta \in \mathrm{im}(F)$). Whenever $F$
     is non-surjective with $\Xi(F) = p^n / |\mathrm{im}(F)| \ne 0$, every non-image element
     $\beta \notin \mathrm{im}(F)$ satisfies $|F^{-1}(\beta)| = 0 = p^n / |\mathrm{im}(F)| - \Xi(F)$
     while the nonempty fibers can take three or more distinct sizes. In
     [PreimageBounds.lean](Papers/arxiv_2410_00611/PreimageBounds.lean), `erratumAlmostBalancedF` and
     `erratum_almostBalanced_nonImage_counterexample` exhibit an explicit map
     $F \colon \mathbb{F}_2^4 \to \mathbb{F}_2^3$ with nonempty fiber sizes $\{2, 2, 2, 4, 6\}$,
     $|\mathrm{im}(F)| = 5$, $\mathrm{Nb}_F = 32$, and $\Xi(F) = 16/5 \ne 0$, where
     $\beta = (1, 1, 1) \notin \mathrm{im}(F)$ achieves $0 = 16/5 - 16/5$ yet the nonempty fibers
     do not have two sizes (so the "Moreover" conclusion also fails for $\beta \notin \mathrm{im}(F)$).
   - **Sharp repair**: In [WalshImbalance.lean](Papers/arxiv_2410_00611/WalshImbalance.lean) and
     [PreimageBounds.lean](Papers/arxiv_2410_00611/PreimageBounds.lean), both Theorem 3.3 (`preimageCard_bounds_imbalanceDefect`,
     `preimageCard_eq_of_eq_imbalanceDefect_bound`, `th_cs_general_vecSpace`) and Definition 3.7
     (`IsAlmostBalancedNeg`, `IsAlmostBalancedPos`, `IsAlmostBalanced`) restrict $\beta$ to
     $\beta \in \mathrm{im}(F)$ ($|F^{-1}(\beta)| > 0$), yielding the exact two-fiber
     characterization (`isAlmostBalanced_iff_exists_const_on_erase`).

2. **Theorem 5.8 (`thm:gold`) — Odd quotient parity `(n / 2) / gcd(r, n)`**
   - **Source text**: *"Let $n$ be even, $m \mid \frac{n}{2}$ and $d = \gcd(r, n) \neq \frac{n}{2}$.
     Then the function $F \colon \mathbb{F}_{2^n} \to \mathbb{F}_{2^m}$ defined by
     $F(x) = \mathrm{Tr}_m^n(x^{2^r+1})$ is surjective, $2d$-plateaued and almost balanced."*
   - **Counterexample & diagnosis**: The proof uses $\gcd(2^r + 1, 2^n - 1) = 2^d + 1$ to make
     $x \mapsto x^{2^r + 1}$ a $(2^d + 1)$-to-$1$ map on $\mathbb{F}_{2^n}$. However, for even $n$
     and $d = \gcd(r, n)$,
     $$\gcd(2^r + 1, 2^n - 1) = \begin{cases} 2^d + 1 & \text{if } (n / d) \text{ is even and } (n / 2) / d \text{ is odd,} \\ 1 & \text{if } (n / 2) / d \text{ is even,} \end{cases}$$
     which is proved in `gcd_two_pow_add_one_two_pow_half_sub_one` ([GoldTrace.lean](Papers/arxiv_2410_00611/GoldTrace.lean)).
     Whenever $(n / 2) / d$ is even, $x \mapsto x^{2^r + 1}$ is a bijection on $\mathbb{F}_{2^n}$ and
     $F = \mathrm{Tr}_m^n \circ (x \mapsto x^{2^r + 1})$ is balanced ($\mathrm{Nb}_F = 0$,
     $\Xi(F) = 0$) and $n$-plateaued rather than almost balanced or $2d$-plateaued. In
     [GoldTrace.lean](Papers/arxiv_2410_00611/GoldTrace.lean), `erratum_gold_trace_n4_r1_counterexample` ($n = 4, m = 2,
     r = 1, d = 1$) and `erratum_gold_trace_n8_r1_counterexample` ($n = 8, m = 4, r = 1, d = 1$)
     refute the literal condition $d \ne n / 2$ on `GaloisField 2 4` and `GaloisField 2 8`.
   - **Sharp repair**: Replacing $d \ne n / 2$ by the exact odd-quotient hypothesis
     `Odd ((n / 2) / Nat.gcd r n)` (together with $n / 2 \ge 3$ so $d < n / 2$ has an odd divisor
     $> 1$; when $n / 2 \in \{1, 2\}$ no proper divisor of $n / 2$ has odd quotient) yields the
     complete theorem in `thm_gold` and `thm_gold_frobeniusPow`, witnessed on
     $\mathbb{F}_{2^6} \to \mathbb{F}_{2^3}$ by `gold_trace_n6_r1_witness`
     ([GoldTrace.lean](Papers/arxiv_2410_00611/GoldTrace.lean)).

3. **Proposition 5.9 (`prop: MM1`), Case 2 — Degenerate dimension $m = 1$**
   - **Source text**: *"Case 2 ($0 \in \mathrm{im}(\pi)$ and $\varphi(y_1) = \varphi(y_2) = \beta$):
     $F$ is almost balanced with $|F^{-1}(\beta)| = 2^m + 2(2^m - 1)$ and $|F^{-1}(\alpha)| =
     2^m - 2$ for $\alpha \neq \beta$."*
   - **Counterexample & diagnosis**: The preimage cardinality formulas hold for all $m \ge 1$
     (`prop_mm1_case2_preimageCard`), but for $m = 1$ ($E = \mathbb{F}_2$) they yield
     $|F^{-1}(\beta)| = 4$ and $|F^{-1}(\alpha)| = 2^1 - 2 = 0$ for $\alpha \ne \beta$, making $F$
     constant with $|\mathrm{im}(F)| = 1$ and $\Xi(F) = 0$, hence neither surjective nor almost
     balanced (`erratum_mm1_case2_m_eq_one_counterexample` in
     [MaioranaMcFarland.lean](Papers/arxiv_2410_00611/MaioranaMcFarland.lean)).
   - **Sharp repair**: Requiring $2 \le m$ ensures $2^m - 2 \ge 2 > 0$, so $F$ is surjective with
     $\Xi(F) \ne 0$ and is almost balanced (`prop_mm1_case2`, witnessed on `GaloisField 2 2` by
     `mm1_case2_galoisField_two_two_witness` in [MaioranaMcFarland.lean](Papers/arxiv_2410_00611/MaioranaMcFarland.lean)).

### Additional Formalization Conventions

- **Positive vector-space dimensions and exponents**: Following standard finite-field conventions in
  Sections 2, 5, and 6, theorems requiring nonzero elements ($a \ne 0$ in $\delta(F)$,
  $|V| = p^n > 1$, or non-constant monomials $x \mapsto x^d$) state explicit positivity hypotheses
  such as `1 ≤ n` or `1 ≤ d`.
- **Surjective linear post-composition of almost-balanced functions**: In Section 5.2 (following
  Proposition 5.10), post-composing $F \colon V \to W$ with a surjective linear map $L \colon W \to
  U$ preserves almost balancedness when $F$ is surjective (`IsAlmostBalanced.comp_surjective_linearMap`
  in [AlmostBalancedWalsh.lean](Papers/arxiv_2410_00611/AlmostBalancedWalsh.lean)), as non-surjective $F$ can have unequal
  numbers of empty fibers collapsed into different cosets of $\ker L$.
- **Characteristic $p = 3$ in Appendix A (`lem:podd`)**: When $p = 3$ and $n + s_b$ is odd,
  $\zeta_3$ already generates $\mathbb{Q}(\sqrt{-3})$, so $\mathbb{Q}(\zeta_p, \sqrt{p^*})$ equals
  $\mathbb{Q}(\zeta_3)$ rather than a quadratic extension of $\mathbb{Q}(\zeta_p)$. In
  [CyclotomicWalsh.lean](Papers/arxiv_2410_00611/CyclotomicWalsh.lean), `walshTransform_zero_mem_int_of_isDToOne` handles
  $p = 3$ directly via the quadratic Gauss sum over $\mathbb{Z}/3\mathbb{Z}$ before invoking
  cyclotomic linear independence for $p \ge 5$.
