# Openness of the Frame Set on the Hyperbolas (`arXiv:2404.00585v1`)

Lean 4 formalization of Aleksei Kulikov, *"Openness of the frame set on the hyperbolas"* (`arXiv:2404.00585v1`).

## Formalization Notes

1. **Definition 1 (`main.tex:206`) / Corollary 1.3 (`main.tex:228`)**: The source states *"there exist constants $0 < \delta < \Delta$ and $A_1, A_2 \in \mathbb{R}$"* for a continuous function $A : \mathbb{R} \to \mathbb{C}$, while in Corollary 1.3 (`main.tex:228`) the proof sets $A_1 = -b_{n-1}/a_n$ and $A_2 = b_{n-1}/a_n$ for complex polynomials $P, Q \in \mathbb{C}[x]$ (so $A_1, A_2 \in \mathbb{C}$ in general). We formalize both `IsRealClassC` ($A_1, A_2 \in \mathbb{R}$, matching Definition 1 verbatim) and `IsClassC` ($A_1, A_2 \in \mathbb{C}$, needed for complex rational functions in Corollary 1.3), proving `IsRealClassC.toIsClassC` and `theorem_main` in full generality over `IsClassC` with `theorem_main_realClassC` as a direct corollary.
2. **Dilation scaling factor (`main.tex:262-264`)**: In `main.tex:264`, the text writes *"The norm of the first term is $\|h\|_W (1 - s^{-\gamma})$"*; the intended factor is $|1 - s^{-\gamma}|$ (since $1 - s^{-\gamma} < 0$ when $\gamma > 0$ and $s < 1$, or $\gamma < 0$ and $s > 1$). Our formalization uses `‖(1 : ℂ) - ((s ^ (-γ) : ℝ) : ℂ)‖ = |1 - s ^ (-γ)|`, which tends to `0` as `s → 1` for all `γ ∈ ℝ`.

## Source & Attribution

- **Title**: *Openness of the frame set on the hyperbolas*
- **Author**: Aleksei Kulikov
- **Original source**: `arXiv:2404.00585v1` (`2024-03-31`, `math.FA`), https://arxiv.org/abs/2404.00585v1
- **Copyright**: Copyright (c) 2024 the author(s)
- **Original license**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties as set forth in Section 5 of the CC BY 4.0 legal code.
- **Adaptation & non-endorsement notice**: This directory contains an AI-generated Lean 4 adaptation translating the definitions, lemmas, propositions, theorems, corollaries, and proofs of the original work into Lean 4. No endorsement by the original author is implied.

## Scope

All results in the paper (`Definition 1`, `Theorem 1.1`, `Remark 1.2`, `Corollary 1.3`, `Section 1 Example 1`, `Theorem 1.4` and `Section 1 Example 2`, `Lemma 2.1`, `Section 2` dilation estimates, and `Remark 2.2`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Module Structure

| Module | Paper correspondence | Key declarations (`namespace Papers.arxiv_2404_00585`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2404_00585.lean` | Root re-export | Imports all 9 submodules |
| `Papers/arxiv_2404_00585/WienerAlgebra.lean` | Definitions (`main.tex:208-212`) | `wienerBlock`, `wienerENorm`, `MemWienerAlgebra`, `wienerNorm`, `MemContinuousWienerAlgebra`, `MemContinuousWienerAlgebra.memWienerShiftSpace` |
| `Papers/arxiv_2404_00585/WienerBessel.lean` | Lemma 2.1 (W lemma, `main.tex:249-253`) | `wiener_bessel_bound` |
| `Papers/arxiv_2404_00585/DilationConvergence.lean` | Definition 1 & Section 2 (`main.tex:205-207, 254-275`) | `IsRealClassC`, `IsClassC`, `classC_dilation_tendsto_zero`, `wienerZero_dilation_tendsto_zero`, `singular_plus_wienerZero_diff_tendsto_zero` |
| `Papers/arxiv_2404_00585/HyperbolaOpenness.lean` | Theorem 1.1 (main theorem) & Remark 2.2 (`main.tex:214-216, 244-248, 276-278`) | `isHilbertFrame_perturbation_of_isBesselFamily`, `remark_abstract_space_open`, `theorem_main`, `theorem_main_realClassC`, `theorem_main_fourier_wienerZero` |
| `Papers/arxiv_2404_00585/SchwartzAndBounds.lean` | Remark 1.2 (`main.tex:218-220`) | `remark_upper_bound_open`, `remark_lower_bound_open`, `schwartzGaborInner`, `remark_schwartz_test_bounds_open`, `remark_schwartz_lower_bound_open` |
| `Papers/arxiv_2404_00585/RationalAndExamples.lean` | Corollary 1.3 & Section 1 Example 1 (`main.tex:224-233`) | `corollary_rational`, `corollary_rational_real`, `compactSupport_memWienerAlgebra`, `not_mem_gaborFrameSet_of_gt_width`, `indicator_Icc_mem_gaborFrameSet`, `not_isOpen_gaborFrameSet_indicator_Icc_subcritical` |
| `Papers/arxiv_2404_00585/TwoPoleReduction.lean` | Two-pole Fourier & Ron–Shen reduction (`main.tex:238-241`) | `twoPoleWindow`, `twoPoleColIndex`, `twoPoleTau`, `twoPoleCoeffA`, `twoPoleCoeffB`, `not_mem_gaborFrameSet_twoPoleWindow_of_nat_beta`, `mem_gaborFrameSet_twoPoleWindow_of_bidiag_lowerBound`, `not_mem_gaborFrameSet_twoPoleWindow_of_inv_alpha_nat_small`, `not_mem_gaborFrameSet_twoPoleWindow_of_bidiag_small` |
| `Papers/arxiv_2404_00585/TwoPoleNecessity.lean` | Two-pole chain necessity & block geometry (`main.tex:239-241`) | `twoPoleCoeffA_eq_zero_iff`, `twoPoleCoeffB_eq_zero_iff`, `not_mem_gaborFrameSet_twoPoleWindow_of_chain`, `twoPoleJMax`, `twoPoleBlockSum`, `sum_twoPoleBlockSum_le_tsum` |
| `Papers/arxiv_2404_00585/TwoPoleCharacterization.lean` | Theorem 1.4 & Section 1 Example 2 (`main.tex:239-242`) | `belov_kulikov_twoPole_characterization`, `twoPole_one_mem_gaborFrameSet_iff`, `twoPole_critical_point_not_interior`, `not_isOpen_twoPole_frameSet_subcritical` |
