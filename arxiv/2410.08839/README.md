# Exploiting Multiple Polarizations in Extra Large Holographic MIMO

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adrian Agustin and Xavier Mestre, *"Exploiting Multiple Polarizations in Extra Large Holographic MIMO"* (`arXiv:2410.08839v1`).

## Source & Attribution

- **Title**: *Exploiting Multiple Polarizations in Extra Large Holographic MIMO*
- **Author(s)**: Adrian Agustin, Xavier Mestre
- **Copyright**: Copyright © 2024 Adrian Agustin, Xavier Mestre (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.08839 (`arXiv:2410.08839v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Lemma II.1 Part 2 (Section II, `bare_jrnl_Oct24.tex:742-748`)**:
   - Part 1 (for general $t_{\mathrm{pol}}, r_{\mathrm{pol}} \le 3$) is formalized verbatim in `norm_radiativeErrorMat_le` and `sup_norm_radiativeErrorMat_le`.
   - For Part 2 ($t_{\mathrm{pol}} = 3$), the printed upper bound uses prefactors $(1 + 2/\pi)\frac{|\xi|^2}{2\pi^2 d_{\inf}^4} + \frac{|\lambda \xi|^2}{2\pi^5 d_{\inf}^6}$. However, for $t_{\mathrm{pol}} = r_{\mathrm{pol}} = 3$, the exact spectral norm is $\|E_{k,m}^{3\times 3}\| = \frac{|\xi|^2}{\pi^2 r_{k,m}^4} + \frac{|\lambda \xi|^2}{4\pi^4 r_{k,m}^6}$ (`Papers.arxiv_2410_08839.l2_opNorm_radiativeErrorMat_exact_three_three`). At element $(0,0)$ with $x_0 = y_0 = 0$ (where $r_{0,0} = z_0 = d_{\inf}$), $\|E_{0,0}^{3\times 3}\| = \frac{|\xi|^2}{\pi^2 z_0^4} + \frac{|\lambda \xi|^2}{4\pi^4 z_0^6}$, which strictly exceeds the printed bound for all $z_0 > 0$, $\lambda > 0$, and $\xi \ne 0$, as verified by `Papers.arxiv_2410_08839.lemma_radiative_part2_literal_false`.
   - Both the counterexample to the literal printed prefactors (`lemma_radiative_part2_literal_false`, `not_forall_sup_norm_radiativeErrorMat_le_literal`, plus the non-vacuity witness `lemma_radiative_part2_nonvacuous`) and the sharp and relaxed bounds (`l2_opNorm_radiativeErrorMat_exact_three_three`, `norm_radiativeErrorMat_le_of_tPol_three`, `sup_norm_radiativeErrorMat_le_of_tPol_three`, `norm_radiativeErrorMat_le_repaired_of_tPol_three`) are formalized in `Papers/arxiv_2410_08839/RadiativeError.lean`, preserving the exact $O(d_{\inf}^{-4}) + O(d_{\inf}^{-6})$ decay rate without affecting downstream claims.
2. **Display formula for $\gamma_y^-$ (Section IV, `bare_jrnl_Oct24.tex:1369-1372`)**:
   - The inline display for $\gamma_y^-$ prints $\sqrt{(L_x - x_0)^2 + z_0^2}$ in the denominators instead of $\sqrt{(L_x + x_0)^2 + z_0^2}$ shown in Figure 2 (`figures/UPAgeometryMain.tex`) and used throughout Appendices A–C. `upaGammaYMinus` uses the consistent $(L_x + x_0)^2$ geometry, while `upaGammaYMinusText` records the literal printed display; `Papers.arxiv_2410_08839.upaGammaYMinus_ne_upaGammaYMinusText` proves they differ whenever $L_x, L_y, z_0 > 0$, $x_0 \ne 0$, and $|y_0| < L_y$.
3. **Display formula for $\psi_6(x)$ (Appendix C, `bare_jrnl_Oct24.tex:2769`)**:
   - In Appendix C (`bare_jrnl_Oct24.tex:2769`), the numerator of the second term of $\psi_6(x)$ prints $R^2(x) - y_0^2$ instead of $R^2(x) + L_y^2 - 2 y_0^2$ (matching the explicit antiderivative evaluation and the ULA limit at $x = x_0 = 0$). `upaPsi6` formalizes the exact integral value `integral_inv_upaR2_cube_eq_upaPsi6`, `upaPsi6Text` captures the literal print, `Papers.arxiv_2410_08839.upaPsi6_eq_upaPsi6Text_iff` proves `upaPsi6 = upaPsi6Text ↔ L_y^2 = y_0^2`, and `Papers.arxiv_2410_08839.upaPsi6_ne_upaPsi6Text` records the strict inequality when $L_y^2 \ne y_0^2$.
4. **Display typo in $\mathcal{T}_{k,m}^{2\times 3}$ (Appendix C, `bare_jrnl_Oct24.tex:2737,2745`)**:
   - The $(1,3)$ and $(3,1)$ entries of $\mathcal{T}_{k,m}^{2\times 3}$ print $z_0 \Delta_k$ instead of $z_0^3 \Delta_k$, whereas the immediately following integral step (`bare_jrnl_Oct24.tex:2757`) uses the correct $z_0^3 \Delta_k$. Our double-integral formulation `upaDoubleInt2x3` uses the exact $z_0^3(x - x_0)$ kernel derived from $H_{k,m}^{2\times 3}(H_{k,m}^{2\times 3})^H$.
5. **Removable $0/0$ singularity in Proposition IV.4 (Section IV, `bare_jrnl_Oct24.tex:1541-1776`)**:
   - The literal printed formula `upaAsymGram2x3` divides by $c_x^\pm = (L_x \mp x_0)/\sqrt{(L_x \mp x_0)^2 + z_0^2}$ and $c_y^\pm = (L_y \mp y_0)/\sqrt{(L_y \mp y_0)^2 + z_0^2}$ in entries $(1,3)$ and $(2,3)$, creating an artificial $0/0$ division along $x_0 = \pm L_x$ or $y_0 = \pm L_y$. Cancelling those factors yields the globally smooth expression `upaAsymGram2x3Smooth` (`upaW2x3SmoothEntry13`, `upaW2x3SmoothEntry23`), which agrees with `upaDoubleInt2x3` everywhere and equals `upaAsymGram2x3` off $x_0 = \pm L_x, y_0 = \pm L_y$ (`upaAsymGram2x3Smooth_eq_upaAsymGram2x3`).
6. **Boundary case of active streams at thresholds (Section III, `bare_jrnl_Oct24.tex:897-908`)**:
   - At exact equality $\mathsf{SNR}_0 = \mathsf{SNR}_{\mathrm{th},1}$ when $\rho_3 < \rho_2 < \rho_1$, only $1$ stream carries strictly positive waterfilling power while the formula $2$ takes the index of the second eigenvalue at its zero-power threshold (`card_pos_waterfillPower_ne_activeStreams3_at_snrTh1`); strict agreement holds away from $\mathsf{SNR}_{\mathrm{th},1}$ and $\mathsf{SNR}_{\mathrm{th},2}$ (`activeStreams3_eq_card_pos`).

## Module Structure & Source Correspondence

| Module | Paper Section / Results | Key Declarations (`Papers.arxiv_2410_08839.*`) |
| --- | --- | --- |
| `Defs.lean` | Section II, Section III, Section IV (ULA & UPA) | `propVec`, `distSq`, `elemDist`, `dInf`, `greenKernelMat`, `elemChannelMat`, `upaChannelMat`, `multiRxChannelMat`, `radiativeErrorMat`, `radiativeGramian`, `normGramian`, `mimoRate`, `snrTh1`, `snrTh2`, `activeStreams3`, `ulaAsymGram3x3`, `ulaAsymGram2x3`, `upaAsymGram3x3`, `upaAsymGram2x3`, `upaAsymGram2x3Smooth` |
| `RadiativeError.lean` | Section II, Lemma II.1, Remark II.2 | `norm_radiativeErrorMat_le`, `sup_norm_radiativeErrorMat_le`, `lemma_radiative_part2_literal_false`, `norm_radiativeErrorMat_le_of_tPol_three`, `norm_radiativeErrorMat_le_repaired_of_tPol_three`, `mimoRate_rotated_eq`, `upaChannelMat_mul_conjTranspose_sub_radiativeGramian_norm_le`, `multiRxChannelMat_block_gramian` |
| `WaterfillingDoF.lean` | Section III (SVD optimality, DoF, thresholds, continuity, high-SNR) | `waterfillCapacity_radiative_eq_normGramian`, `mimoRate_le_waterfillCapacity`, `exists_precoder_mimoRate_eq_waterfillCapacity`, `tendsto_posSemidef_waterfillCapacity_div_logb`, `activeStreams3_eq_card_pos`, `tendsto_eigenvalues₀_of_tendsto_matrix`, `tendsto_waterfillCapacity_of_tendsto_matrix`, `tendsto_waterfillCapacity_sub_logb_det_smul_div_log` |
| `RiemannConvergence.lean` | Riemann convergence helpers (1D & 2D symmetric grids) | `tendsto_upaAverage_of_continuous`, `tendsto_upaAverage_mul_of_continuous`, `tendsto_ulaAverage_of_continuous` |
| `ULA.lean` | Section IV, Proposition IV.1, Proposition IV.2, Appendix B | `normGramian_ula_three_three`, `normGramian_ula_two_three`, `integral_ulaPsi2`..`integral_ulaPsi6`, `tendsto_normGramian_ulaAsymGram3x3`, `tendsto_normGramian_ulaAsymGram2x3`, `ulaAsymGram3x3_posDef`, `ulaAsymGram2x3_posDef`, `tendsto_waterfillCapacity_normGramian_ula3x3`, `tendsto_waterfillCapacity_normGramian_ula2x3`, `tendsto_ula3x3_highSNR`, `tendsto_ula2x3_highSNR`, `ulaAsymGram3x3_smul_invariant`, `ulaAsymGram2x3_smul_invariant` |
| `UPAIntegrals.lean` | Appendix C (double-to-single UPA reductions, $\arctan$-radical primitives) | `integral_inv_upaR2_eq_upaPsi2`..`integral_inv_upaR2_cube_eq_upaPsi6`, `upaPhi2_eq_integral_upaPsi2`, `upaPsi6_eq_upaPsi6Text_iff`, `upaPsi6_ne_upaPsi6Text`, `upaDoubleInt3x3_eq_upaSingleInt3x3`, `upaDoubleInt2x3_eq_upaSingleInt2x3`, `integral_upaArctanRadical32`, `integral_upaArctanRadical52` |
| `UPA.lean` | Section IV, Proposition IV.3, Proposition IV.4 (closed-form evaluation) | `upaSingleInt3x3_eq_upaAsymGram3x3`, `upaDoubleInt3x3_eq_upaAsymGram3x3`, `upaSingleInt2x3_eq_upaAsymGram2x3Smooth`, `upaDoubleInt2x3_eq_upaAsymGram2x3Smooth`, `upaAsymGram2x3Smooth_eq_upaAsymGram2x3`, `upaDoubleInt2x3_eq_upaAsymGram2x3` |
| `UPALimits.lean` | Section IV, Proposition IV.3, Proposition IV.4 (limits, `PosDef`, capacity, high-SNR, scaling, center, ULA slice) | `tendsto_upaPhi2`, `tendsto_normGramian_upaAsymGram3x3`, `tendsto_normGramian_upaAsymGram2x3Smooth`, `tendsto_normGramian_upaAsymGram2x3`, `upaAsymGram3x3_posDef`, `upaAsymGram2x3Smooth_posDef`, `upaAsymGram2x3_posDef`, `tendsto_waterfillCapacity_normGramian_upa3x3`, `tendsto_waterfillCapacity_normGramian_upa2x3Smooth`, `tendsto_upa3x3_highSNR`, `tendsto_upa2x3Smooth_highSNR`, `upaAsymGram3x3_smul_invariant`, `upaAsymGram2x3Smooth_smul_invariant`, `upaAsymGram3x3_diagonal_of_center`, `upaGammaYMinus_ne_upaGammaYMinusText`, `upaPsi_eq_ulaPsi_of_center`, `upa_limits_nonvacuous` |
| `Papers/arxiv_2410_08839.lean` | Top-level umbrella export | Re-exports all 8 package modules |

## Build and Verification

```bash
lake build
```
