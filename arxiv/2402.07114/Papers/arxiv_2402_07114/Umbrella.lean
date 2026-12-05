module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Naman Agarwal, Sujay
   Sanghavi, Inderjit S. Dhillon, "Towards Quantifying the Preconditioning Effect of Adam",
   arXiv:2402.07114 (v1), https://arxiv.org/abs/2402.07114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07114.Defs
public import Papers.arxiv_2402_07114.ScalarDecay
public import Papers.arxiv_2402_07114.MatrixSpectral
public import Papers.arxiv_2402_07114.SpectralContraction
public import Papers.arxiv_2402_07114.UniformInit
public import Papers.arxiv_2402_07114.PerCoordinatePL
public import Papers.arxiv_2402_07114.PerCoordinatePLDecay
public import Papers.arxiv_2402_07114.PerCoordinatePLConvergence
public import Papers.arxiv_2402_07114.DiagonalQuadratic
public import Papers.arxiv_2402_07114.DiagonalLowerBound
public import Papers.arxiv_2402_07114.GeneralQuadDecay
public import Papers.arxiv_2402_07114.GeneralQuadratic
public import Papers.arxiv_2402_07114.FixedPoints
public import Papers.arxiv_2402_07114.FixedPointBalance
public import Papers.arxiv_2402_07114.FixedPointCounterexamples

/-!
# Towards Quantifying the Preconditioning Effect of Adam

Lean 4 formalization of Rudrajit Das, Naman Agarwal, Sujay Sanghavi, and Inderjit S. Dhillon,
*Towards Quantifying the Preconditioning Effect of Adam* (`arXiv:2402.07114v1`, 2024).

All definitions, lemmas, propositions, corollaries, theorems, counterexamples, and repaired
statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with no external megatheorems and no unproved conjecture hypotheses. Empirical simulation tables
and plots in `main-adam.tex` (`tab1`, `fig:adam-expt`) illustrate the theoretical bounds in
dimension `d = 50` and do not state separate mathematical theorems.

## Main declarations

- **Core definitions & scalar decay (`Defs.lean`, `ScalarDecay.lean`)**:
  `Papers.«arxiv-2402.07114».quadObj`, `Papers.«arxiv-2402.07114».quadGrad`,
  `Papers.«arxiv-2402.07114».kappaDiag`, `Papers.«arxiv-2402.07114».jacobiPrecond`,
  `Papers.«arxiv-2402.07114».kappaBar`, `Papers.«arxiv-2402.07114».qHat`,
  `Papers.«arxiv-2402.07114».kappaHat`, `Papers.«arxiv-2402.07114».gdIter`,
  `Papers.«arxiv-2402.07114».adamPaperIter`, `Papers.«arxiv-2402.07114».adamNoMomIter`,
  `Papers.«arxiv-2402.07114».connection_vanilla_adam_eq`,
  `Papers.«arxiv-2402.07114».log_inv_one_sub_ge`, `Papers.«arxiv-2402.07114».twoStageLinearDecay`,
  `Papers.«arxiv-2402.07114».twoStageQuadDecay`.
- **Spectral bounds & contraction (`MatrixSpectral.lean`, `SpectralContraction.lean`)**:
  `Papers.«arxiv-2402.07114».kappaDiag_le_l2CondNumber`,
  `Papers.«arxiv-2402.07114».kappaHat_le_sqrt_kappaDiag_mul_kappaBar`,
  `Papers.«arxiv-2402.07114».IsNuDiagDominant`, `Papers.«arxiv-2402.07114».prop_bar_kappa`,
  `Papers.«arxiv-2402.07114».badKappaBarMat`, `Papers.«arxiv-2402.07114».bad_kappa_bar_eq`,
  `Papers.«arxiv-2402.07114».norm_gBar_adamNoMomIter_succ_le`.
- **Uniform box initialization & tail bounds (`UniformInit.lean`)**:
  `Papers.«arxiv-2402.07114».unifBoxMeasure`, `Papers.«arxiv-2402.07114».lem5_jan3`,
  `Papers.«arxiv-2402.07114».lb_diag_init_event_prob`,
  `Papers.«arxiv-2402.07114».RandomInitAssumption`,
  `Papers.«arxiv-2402.07114».unif_satisfies_randomInit`,
  `Papers.«arxiv-2402.07114».approxDiag_unif_min_gHat_bound_of_le`.
- **Diagonal quadratics & lower bound (`DiagonalQuadratic.lean`, `DiagonalLowerBound.lean`)**:
  `Papers.«arxiv-2402.07114».thm5`, `Papers.«arxiv-2402.07114».lem1_oct1_2`,
  `Papers.«arxiv-2402.07114».lem1_sep30_2`, `Papers.«arxiv-2402.07114».thm3_diag_det`,
  `Papers.«arxiv-2402.07114».thm3_diag`, `Papers.«arxiv-2402.07114».cor_2`,
  `Papers.«arxiv-2402.07114».lb_diag_counterexample`, `Papers.«arxiv-2402.07114».lb_diag_repaired`.
- **General quadratics (`GeneralQuadDecay.lean`, `GeneralQuadratic.lean`)**:
  `Papers.«arxiv-2402.07114».lem3_jan7`, `Papers.«arxiv-2402.07114».lem1_oct1`,
  `Papers.«arxiv-2402.07114».lem1_sep30`, `Papers.«arxiv-2402.07114».lem1_sep30_mini`,
  `Papers.«arxiv-2402.07114».kappaAdam`, `Papers.«arxiv-2402.07114».thm3_det`,
  `Papers.«arxiv-2402.07114».thm3`, `Papers.«arxiv-2402.07114».thm3_approxDiag_unif`,
  `Papers.«arxiv-2402.07114».kappaAdam_le_simple`, `Papers.«arxiv-2402.07114».remark_2_jan8`,
  `Papers.«arxiv-2402.07114».rmk_diag_dom`.
- **Asymptotic fixed points (`FixedPoints.lean`, `FixedPointBalance.lean`,
  `FixedPointCounterexamples.lean`)**:
  `Papers.«arxiv-2402.07114».IsFixedPoint`, `Papers.«arxiv-2402.07114».thm_fixed_pt_trivial`,
  `Papers.«arxiv-2402.07114».thm_fixed_pt_bullet3`,
  `Papers.«arxiv-2402.07114».thm_fixed_pt_bullet1_repaired`,
  `Papers.«arxiv-2402.07114».thm_fixed_pt_bullet2_of_limit`,
  `Papers.«arxiv-2402.07114».thm_fixed_pt_bullet1_existence_counterexample`,
  `Papers.«arxiv-2402.07114».thm_fixed_pt_bullet2_existence_counterexample`,
  `Papers.«arxiv-2402.07114».thm_fixed_pt_bullet1_support_counterexample`,
  `Papers.«arxiv-2402.07114».thm_fixed_pt_bullet2_nonvacuity_witness`.
- **Per-coordinate smoothness & PL (`PerCoordinatePL.lean`, `PerCoordinatePLDecay.lean`,
  `PerCoordinatePLConvergence.lean`)**:
  `Papers.«arxiv-2402.07114».thm_gd_plc`, `Papers.«arxiv-2402.07114».IsPerCoordSmooth`,
  `Papers.«arxiv-2402.07114».IsSmoothDepGlobalPL`, `Papers.«arxiv-2402.07114».cor1_jan20`,
  `Papers.«arxiv-2402.07114».lem11_jan18`, `Papers.«arxiv-2402.07114».lem12_jan18`,
  `Papers.«arxiv-2402.07114».lem2_dec15`, `Papers.«arxiv-2402.07114».lem1_dec15`,
  `Papers.«arxiv-2402.07114».thm_adanorm_plc_full`, `Papers.«arxiv-2402.07114».thm_adanorm_plc`.

## Source correspondence

- Section 3 & Appendix A (`prelim`, `definitions`, `connection-app`, `log-fact`): `Defs.lean`,
  `ScalarDecay.lean`, `MatrixSpectral.lean`.
- Section 4 & Appendices B–G (`thm5`, `thm3-diag`, `cor-2`, `dist`, `thm3`, `remark-2-jan8`,
  `diag-dom`, `prop:bar-kappa`, `rmk-diag-dom`, `bad-kappa-bar`, `lb-diag`, `lem1-sep30-mini`,
  `unif-hard`, `pf-1`, `pf-2`, `lb-diag-pf`, `prop:bar-kappa-pf`, `bad-kappa-bar-pf`):
  `MatrixSpectral.lean`, `SpectralContraction.lean`, `UniformInit.lean`, `DiagonalQuadratic.lean`,
  `DiagonalLowerBound.lean`, `GeneralQuadDecay.lean`, `GeneralQuadratic.lean`.
- Section 4.2 & Appendix H (`sec-fixed-pt`, `thm-fixed-pt`, `pf-thm-fixed-pt`): `FixedPoints.lean`,
  `FixedPointBalance.lean`, `FixedPointCounterexamples.lean`.
- Section 5 & Appendices I–J (`sec-smooth-plc`, `thm-gd-plc`, `def-1-jan20`, `new-PLC`,
  `cor1-jan20`, `thm-adanorm-plc`, `sec-smooth-plc-pf`, `thm-adanorm-plc-full`, `lem1-dec15`,
  `lem2-dec15`, `lem11-jan18`, `lem12-jan18`, `cor1-jan20-pf`): `PerCoordinatePL.lean`,
  `PerCoordinatePLDecay.lean`, `PerCoordinatePLConvergence.lean`.

## Formalization notes

Two compiled-source statement discrepancies in `arXiv:2402.07114v1` — the missing step-size upper
bound (and single-coordinate threshold `2 B` vs. `B`) in `lb-diag` / `lb-diag-pf`, and the
unconditional non-trivial fixed-point existence and full-dimension `d` factor vs. support
cardinality in Bullets 1–2 of `thm-fixed-pt` / `pf-thm-fixed-pt` — are documented with
counterexamples and sharp repaired theorems in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2402_07114

end Papers.arxiv_2402_07114
