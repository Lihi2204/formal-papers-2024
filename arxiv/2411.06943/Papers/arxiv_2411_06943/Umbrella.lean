module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pansheng Li, Dongling Wang, "Asymptotic
   Stability of Many Numerical Schemes for Phase-Field Modeling", arXiv:2411.06943,
   https://arxiv.org/abs/2411.06943, DOI: https://doi.org/10.1007/s10915-025-03147-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06943.Basic
public import Papers.arxiv_2411_06943.EulerSchemes
public import Papers.arxiv_2411_06943.CrankNicolson
public import Papers.arxiv_2411_06943.ImplicitMidpoint
public import Papers.arxiv_2411_06943.ConvexSplitting

/-!
# Asymptotic Stability of Many Numerical Schemes for Phase-Field Modeling

This root module exports the Lean 4 formalization of Pansheng Li and Dongling Wang,
*Asymptotic Stability of Many Numerical Schemes for Phase-Field Modeling*, `arXiv:2411.06943v1`
(`arXiv:2411.06943`, staged manuscript `V4.tex`; published in
*Journal of Scientific Computing*, DOI `10.1007/s10915-025-03147-x`).

Every compiled definition, lemma, theorem, remark, and summary threshold comparison in the source
manuscript is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with all paper declarations isolated inside `namespace Papers.arxiv_2411_06943`.

## Section-to-module mapping

* **Section 1 — Scalar Allen--Cahn ODE, exact trajectory, and continuous energy dissipation**
  (`V4.tex:73-183`, `Papers.arxiv_2411_06943.Basic`):
  cubic reaction `reaction`, double-well potential `potential`, scalar free energy `energy`,
  closed-form exact solution `exactSol` (`hasDerivAt_exactSol`, `exactSol_ode_eq`,
  `tendsto_exactSol_atTop`, `exists_exp_decay_exactSol`), continuous energy dissipation
  (`hasDerivAt_energy_exactSol`, `antitoneOn_energy_exactSol`), and discrete trajectory predicates
  (`ConvergesToSteadyState`, `ConvergesToWrongSteadyState`, `IsMonotoneSeq`,
  `ConvergesMonotonicallyToSteadyState`, `IsEnergyStable`).
* **Section 2 — Explicit and implicit Euler schemes**
  (`V4.tex:185-356`, `Papers.arxiv_2411_06943.EulerSchemes`):
  - Section 2.1 Explicit Euler: `eeResidual`, `IsEESol`, `eeStep`, `eeSeq`,
    `ee_exists_wrongSteadyState`,
    `eeThreshold`, `sInf_range_eeThreshold`, `ee_asymptotic_stability`,
    `ee_not_convergesMonotonically_of_gt_threshold`, `ee_isEnergyStable`.
  - Section 2.2 Implicit Euler (`\label{eq:IE}`, Theorem at `V4.tex:324-333`): `ieResidual`,
    `IsIESol`, `ieStep`, `ieSeq`, `ie_existsUnique_step`, `ie_not_unique_of_gt_sq`, `ieThreshold`,
    `ie_asymptotic_stability`, `ie_isEnergyStable`.
* **Sections 3.1 & 3.2 — Crank--Nicolson and modified Crank--Nicolson schemes**
  (`V4.tex:358-537`, `Papers.arxiv_2411_06943.CrankNicolson`):
  - Section 3.1 Crank--Nicolson (`\label{eq:CN}`, Remark at
    `V4.tex:432-440`): `cnResidual`, `IsCNSol`, `cnStep`, `cnSeq`,
    `cnModEnergy`, `cn_modEnergy_antitone`, `cn_exists_wrongSteadyState_rel`,
    `cn_exists_wrongSteadyState`, `cnThreshold`, `sInf_range_cnThreshold`,
    `cn_convergesMonotonicallyToSteadyState`, `cn_oscillates_of_mem_Ioc`, `cn_isEnergyStable`.
  - Section 3.2 Modified Crank--Nicolson (`\label{eq:modCN1}`, Theorem at
    `V4.tex:515-522`): `modCNDividedReaction`, `modCNDividedReaction_eq`, `modCNResidual`,
    `IsModCNSol`, `modCNStep`, `modCNSeq`, `modCN_energy_step_eq`, `modCN_isEnergyStable`,
    `modCN_exists_wrongSteadyState_rel`, `modCN_exists_wrongSteadyState`, `modCNThreshold`,
    `sInf_range_modCNThreshold`, `modCN_convergesMonotonicallyToSteadyState`.
* **Section 3.3 — Implicit midpoint and variational IM-min schemes**
  (`V4.tex:539-626`, `Papers.arxiv_2411_06943.ImplicitMidpoint`):
  `\label{eq:IM}`,
  `\label{thm:IM2}`: `imResidual`, `IsIMSol`, `imStepEnergy`, `IsIMMinSol`, `IsIMMinSol.isIMSol`,
  `im_not_isMinOn_zero_of_gt`, `isMinOn_imStepEnergy_iff`, `isIMMinSol_iff_isIMSol`, `imStep`,
  `imSeq`, `exists_wrongSteadyState_imSeq`, `imThreshold`, `sInf_range_imThreshold`,
  `im_convergesMonotonically_of_notMem`, `im_isEnergyStable`.
* **Sections 3.4, 4 & 5 — Convex splitting modCN, numerical benchmarks, and Table 1 summary**
  (`V4.tex:629-837`, `Papers.arxiv_2411_06943.ConvexSplitting` and this root module):
  `\label{eq:cs1}`, Theorem at `V4.tex:651-658`, `\label{table1}`:
  `csModCNResidual`, `IsCSModCNSol`, `csModCNStep`, `csModCNSeq`, `existsUnique_isCSModCNSol`,
  `csModCN_isEnergyStable`, `exists_wrongSteadyState_csModCNSeq`, `csModCNThreshold`,
  `sInf_range_csModCNThreshold`, `csModCN_convergesMonotonically_of_notMem`,
  `csModCN_benchmark_nonvacuity`, `table1_inner_threshold_ordering`,
  `table1_outer_threshold_comparisons`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_06943

/-- Cross-scheme comparison of critical monotonicity step thresholds in the inner regime
$|u_0| \le 1$:
$h^*_{\mathrm{EE}} = \frac{\varepsilon^2}{2} < h^*_{\mathrm{CN}} = h^*_{\mathrm{modCN}} =
h^*_{\mathrm{IM}} = h^*_{\mathrm{IE}} = \varepsilon^2 < h^*_{\mathrm{CS\text{-}modCN}} =
2\varepsilon^2$. -/
theorem table1_inner_threshold_ordering {ε u₀ : ℝ} (hε : 0 < ε) (hu₀ : |u₀| ≤ 1) :
    eeThreshold ε u₀ = ε ^ 2 / 2 ∧
      cnThreshold ε u₀ = ε ^ 2 ∧
      modCNThreshold ε u₀ = ε ^ 2 ∧
      imThreshold ε u₀ = ε ^ 2 ∧
      ieThreshold ε = ε ^ 2 ∧
      csModCNThreshold ε u₀ = 2 * ε ^ 2 ∧
      eeThreshold ε u₀ < ieThreshold ε ∧
      ieThreshold ε < csModCNThreshold ε u₀ := by
  have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [eeThreshold_of_abs_le_one hu₀, cnThreshold_of_abs_le_one _ hu₀,
    modCNThreshold_of_abs_le_one _ hu₀, imThreshold_of_abs_le_one _ hu₀,
    ieThreshold_apply, csModCNThreshold_of_abs_le_one _ hu₀]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by linarith, by linarith⟩

/-- Cross-scheme comparison of critical monotonicity step thresholds in the outer regime
$|u_0| > 1$:
$h^*_{\mathrm{EE}}(u_0, \varepsilon) < h^*_{\mathrm{CN}}(u_0, \varepsilon) <
h^*_{\mathrm{modCN}}(u_0, \varepsilon) < h^*_{\mathrm{IM}}(u_0, \varepsilon) <
h^*_{\mathrm{IE}}(\varepsilon) = \varepsilon^2$ and
$h^*_{\mathrm{modCN}}(u_0, \varepsilon) < h^*_{\mathrm{CS\text{-}modCN}}(u_0, \varepsilon)$. -/
theorem table1_outer_threshold_comparisons {ε u₀ : ℝ} (hε : 0 < ε) (hu₀ : 1 < |u₀|) :
    eeThreshold ε u₀ < cnThreshold ε u₀ ∧
      cnThreshold ε u₀ < modCNThreshold ε u₀ ∧
      modCNThreshold ε u₀ < imThreshold ε u₀ ∧
      imThreshold ε u₀ < ieThreshold ε ∧
      modCNThreshold ε u₀ < csModCNThreshold ε u₀ := by
  have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  set r := |u₀|
  have hr_sq : u₀ ^ 2 = r ^ 2 := (sq_abs u₀).symm
  rw [eeThreshold_of_one_lt_abs hu₀, cnThreshold_of_one_lt_abs _ hu₀,
    modCNThreshold_of_one_lt_abs _ hu₀, imThreshold_of_one_lt_abs _ hu₀,
    ieThreshold_apply, csModCNThreshold_of_one_lt_abs _ hu₀, hr_sq]
  have hd1 : 0 < r ^ 2 + r := by nlinarith
  have hd2 : 0 < r ^ 2 + 2 * r + 1 := by nlinarith
  have hd3 : 0 < r ^ 2 + 4 * r + 3 := by nlinarith
  have hd4 : 0 < r ^ 2 + 2 * r - 1 := by nlinarith
  have hp1 : 0 < ε ^ 2 * (r ^ 2 - 1) := mul_pos hsq (by nlinarith)
  have hp2 : 0 < ε ^ 2 * (r ^ 2 + 4 * r - 5) := mul_pos hsq (by nlinarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (by linarith) hd1
  · rw [div_lt_div_iff₀ hd1 hd2]; linarith
  · rw [div_lt_div_iff₀ hd2 hd3]; linarith
  · rw [div_lt_iff₀ hd3]; linarith
  · exact div_lt_div_of_pos_left (by positivity) hd4 (by linarith)

end Papers.arxiv_2411_06943
