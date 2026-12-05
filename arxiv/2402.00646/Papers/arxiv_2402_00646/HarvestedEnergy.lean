module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thien Duc Hua, Mohammadali Mohammadi, Hien
   Quoc Ngo, Michail Matthaiou, "Cell-Free Massive MIMO SWIPT with Beyond Diagonal
   Reconfigurable Intelligent Surfaces", arXiv:2402.00646 (v1),
   https://arxiv.org/abs/2402.00646, DOI: https://doi.org/10.1109/WCNC57260.2024.10571002.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianProjectionCovariance
public import Papers.arxiv_2402_00646.ChannelLmmseMoments
public import Papers.arxiv_2402_00646.Counterexamples
public import Papers.arxiv_2402_00646.PrecodingAndSE
import PaperLib.Probability.RandomMatrix.ComplexGaussianQuartic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Non-Linear Energy Harvesting and Appendix B Second-Moment Identities

Formalizes the sigmoidal non-linear energy-harvesting (EH) model, its zero-input normalization,
positivity and saturation bounds, exact sub-threshold convexity `(-\infty, \chi]` and
super-threshold concavity `[\chi, \infty)` regimes, repaired Jensen lower and upper bounds,
received RF energy expectations, and Appendix B second-moment identities for PMRT and PZF precoders
for `arXiv:2402.00646v1` (Section III.B and Appendix B). Proposition 2 (`Theorem:RF:PPZF`,
`eq:El_average:PPZF`) and its non-vacuity witness live in
`Papers.arxiv_2402_00646.HarvestedEnergyBounds`.

## Main declarations

* `Papers.arxiv_2402_00646.logisticZeroInputOffset_pos`,
  `Papers.arxiv_2402_00646.logisticZeroInputOffset_lt_one`,
  `Papers.arxiv_2402_00646.continuous_logisticHarvestedPower`,
  `Papers.arxiv_2402_00646.continuous_normalizedHarvestedEnergy`:
  positivity, upper bound `< 1` for the zero-input offset `\nu`, and continuity of `\Lambda` and
  `\Phi`.
* `Papers.arxiv_2402_00646.normalizedHarvestedEnergy_zero`,
  `Papers.arxiv_2402_00646.logisticHarvestedPower_nonneg`,
  `Papers.arxiv_2402_00646.logisticHarvestedPower_lt`,
  `Papers.arxiv_2402_00646.logisticHarvestedPower_mono`,
  `Papers.arxiv_2402_00646.normalizedHarvestedEnergy_nonneg`,
  `Papers.arxiv_2402_00646.normalizedHarvestedEnergy_lt`:
  zero-input response `\Phi(0) = 0`, monotonicity, non-negativity for `E \ge 0`, and strict upper
  saturation bounds `\Lambda(E) < \phi` and `\Phi(E) < \phi`.
* `Papers.arxiv_2402_00646.convexOn_logisticHarvestedPower_Iic`,
  `Papers.arxiv_2402_00646.concaveOn_logisticHarvestedPower_Ici`,
  `Papers.arxiv_2402_00646.convexOn_normalizedHarvestedEnergy_Iic`,
  `Papers.arxiv_2402_00646.concaveOn_normalizedHarvestedEnergy_Ici`:
  convexity of `\Lambda` and `\Phi` on `(-\infty, \chi]` and concavity on `[\chi, \infty)`.
* `Papers.arxiv_2402_00646.integral_logisticHarvestedPower_ge_of_ae_le`,
  `Papers.arxiv_2402_00646.integral_normalizedHarvestedEnergy_ge_of_ae_le`,
  `Papers.arxiv_2402_00646.integral_logisticHarvestedPower_le_of_ae_ge`,
  `Papers.arxiv_2402_00646.integral_normalizedHarvestedEnergy_le_of_ae_ge`:
  repaired Jensen lower bound for `E \le \chi` a.s. and complementary upper bound for `E \ge \chi`
  a.s.
* `Papers.arxiv_2402_00646.euReceivedRfEnergy`,
  `Papers.arxiv_2402_00646.euExpectedRfEnergy`,
  `Papers.arxiv_2402_00646.ppzfClosedFormRfEnergy`,
  `Papers.arxiv_2402_00646.integral_euReceivedRfEnergy_eq`:
  received RF energy `E_j(a, \eta^E, \eta^I)`, expected RF energy `Q_j(a, \eta^I, \eta^E)`,
  closed-form PPZF RF energy `Q_j^{\mathrm{PZF}}(a, \eta^I, \eta^E)`, and linearity expansion.
* `Papers.arxiv_2402_00646.integral_normSq_dotProduct_indep_unitPrecoder`,
  `Papers.arxiv_2402_00646.integral_normSq_dotProduct_euChannelEst_pmrtPrecoder`,
  `Papers.arxiv_2402_00646.integral_normSq_dotProduct_trueEuChannel_pmrtPrecoder`:
  Appendix B second-moment identities for PMRT and PZF precoders under both the Gaussian
  estimate model and the exact non-Gaussian cascaded BD-RIS channel law.

## Source correspondence

* `main.tex` (`arXiv:2402.00646v1`, Section III.B, lines 680–784;
  Appendix B, lines 1078–1128):
  * Eq. (24)–(26) (`eq:NLEH`, `eq:PsiEl`, `eq:NLEH:av`, `eq:Jensen`, lines 683–707):
    `logisticZeroInputOffset_pos`, `logisticZeroInputOffset_lt_one`,
    `continuous_logisticHarvestedPower`, `continuous_normalizedHarvestedEnergy`,
    `normalizedHarvestedEnergy_zero`, `logisticHarvestedPower_nonneg`,
    `logisticHarvestedPower_lt`, `logisticHarvestedPower_mono`,
    `normalizedHarvestedEnergy_nonneg`, `normalizedHarvestedEnergy_lt`,
    `convexOn_logisticHarvestedPower_Iic`, `concaveOn_logisticHarvestedPower_Ici`,
    `convexOn_normalizedHarvestedEnergy_Iic`, `concaveOn_normalizedHarvestedEnergy_Ici`,
    `integral_logisticHarvestedPower_ge_of_ae_le`, `integral_normalizedHarvestedEnergy_ge_of_ae_le`,
    `integral_logisticHarvestedPower_le_of_ae_ge`, `integral_normalizedHarvestedEnergy_le_of_ae_ge`.
  * Eq. (27) (`eq:El_average`, lines 712–723): `euReceivedRfEnergy`, `euExpectedRfEnergy`,
    `integral_euReceivedRfEnergy_eq`.
  * Eq. (30) (`eq:El_average:PPZF`, lines 766–779): `ppzfClosedFormRfEnergy`.
  * Appendix B (`appendixHE`, lines 1078–1128):
    `integral_normSq_dotProduct_euChannelEst_pmrtPrecoder`,
    `integral_normSq_dotProduct_trueEuChannel_pmrtPrecoder`,
    `integral_normSq_dotProduct_indep_unitPrecoder`.

## Formalization Notes

* **Convexity domain of the logistic EH function (Section III.B, line 699, `eq:Jensen`)**:
  `\Lambda(E)` is convex only on `(-\infty, \chi]` and concave on `[\chi, \infty)`
  (`counterexample_logistic_jensen_global_convexity` in `Counterexamples.lean`).
  `integral_logisticHarvestedPower_ge_of_ae_le` and
  `integral_normalizedHarvestedEnergy_ge_of_ae_le` restrict to the sub-threshold regime
  `E \le \chi` a.s., while the `*_le_of_ae_ge` theorems provide the upper bound when `E \ge \chi`
  a.s.
* **Missing outer parentheses in `eq:El_average` (Section III.B, lines 713–722)**: Line 722
  closes with `+ 1` without outer parentheses around the sum multiplied by
  `(\tau_c - \tau)\sigma_n^2` (`counterexample_eq_el_average_parenthesization` in
  `Counterexamples.lean`). `euReceivedRfEnergy` and `integral_euReceivedRfEnergy_eq` include the
  outer parentheses consistent with `eq:El_average:PPZF`.
* **Omitted estimation-error power and cascaded non-Gaussianity (Section II.B, `eq:El_average:PPZF`,
  and Appendix B lines 1082–1086)**: Appendix B drops `\tilde{g}_{mj}^E` in Eq. (41) and treats
  `\hat{g}_{mj}^E` as proper complex Gaussian.
  `integral_normSq_dotProduct_euChannelEst_pmrtPrecoder` recovers Eq. (42) under the paper's
  Gaussian-estimate model, while `integral_normSq_dotProduct_trueEuChannel_pmrtPrecoder` retains
  the exact LMMSE estimation-error variance `\delta_{mj} - \gamma_{mj}^E` and the fourth-order
  cascaded trace term `\mathrm{tr}((\bar{\Theta}_{mj})^2)`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix

namespace Papers.arxiv_2402_00646

/-! ### 1. Analytical Properties and Convexity/Concavity Regimes of the Logistic EH Model -/

/-- The zero-input logistic offset `\nu = 1 / (1 + \exp(\xi \chi))` is strictly positive. -/
theorem logisticZeroInputOffset_pos (ξ χ : ℝ) : 0 < logisticZeroInputOffset ξ χ := by
  rw [logisticZeroInputOffset_def]
  positivity

/-- The zero-input logistic offset `\nu = 1 / (1 + \exp(\xi \chi))` is strictly less than `1`. -/
theorem logisticZeroInputOffset_lt_one (ξ χ : ℝ) : logisticZeroInputOffset ξ χ < 1 := by
  simp only [logisticZeroInputOffset_def]
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (ξ * χ)]

/-- Continuity of the logistic harvested power curve `E \mapsto \Lambda(E)`. -/
@[fun_prop]
theorem continuous_logisticHarvestedPower (φ ξ χ : ℝ) :
    Continuous (logisticHarvestedPower φ ξ χ) := by
  rw [funext (logisticHarvestedPower_def φ ξ χ)]
  refine continuous_const.div (continuous_const.add ?_) (fun _ ↦ by positivity)
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))

/-- Continuity of the normalized harvested energy `E \mapsto \Phi(E)`. -/
@[fun_prop]
theorem continuous_normalizedHarvestedEnergy (φ ξ χ : ℝ) :
    Continuous (normalizedHarvestedEnergy φ ξ χ) := by
  rw [funext (normalizedHarvestedEnergy_def φ ξ χ)]
  exact ((continuous_logisticHarvestedPower φ ξ χ).sub continuous_const).div_const _

/-- Zero-input response property (`eq:NLEH`, line 687): `\Phi(0) = 0`. -/
theorem normalizedHarvestedEnergy_zero (φ ξ χ : ℝ) :
    normalizedHarvestedEnergy φ ξ χ 0 = 0 := by
  simp only [normalizedHarvestedEnergy_def, logisticHarvestedPower_def,
    logisticZeroInputOffset_def]
  have harg : -ξ * ((0 : ℝ) - χ) = ξ * χ := by ring
  rw [harg]
  have hnum : φ / (1 + Real.exp (ξ * χ)) - φ * (1 / (1 + Real.exp (ξ * χ))) = 0 := by ring
  rw [hnum, zero_div]

/-- Non-negativity of the logistic harvested power `\Lambda(E) \ge 0` when `\phi \ge 0`. -/
theorem logisticHarvestedPower_nonneg {φ ξ χ E : ℝ} (hφ : 0 ≤ φ) :
    0 ≤ logisticHarvestedPower φ ξ χ E := by
  rw [logisticHarvestedPower_def]
  positivity

/-- Strict upper bound `\Lambda(E) < \phi` for `\phi > 0`. -/
theorem logisticHarvestedPower_lt {φ ξ χ E : ℝ} (hφ : 0 < φ) :
    logisticHarvestedPower φ ξ χ E < φ := by
  simp only [logisticHarvestedPower_def]
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.exp_pos (-ξ * (E - χ))]

/-- Monotonicity of `\Lambda(E)` in `E` for `\phi \ge 0` and `\xi \ge 0`. -/
theorem logisticHarvestedPower_mono {φ ξ χ E₁ E₂ : ℝ} (hφ : 0 ≤ φ) (hξ : 0 ≤ ξ) (hE : E₁ ≤ E₂) :
    logisticHarvestedPower φ ξ χ E₁ ≤ logisticHarvestedPower φ ξ χ E₂ := by
  simp only [logisticHarvestedPower_def]
  refine div_le_div_of_nonneg_left hφ (by positivity) (add_le_add_right ?_ 1)
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Non-negativity of the normalized harvested energy `\Phi(E) \ge 0` for `E \ge 0`, `\phi \ge 0`,
and `\xi \ge 0`. -/
theorem normalizedHarvestedEnergy_nonneg {φ ξ χ E : ℝ} (hφ : 0 ≤ φ) (hξ : 0 ≤ ξ) (hE : 0 ≤ E) :
    0 ≤ normalizedHarvestedEnergy φ ξ χ E := by
  have h0 : normalizedHarvestedEnergy φ ξ χ 0 = 0 := normalizedHarvestedEnergy_zero φ ξ χ
  rw [← h0]
  simp only [normalizedHarvestedEnergy_def]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (logisticHarvestedPower_mono hφ hξ hE) _)
    (sub_nonneg.mpr (logisticZeroInputOffset_lt_one ξ χ).le)

/-- Strict upper saturation bound `\Phi(E) < \phi` for `\phi > 0`. -/
theorem normalizedHarvestedEnergy_lt {φ ξ χ E : ℝ} (hφ : 0 < φ) :
    normalizedHarvestedEnergy φ ξ χ E < φ := by
  have hden : 0 < 1 - logisticZeroInputOffset ξ χ :=
    sub_pos.mpr (logisticZeroInputOffset_lt_one ξ χ)
  simp only [normalizedHarvestedEnergy_def]
  rw [div_lt_iff₀ hden]
  linarith [logisticHarvestedPower_lt (ξ := ξ) (χ := χ) (E := E) hφ]

private noncomputable def logisticDeriv1 (φ ξ χ E : ℝ) : ℝ :=
  φ * ξ * Real.exp (-ξ * (E - χ)) / (1 + Real.exp (-ξ * (E - χ))) ^ 2

private noncomputable def logisticDeriv2 (φ ξ χ E : ℝ) : ℝ :=
  φ * ξ ^ 2 * Real.exp (-ξ * (E - χ)) * (Real.exp (-ξ * (E - χ)) - 1) /
    (1 + Real.exp (-ξ * (E - χ))) ^ 3

private lemma hasDerivAt_logisticHarvestedPower (φ ξ χ x : ℝ) :
    HasDerivAt (logisticHarvestedPower φ ξ χ) (logisticDeriv1 φ ξ χ x) x := by
  have hlin : HasDerivAt (fun E : ℝ ↦ -ξ * (E - χ)) (-ξ) x := by
    simpa using ((hasDerivAt_id x).sub_const χ).const_mul (-ξ)
  have hexp : HasDerivAt (fun E : ℝ ↦ Real.exp (-ξ * (E - χ)))
      (Real.exp (-ξ * (x - χ)) * (-ξ)) x := hlin.exp
  have hden : HasDerivAt (fun E : ℝ ↦ 1 + Real.exp (-ξ * (E - χ)))
      (Real.exp (-ξ * (x - χ)) * (-ξ)) x := hexp.const_add 1
  have hinv := (hden.inv (by positivity)).const_mul φ
  change HasDerivAt (logisticHarvestedPower φ ξ χ) _ x at hinv
  refine hinv.congr_deriv ?_
  dsimp only [logisticDeriv1]
  have hd : 1 + Real.exp (-ξ * (x - χ)) ≠ 0 := by positivity
  field_simp [hd]

private lemma hasDerivAt_logisticDeriv1 (φ ξ χ x : ℝ) :
    HasDerivAt (logisticDeriv1 φ ξ χ) (logisticDeriv2 φ ξ χ x) x := by
  have hlin : HasDerivAt (fun E : ℝ ↦ -ξ * (E - χ)) (-ξ) x := by
    simpa using ((hasDerivAt_id x).sub_const χ).const_mul (-ξ)
  have hexp : HasDerivAt (fun E : ℝ ↦ Real.exp (-ξ * (E - χ)))
      (Real.exp (-ξ * (x - χ)) * (-ξ)) x := hlin.exp
  have hden : HasDerivAt (fun E : ℝ ↦ 1 + Real.exp (-ξ * (E - χ)))
      (Real.exp (-ξ * (x - χ)) * (-ξ)) x := hexp.const_add 1
  have hsq : HasDerivAt (fun E : ℝ ↦ (1 + Real.exp (-ξ * (E - χ))) ^ 2)
      (2 * (1 + Real.exp (-ξ * (x - χ))) ^ (2 - 1) * (Real.exp (-ξ * (x - χ)) * (-ξ))) x :=
    hden.pow 2
  have hquot := ((hexp.const_mul (φ * ξ)).div hsq (by positivity))
  change HasDerivAt (logisticDeriv1 φ ξ χ) _ x at hquot
  refine hquot.congr_deriv ?_
  dsimp only [logisticDeriv2]
  have hd : 1 + Real.exp (-ξ * (x - χ)) ≠ 0 := by positivity
  field_simp [hd]
  ring

/-- **Convexity on the sub-threshold regime `(-\infty, \chi]`**: for `\phi \ge 0` and `\xi \ge 0`,
the logistic harvested power `\Lambda(E)` is convex on `Set.Iic \chi`. -/
theorem convexOn_logisticHarvestedPower_Iic {φ ξ χ : ℝ} (hφ : 0 ≤ φ) (hξ : 0 ≤ ξ) :
    ConvexOn ℝ (Set.Iic χ) (logisticHarvestedPower φ ξ χ) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Iic χ)
    (continuous_logisticHarvestedPower φ ξ χ).continuousOn
    (fun x _ ↦ (hasDerivAt_logisticHarvestedPower φ ξ χ x).hasDerivWithinAt)
    (fun x _ ↦ (hasDerivAt_logisticDeriv1 φ ξ χ x).hasDerivWithinAt)
    (fun x hx ↦ ?_)
  rw [interior_Iic] at hx
  dsimp only [logisticDeriv2]
  have hexp_ge : 1 ≤ Real.exp (-ξ * (x - χ)) :=
    Real.one_le_exp (by nlinarith [hx.le])
  have hnum : 0 ≤ φ * ξ ^ 2 * Real.exp (-ξ * (x - χ)) * (Real.exp (-ξ * (x - χ)) - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hφ (sq_nonneg ξ)) (Real.exp_nonneg _))
      (sub_nonneg.mpr hexp_ge)
  exact div_nonneg hnum (by positivity)

/-- **Concavity on the super-threshold regime `[\chi, \infty)`**: for `\phi \ge 0` and `\xi \ge 0`,
the logistic harvested power `\Lambda(E)` is concave on `Set.Ici \chi`. -/
theorem concaveOn_logisticHarvestedPower_Ici {φ ξ χ : ℝ} (hφ : 0 ≤ φ) (hξ : 0 ≤ ξ) :
    ConcaveOn ℝ (Set.Ici χ) (logisticHarvestedPower φ ξ χ) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici χ)
    (continuous_logisticHarvestedPower φ ξ χ).continuousOn
    (fun x _ ↦ (hasDerivAt_logisticHarvestedPower φ ξ χ x).hasDerivWithinAt)
    (fun x _ ↦ (hasDerivAt_logisticDeriv1 φ ξ χ x).hasDerivWithinAt)
    (fun x hx ↦ ?_)
  rw [interior_Ici] at hx
  dsimp only [logisticDeriv2]
  have hexp_le : Real.exp (-ξ * (x - χ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hx.le])
  have hnum : φ * ξ ^ 2 * Real.exp (-ξ * (x - χ)) * (Real.exp (-ξ * (x - χ)) - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hφ (sq_nonneg ξ)) (Real.exp_nonneg _))
      (sub_nonpos.mpr hexp_le)
  exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)

/-- Convexity of the normalized harvested energy `\Phi(E)` on `(-\infty, \chi]` for `\phi \ge 0`
and `\xi \ge 0`. -/
theorem convexOn_normalizedHarvestedEnergy_Iic {φ ξ χ : ℝ} (hφ : 0 ≤ φ) (hξ : 0 ≤ ξ) :
    ConvexOn ℝ (Set.Iic χ) (normalizedHarvestedEnergy φ ξ χ) := by
  let c : ℝ := (1 - logisticZeroInputOffset ξ χ)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (sub_nonneg.mpr (logisticZeroInputOffset_lt_one ξ χ).le)
  have heq : normalizedHarvestedEnergy φ ξ χ =
      fun E ↦ c • logisticHarvestedPower φ ξ χ E +
        (-φ * logisticZeroInputOffset ξ χ * c) := by
    funext E
    simp only [normalizedHarvestedEnergy_def, c, smul_eq_mul]
    ring
  rw [heq]
  exact ((convexOn_logisticHarvestedPower_Iic hφ hξ).smul hc).add_const _

/-- Concavity of the normalized harvested energy `\Phi(E)` on `[\chi, \infty)` for `\phi \ge 0`
and `\xi \ge 0`. -/
theorem concaveOn_normalizedHarvestedEnergy_Ici {φ ξ χ : ℝ} (hφ : 0 ≤ φ) (hξ : 0 ≤ ξ) :
    ConcaveOn ℝ (Set.Ici χ) (normalizedHarvestedEnergy φ ξ χ) := by
  let c : ℝ := (1 - logisticZeroInputOffset ξ χ)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (sub_nonneg.mpr (logisticZeroInputOffset_lt_one ξ χ).le)
  have heq : normalizedHarvestedEnergy φ ξ χ =
      fun E ↦ c • logisticHarvestedPower φ ξ χ E +
        (-φ * logisticZeroInputOffset ξ χ * c) := by
    funext E
    simp only [normalizedHarvestedEnergy_def, c, smul_eq_mul]
    ring
  rw [heq]
  exact ((concaveOn_logisticHarvestedPower_Ici hφ hξ).smul hc).add_const _

private lemma integrable_logisticHarvestedPower_comp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {φ ξ χ : ℝ} (hφ : 0 ≤ φ)
    {E : Ω → ℝ} (hE : AEMeasurable E μ) :
    Integrable (fun ω ↦ logisticHarvestedPower φ ξ χ (E ω)) μ := by
  have haes : AEStronglyMeasurable (fun ω ↦ logisticHarvestedPower φ ξ χ (E ω)) μ :=
    ((continuous_logisticHarvestedPower φ ξ χ).measurable.comp_aemeasurable hE).aestronglyMeasurable
  refine Integrable.of_bound haes φ ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_of_nonneg (logisticHarvestedPower_nonneg hφ)]
  by_cases hφ0 : φ = 0
  · subst hφ0; simp [logisticHarvestedPower_def]
  · exact (logisticHarvestedPower_lt (lt_of_le_of_ne hφ (Ne.symm hφ0))).le

private lemma integrable_normalizedHarvestedEnergy_comp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {φ ξ χ : ℝ} (hφ : 0 ≤ φ)
    {E : Ω → ℝ} (hE : AEMeasurable E μ) :
    Integrable (fun ω ↦ normalizedHarvestedEnergy φ ξ χ (E ω)) μ := by
  simp only [normalizedHarvestedEnergy_def]
  exact ((integrable_logisticHarvestedPower_comp hφ hE).sub (integrable_const _)).div_const _

/-- **Repaired Jensen lower bound for `\Lambda` (`eq:Jensen`, line 703)**: whenever `E \le \chi`
almost surely, `\Lambda(\mathbb{E}[E]) \le \mathbb{E}[\Lambda(E)]`. -/
theorem integral_logisticHarvestedPower_ge_of_ae_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {φ ξ χ : ℝ} (hφ : 0 ≤ φ) (hξ : 0 ≤ ξ)
    {E : Ω → ℝ} (hE_meas : AEMeasurable E μ) (hE_int : Integrable E μ)
    (hE_le : ∀ᵐ ω ∂μ, E ω ≤ χ) :
    logisticHarvestedPower φ ξ χ (∫ ω, E ω ∂μ) ≤
      ∫ ω, logisticHarvestedPower φ ξ χ (E ω) ∂μ :=
  (convexOn_logisticHarvestedPower_Iic hφ hξ).map_integral_le
    (continuous_logisticHarvestedPower φ ξ χ).continuousOn isClosed_Iic hE_le hE_int
    (integrable_logisticHarvestedPower_comp hφ hE_meas)

/-- **Repaired Jensen lower bound for `\Phi` (`eq:NLEH:av_bound`, line 759)**: whenever `E \le \chi`
almost surely, `\Phi(\mathbb{E}[E]) \le \mathbb{E}[\Phi(E)]`. -/
theorem integral_normalizedHarvestedEnergy_ge_of_ae_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {φ ξ χ : ℝ} (hφ : 0 ≤ φ) (hξ : 0 ≤ ξ)
    {E : Ω → ℝ} (hE_meas : AEMeasurable E μ) (hE_int : Integrable E μ)
    (hE_le : ∀ᵐ ω ∂μ, E ω ≤ χ) :
    normalizedHarvestedEnergy φ ξ χ (∫ ω, E ω ∂μ) ≤
      ∫ ω, normalizedHarvestedEnergy φ ξ χ (E ω) ∂μ :=
  (convexOn_normalizedHarvestedEnergy_Iic hφ hξ).map_integral_le
    (continuous_normalizedHarvestedEnergy φ ξ χ).continuousOn isClosed_Iic hE_le hE_int
    (integrable_normalizedHarvestedEnergy_comp hφ hE_meas)

/-- **Complementary Jensen upper bound for `\Lambda` in the super-threshold regime**: whenever
`\chi \le E` almost surely, `\mathbb{E}[\Lambda(E)] \le \Lambda(\mathbb{E}[E])`. -/
theorem integral_logisticHarvestedPower_le_of_ae_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {φ ξ χ : ℝ} (hφ : 0 ≤ φ) (hξ : 0 ≤ ξ)
    {E : Ω → ℝ} (hE_meas : AEMeasurable E μ) (hE_int : Integrable E μ)
    (hE_ge : ∀ᵐ ω ∂μ, χ ≤ E ω) :
    ∫ ω, logisticHarvestedPower φ ξ χ (E ω) ∂μ ≤
      logisticHarvestedPower φ ξ χ (∫ ω, E ω ∂μ) :=
  (concaveOn_logisticHarvestedPower_Ici hφ hξ).le_map_integral
    (continuous_logisticHarvestedPower φ ξ χ).continuousOn isClosed_Ici hE_ge hE_int
    (integrable_logisticHarvestedPower_comp hφ hE_meas)

/-- **Complementary Jensen upper bound for `\Phi` in the super-threshold regime**: whenever
`\chi \le E` almost surely, `\mathbb{E}[\Phi(E)] \le \Phi(\mathbb{E}[E])`. -/
theorem integral_normalizedHarvestedEnergy_le_of_ae_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {φ ξ χ : ℝ} (hφ : 0 ≤ φ) (hξ : 0 ≤ ξ)
    {E : Ω → ℝ} (hE_meas : AEMeasurable E μ) (hE_int : Integrable E μ)
    (hE_ge : ∀ᵐ ω ∂μ, χ ≤ E ω) :
    ∫ ω, normalizedHarvestedEnergy φ ξ χ (E ω) ∂μ ≤
      normalizedHarvestedEnergy φ ξ χ (∫ ω, E ω ∂μ) :=
  (concaveOn_normalizedHarvestedEnergy_Ici hφ hξ).le_map_integral
    (continuous_normalizedHarvestedEnergy φ ξ χ).continuousOn isClosed_Ici hE_ge hE_int
    (integrable_normalizedHarvestedEnergy_comp hφ hE_meas)

/-! ### 2. Received RF Energy and Appendix B Second-Moment Identities -/

/-- Received RF energy `E_j(a, \eta^E, \eta^I)` at EU `j` over the downlink payload duration
`\tau_c - \tau` with noise variance `\sigma_n^2` (`eq:El_average`, lines 712–723). Here `gE_sig`
denotes the effective channel in the desired EU beamforming term (`\hat{g}_{mj}^E` under the
high-SNR approximation of Appendix B Eq. (41), or `g_{mj}^E` in the exact model). -/
@[expose] noncomputable def euReceivedRfEnergy {Ω : Type*} {M K J L : ℕ} (τ τc σnSq : ℝ)
    (a : Fin M → ℝ) (ρd : ℝ) (ηI : Fin M → Fin K → ℝ) (ηE : Fin M → Fin J → ℝ)
    (gE_sig gE : Ω → Fin M → Fin J → Fin L → ℂ)
    (wI : Ω → Fin M → Fin K → Fin L → ℂ) (wE : Ω → Fin M → Fin J → Fin L → ℂ)
    (j : Fin J) (ω : Ω) : ℝ :=
  (τc - τ) * σnSq *
    (ρd * ∑ m : Fin M, (1 - a m) * ηE m j * ‖star (gE_sig ω m j) ⬝ᵥ wE ω m j‖ ^ 2 +
      ρd * ∑ j' ∈ Finset.univ.erase j, ∑ m : Fin M, (1 - a m) * ηE m j' *
        ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2 +
      ρd * ∑ k : Fin K, ∑ m : Fin M, a m * ηI m k *
        ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2 + 1)

/-- Expected received RF energy `Q_j(a, \eta^I, \eta^E) = \mathbb{E}[E_j(a, \eta^E, \eta^I)]`
(`eq:Jensen`, `eq:El_average`, lines 706–723). -/
@[expose] noncomputable def euExpectedRfEnergy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M K J L : ℕ} (τ τc σnSq : ℝ) (a : Fin M → ℝ) (ρd : ℝ)
    (ηI : Fin M → Fin K → ℝ) (ηE : Fin M → Fin J → ℝ)
    (gE_sig gE : Ω → Fin M → Fin J → Fin L → ℂ)
    (wI : Ω → Fin M → Fin K → Fin L → ℂ) (wE : Ω → Fin M → Fin J → Fin L → ℂ)
    (j : Fin J) : ℝ :=
  ∫ ω, euReceivedRfEnergy τ τc σnSq a ρd ηI ηE gE_sig gE wI wE j ω ∂μ

/-- Closed-form expected received RF energy `Q_j^{\mathrm{PZF}}(a, \eta^I, \eta^E)` under PZF
precoding at I-APs and PMRT precoding at E-APs (`eq:El_average:PPZF`, lines 766–779). -/
@[expose] noncomputable def ppzfClosedFormRfEnergy {M K J : ℕ} (L : ℕ) (τ τc σnSq : ℝ)
    (a : Fin M → ℝ) (ρd : ℝ) (ηI : Fin M → Fin K → ℝ) (ηE : Fin M → Fin J → ℝ)
    (δE γE : Fin M → Fin J → ℝ) (j : Fin J) : ℝ :=
  (τc - τ) * σnSq * ρd *
    (((L : ℝ) - (K : ℝ) + 1) * ∑ m : Fin M, (1 - a m) * ηE m j * γE m j +
      (∑ j' ∈ Finset.univ.erase j, ∑ m : Fin M, (1 - a m) * ηE m j' * δE m j) +
      (∑ k : Fin K, ∑ m : Fin M, a m * ηI m k * δE m j) + 1 / ρd)

/-- Linearity expansion of `euExpectedRfEnergy` (`eq:El_average`, lines 713–723, with the outer
parentheses around the sum multiplied by `(\tau_c - \tau)\sigma_n^2`). -/
theorem integral_euReceivedRfEnergy_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M K J L : ℕ} (τ τc σnSq : ℝ) (a : Fin M → ℝ) (ρd : ℝ)
    (ηI : Fin M → Fin K → ℝ) (ηE : Fin M → Fin J → ℝ)
    (gE_sig gE : Ω → Fin M → Fin J → Fin L → ℂ)
    (wI : Ω → Fin M → Fin K → Fin L → ℂ) (wE : Ω → Fin M → Fin J → Fin L → ℂ) (j : Fin J)
    (hint_sig : ∀ m, Integrable (fun ω ↦ ‖star (gE_sig ω m j) ⬝ᵥ wE ω m j‖ ^ 2) μ)
    (hint_wE : ∀ j' ∈ Finset.univ.erase j, ∀ m,
      Integrable (fun ω ↦ ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2) μ)
    (hint_wI : ∀ k m, Integrable (fun ω ↦ ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2) μ) :
    euExpectedRfEnergy μ τ τc σnSq a ρd ηI ηE gE_sig gE wI wE j =
      (τc - τ) * σnSq *
        (ρd * ∑ m : Fin M, (1 - a m) * ηE m j *
            ∫ ω, ‖star (gE_sig ω m j) ⬝ᵥ wE ω m j‖ ^ 2 ∂μ +
          ρd * ∑ j' ∈ Finset.univ.erase j, ∑ m : Fin M, (1 - a m) * ηE m j' *
            ∫ ω, ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2 ∂μ +
          ρd * ∑ k : Fin K, ∑ m : Fin M, a m * ηI m k *
            ∫ ω, ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2 ∂μ + 1) := by
  let f1 : Ω → ℝ := fun ω ↦
    ρd * ∑ m : Fin M, (1 - a m) * ηE m j * ‖star (gE_sig ω m j) ⬝ᵥ wE ω m j‖ ^ 2
  let f2 : Ω → ℝ := fun ω ↦ ρd * ∑ j' ∈ Finset.univ.erase j, ∑ m : Fin M,
    (1 - a m) * ηE m j' * ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2
  let f3 : Ω → ℝ := fun ω ↦ ρd * ∑ k : Fin K, ∑ m : Fin M,
    a m * ηI m k * ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2
  have hi1 : Integrable f1 μ :=
    (integrable_finsetSum Finset.univ fun m _ ↦ (hint_sig m).const_mul _).const_mul _
  have hi2 : Integrable f2 μ :=
    (integrable_finsetSum _ fun j' hj' ↦
      integrable_finsetSum Finset.univ fun m _ ↦ (hint_wE j' hj' m).const_mul _).const_mul _
  have hi3 : Integrable f3 μ :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦ (hint_wI k m).const_mul _).const_mul _
  simp only [euExpectedRfEnergy, euReceivedRfEnergy, integral_const_mul]
  refine congrArg (((τc - τ) * σnSq) * ·) ?_
  change ∫ ω, ((f1 ω + f2 ω) + f3 ω) + (1 : ℝ) ∂μ = _
  rw [integral_add (f := fun ω ↦ (f1 ω + f2 ω) + f3 ω) (g := fun _ ↦ (1 : ℝ))
      ((hi1.add hi2).add hi3) (integrable_const (1 : ℝ)),
    integral_add (f := fun ω ↦ f1 ω + f2 ω) (g := f3) (hi1.add hi2) hi3,
    integral_add (f := f1) (g := f2) hi1 hi2]
  simp only [f1, f2, f3, integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [integral_finsetSum Finset.univ fun m _ ↦ (hint_sig m).const_mul _,
    integral_finsetSum _ fun j' hj' ↦
      integrable_finsetSum Finset.univ fun m _ ↦ (hint_wE j' hj' m).const_mul _,
    integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦ (hint_wI k m).const_mul _]
  simp_rw [integral_const_mul]
  have hs2 :
      (∑ j' ∈ Finset.univ.erase j,
          ∫ ω, ∑ m : Fin M, (1 - a m) * ηE m j' * ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2 ∂μ) =
        ∑ j' ∈ Finset.univ.erase j, ∑ m : Fin M, (1 - a m) * ηE m j' *
          ∫ ω, ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2 ∂μ := by
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    rw [integral_finsetSum Finset.univ fun m _ ↦ (hint_wE j' hj' m).const_mul _]
    simp_rw [integral_const_mul]
  have hs3 :
      (∑ k : Fin K,
          ∫ ω, ∑ m : Fin M, a m * ηI m k * ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2 ∂μ) =
        ∑ k : Fin K, ∑ m : Fin M, a m * ηI m k *
          ∫ ω, ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2 ∂μ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun m _ ↦ (hint_wI k m).const_mul _]
    simp_rw [integral_const_mul]
  rw [hs2, hs3]

/-- **Appendix B Eq. (43)–(44) (`appendixHE`, lines 1118–1126)**: whenever an EU channel vector
`g_E` has isotropic covariance `\delta_{mj} I_L` and is independent of a unit-mean-square precoding
vector `w` (`\mathbb{E}[\|w\|^2] = 1`), `\mathbb{E}[\|(g_E)^H w\|^2] = \delta_{mj}`. -/
theorem integral_normSq_dotProduct_indep_unitPrecoder {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L : ℕ} {gE w : Ω → Fin L → ℂ} {δmj : ℝ}
    (_hgE_meas : ∀ l, Measurable fun ω ↦ gE ω l)
    (hw_meas : ∀ l, Measurable fun ω ↦ w ω l)
    (hgE_mem : ∀ l, MemLp (fun ω ↦ gE ω l) 2 μ)
    (hw_int : Integrable (fun ω ↦ vecNormSq (w ω)) μ)
    (hgE_cov : ∀ l₁ l₂ : Fin L,
      ∫ ω, gE ω l₁ * star (gE ω l₂) ∂μ = if l₁ = l₂ then (δmj : ℂ) else 0)
    (hw_norm : ∫ ω, vecNormSq (w ω) ∂μ = 1)
    (hind : IndepFun gE w μ) :
    Integrable (fun ω ↦ ‖star (gE ω) ⬝ᵥ w ω‖ ^ 2) μ ∧
      ∫ ω, ‖star (gE ω) ⬝ᵥ w ω‖ ^ 2 ∂μ = δmj := by
  have hw_lp : ∀ l : Fin L, MemLp (fun ω ↦ w ω l) 2 μ := by
    intro l
    rw [memLp_two_iff_integrable_sq_norm (hw_meas l).aestronglyMeasurable]
    refine hw_int.mono'
      ((continuous_norm.measurable.comp (hw_meas l)).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), vecNormSq_apply]
    exact Finset.single_le_sum (fun l' _ ↦ sq_nonneg (‖w ω l'‖)) (Finset.mem_univ l)
  let fg1 : Fin L → Fin L → (Fin L → ℂ) → ℂ := fun l₁ l₂ z ↦ star (z l₁) * z l₂
  let fg2 : Fin L → Fin L → (Fin L → ℂ) → ℂ := fun l₁ l₂ z ↦ z l₁ * star (z l₂)
  have hfg1_meas : ∀ l₁ l₂ : Fin L, Measurable (fg1 l₁ l₂) := fun l₁ l₂ ↦
    ((continuous_star.comp (continuous_apply l₁)).mul (continuous_apply l₂)).measurable
  have hfg2_meas : ∀ l₁ l₂ : Fin L, Measurable (fg2 l₁ l₂) := fun l₁ l₂ ↦
    ((continuous_apply l₁).mul (continuous_star.comp (continuous_apply l₂))).measurable
  have hind_l : ∀ l₁ l₂ : Fin L, IndepFun (fg1 l₁ l₂ ∘ gE) (fg2 l₁ l₂ ∘ w) μ :=
    fun l₁ l₂ ↦ hind.comp (hfg1_meas l₁ l₂) (hfg2_meas l₁ l₂)
  have hint_term : ∀ l₁ l₂ : Fin L,
      Integrable (fun ω ↦ (star (gE ω l₁) * gE ω l₂) * (w ω l₁ * star (w ω l₂))) μ :=
    fun l₁ l₂ ↦ (hind_l l₁ l₂).integrable_mul
      ((hgE_mem l₁).star.integrable_mul (hgE_mem l₂))
      ((hw_lp l₁).integrable_mul (hw_lp l₂).star)
  have hnorm_eq : (fun ω ↦ ‖star (gE ω) ⬝ᵥ w ω‖ ^ 2) =
      fun ω ↦ (∑ l₁ : Fin L, ∑ l₂ : Fin L,
        (star (gE ω l₁) * gE ω l₂) * (w ω l₁ * star (w ω l₂))).re := by
    funext ω
    have h1 : ((‖star (gE ω) ⬝ᵥ w ω‖ ^ 2 : ℝ) : ℂ) =
        (star (gE ω) ⬝ᵥ w ω) * star (star (gE ω) ⬝ᵥ w ω) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [← Complex.ofReal_re (‖star (gE ω) ⬝ᵥ w ω‖ ^ 2), h1]
    congr 1; simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ by ring
  have hint_row : ∀ l₁ : Fin L, Integrable (fun ω ↦
      ∑ l₂ : Fin L, (star (gE ω l₁) * gE ω l₂) * (w ω l₁ * star (w ω l₂))) μ :=
    fun l₁ ↦ integrable_finsetSum Finset.univ fun l₂ _ ↦ hint_term l₁ l₂
  have hint_sum : Integrable (fun ω ↦
      ∑ l₁ : Fin L, ∑ l₂ : Fin L, (star (gE ω l₁) * gE ω l₂) * (w ω l₁ * star (w ω l₂))) μ :=
    integrable_finsetSum Finset.univ fun l₁ _ ↦ hint_row l₁
  have hre := RCLike.reCLM.integral_comp_comm hint_sum
  simp only [RCLike.reCLM_apply, RCLike.re_eq_complex_re] at hre
  refine ⟨by rw [hnorm_eq]; exact hint_sum.re, ?_⟩
  rw [hnorm_eq, hre, integral_finsetSum Finset.univ fun l₁ _ ↦ hint_row l₁, Complex.re_sum]
  have hterm_val : ∀ l₁ l₂ : Fin L,
      ∫ ω, (star (gE ω l₁) * gE ω l₂) * (w ω l₁ * star (w ω l₂)) ∂μ =
        if l₁ = l₂ then (δmj : ℂ) * ∫ ω, w ω l₁ * star (w ω l₁) ∂μ else 0 := by
    intro l₁ l₂
    change ∫ ω, (fg1 l₁ l₂ ∘ gE) ω * (fg2 l₁ l₂ ∘ w) ω ∂μ = _
    rw [(hind_l l₁ l₂).integral_fun_mul_eq_mul_integral
      ((hgE_mem l₁).star.integrable_mul (hgE_mem l₂)).aestronglyMeasurable
      ((hw_lp l₁).integrable_mul (hw_lp l₂).star).aestronglyMeasurable]
    have hcomm : (∫ ω, fg1 l₁ l₂ (gE ω) ∂μ) = ∫ ω, gE ω l₂ * star (gE ω l₁) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp only [fg1]; ring)
    change (∫ ω, fg1 l₁ l₂ (gE ω) ∂μ) * ∫ ω, w ω l₁ * star (w ω l₂) ∂μ = _
    rw [hcomm, hgE_cov l₂ l₁]
    by_cases hl : l₁ = l₂
    · subst hl; simp
    · simp [hl, Ne.symm hl]
  have hrow : ∀ l₁ : Fin L,
      (∫ ω, ∑ l₂ : Fin L, (star (gE ω l₁) * gE ω l₂) * (w ω l₁ * star (w ω l₂)) ∂μ).re =
        δmj * ∫ ω, ‖w ω l₁‖ ^ 2 ∂μ := by
    intro l₁
    rw [integral_finsetSum Finset.univ fun l₂ _ ↦ hint_term l₁ l₂]
    simp_rw [hterm_val l₁, Finset.sum_ite_eq Finset.univ l₁]
    have hw_sq : ∫ ω, w ω l₁ * star (w ω l₁) ∂μ = ((∫ ω, ‖w ω l₁‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      have hc : (fun ω ↦ w ω l₁ * star (w ω l₁)) = fun ω ↦ ((‖w ω l₁‖ ^ 2 : ℝ) : ℂ) :=
        funext fun ω ↦ by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      have hofR := Complex.ofRealCLM.integral_comp_comm
        ((memLp_two_iff_integrable_sq_norm (hw_meas l₁).aestronglyMeasurable).mp (hw_lp l₁))
      simp only [Complex.ofRealCLM_apply] at hofR
      rw [hc, hofR]
    simp only [Finset.mem_univ, ↓reduceIte, hw_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hrow, ← Finset.mul_sum]
  rw [← integral_finsetSum Finset.univ fun l _ ↦
    (memLp_two_iff_integrable_sq_norm (hw_meas l).aestronglyMeasurable).mp (hw_lp l)]
  simp_rw [← vecNormSq_apply]
  rw [hw_norm, mul_one]

private lemma measurable_channelNormSq' {L : ℕ} : Measurable (channelNormSq : (Fin L → ℂ) → ℝ) := by
  unfold channelNormSq
  exact Finset.measurable_sum Finset.univ fun l _ ↦
    (continuous_norm.measurable.comp (measurable_pi_apply l)).pow_const 2

private lemma posDef_diagonal_ofReal' {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) :
    (Matrix.diagonal fun k : Fin K ↦ (γ k : ℂ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; by_cases hij : i = j <;> simp [hij, eq_comm], fun x hx ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin K, x k ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  have hdot : star x ⬝ᵥ (Matrix.diagonal fun k : Fin K ↦ (γ k : ℂ)) *ᵥ x =
      ((∑ k : Fin K, γ k * ‖x k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : star (x k) * ((γ k : ℂ) * x k) = (γ k : ℂ) * (x k * star (x k)) := by ring
    rw [h1, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [hdot]
  have hpos : (0 : ℝ) < ∑ k : Fin K, γ k * ‖x k‖ ^ 2 :=
    Finset.sum_pos' (fun k _ ↦ mul_nonneg (hγ k).le (sq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (hγ k₀) (sq_pos_of_pos (norm_pos_iff.mpr hk₀))⟩
  exact_mod_cast hpos

private lemma posSemidef_ofReal_smul_one' {L : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)).PosSemidef := by
  have heq : (c : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) = c • (1 : Matrix (Fin L) (Fin L) ℂ) := by
    ext i j; simp [Complex.real_smul]
  rw [heq]; exact Matrix.PosSemidef.one.smul hc

private lemma measurableSet_isUnit_det_gram' {L K : ℕ} :
    MeasurableSet {G : Matrix (Fin L) (Fin K) ℂ | IsUnit (Gᴴ * G).det} := by
  have hgram : Measurable (fun G : Matrix (Fin L) (Fin K) ℂ ↦ Gᴴ * G) := by
    refine Measurable.of_eval_matrix _ fun _ _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.measurable_sum Finset.univ fun _ _ ↦
      (continuous_star.measurable.comp Matrix.measurable_apply).mul Matrix.measurable_apply
  rw [show {G : Matrix (Fin L) (Fin K) ℂ | IsUnit (Gᴴ * G).det} =
    (fun G : Matrix (Fin L) (Fin K) ℂ ↦ (Gᴴ * G).det) ⁻¹' {0}ᶜ by ext G; simp [isUnit_iff_ne_zero]]
  exact (continuous_id.matrix_det.measurable.comp hgram) (measurableSet_singleton 0).compl

private lemma normSq_quadForm_orthProjCompl_le {L K : ℕ}
    {G : Matrix (Fin L) (Fin K) ℂ} (hG : IsUnit (Gᴴ * G).det) (v : Fin L → ℂ) :
    ‖star v ⬝ᵥ (Matrix.orthProjCompl G *ᵥ v)‖ ^ 2 ≤ (L : ℝ) ^ 2 * channelNormSq v ^ 2 := by
  have h1 : ‖star v ⬝ᵥ (Matrix.orthProjCompl G *ᵥ v)‖ ≤ (L : ℝ) * channelNormSq v := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    calc ‖∑ l : Fin L, star (v l) * ∑ l' : Fin L, Matrix.orthProjCompl G l l' * v l'‖
        ≤ ∑ l : Fin L, ‖v l‖ * ∑ l' : Fin L, ‖v l'‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [norm_mul, norm_star]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
          exact Finset.sum_le_sum fun l' _ ↦ by
            rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _)
              (Matrix.norm_orthProjCompl_apply_le_one hG l l')
      _ = (∑ l : Fin L, ‖v l‖) ^ 2 := by rw [sq, Finset.sum_mul]
      _ ≤ (L : ℝ) * channelNormSq v := by
          simpa [channelNormSq_def, Finset.card_univ, Fintype.card_fin, mul_comm] using
            Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
              (fun l ↦ ‖v l‖) (fun _ ↦ (1 : ℝ))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rwa [mul_pow] at hsq

private lemma trace_orthProjCompl_re_eq {L K : ℕ}
    {G : Matrix (Fin L) (Fin K) ℂ} (hG : IsUnit (Gᴴ * G).det) :
    (Matrix.orthProjCompl G).trace.re = (L : ℝ) - (K : ℝ) := by
  have htr : (Matrix.orthProjCompl G).trace = ((L : ℂ) - (K : ℂ)) := by
    rw [Matrix.orthProjCompl_def, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      Matrix.mul_assoc, Matrix.trace_mul_comm G, Matrix.mul_assoc (Gᴴ * G)⁻¹ Gᴴ G,
      Matrix.nonsing_inv_mul _ hG, Matrix.trace_one, Fintype.card_fin]
  rw [htr, Complex.sub_re, Complex.natCast_re, Complex.natCast_re]

private lemma integrable_quadForm_orthProjCompl_normSq {L K : ℕ} (hKL : K < L)
    {γI : Fin K → ℝ} (hγI : ∀ k, 0 < γI k) {γE : ℝ} :
    Integrable (fun p : Matrix (Fin L) (Fin K) ℂ × (Fin L → ℂ) ↦
        ‖star p.2 ⬝ᵥ (Matrix.orthProjCompl p.1 *ᵥ p.2)‖ ^ 2)
      ((complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI k : ℂ))).prod
        (properComplexGaussianMeasure (0 : Fin L → ℂ) ((γE : ℂ) • 1))) := by
  let μI := complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI k : ℂ))
  let μE := properComplexGaussianMeasure (0 : Fin L → ℂ) ((γE : ℂ) • 1)
  have hmeas : Measurable (fun p : Matrix (Fin L) (Fin K) ℂ × (Fin L → ℂ) ↦
      ‖star p.2 ⬝ᵥ (Matrix.orthProjCompl p.1 *ᵥ p.2)‖ ^ 2) := by
    refine (continuous_norm.measurable.comp ?_).pow_const 2
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
    have hf1 : Measurable (fun p : Matrix (Fin L) (Fin K) ℂ × (Fin L → ℂ) ↦ star (p.2 l)) :=
      continuous_star.measurable.comp ((measurable_pi_apply l).comp measurable_snd)
    have hf2 : Measurable (fun p : Matrix (Fin L) (Fin K) ℂ × (Fin L → ℂ) ↦
        ∑ l' : Fin L, Matrix.orthProjCompl p.1 l l' * p.2 l') :=
      Finset.measurable_sum Finset.univ fun l' _ ↦
        ((Matrix.measurable_apply : Measurable fun M : Matrix (Fin L) (Fin L) ℂ ↦ M l l').comp
          (measurable_orthProjCompl.comp measurable_fst)).mul
          ((measurable_pi_apply l').comp measurable_snd)
    exact hf1.mul hf2
  have hint_E : Integrable (fun v : Fin L → ℂ ↦ (L : ℝ) ^ 2 * channelNormSq v ^ 2) μE := by
    have h4 := integrable_quadForm_mul_quadForm_properComplexGaussianMeasure
      ((γE : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) 1 1
    have hpt : (fun v : Fin L → ℂ ↦ channelNormSq v ^ 2) =
        fun v ↦ ((star v ⬝ᵥ (1 : Matrix (Fin L) (Fin L) ℂ) *ᵥ v) *
          (star v ⬝ᵥ (1 : Matrix (Fin L) (Fin L) ℂ) *ᵥ v)).re := by
      funext v
      rw [Matrix.one_mulVec, ← ofReal_channelNormSq_eq_dotProduct, ← Complex.ofReal_mul,
        Complex.ofReal_re, sq]
    have h4' : Integrable (fun v : Fin L → ℂ ↦ channelNormSq v ^ 2) μE := by
      rw [hpt]; exact Complex.reCLM.integrable_comp h4
    exact h4'.const_mul _
  refine (hint_E.comp_snd μI).mono' hmeas.aestronglyMeasurable ?_
  have hset : MeasurableSet {p : Matrix (Fin L) (Fin K) ℂ × (Fin L → ℂ) |
      IsUnit (p.1ᴴ * p.1).det} := measurable_fst measurableSet_isUnit_det_gram'
  have hae_prod : ∀ᵐ p ∂(μI.prod μE), IsUnit (p.1ᴴ * p.1).det := by
    rw [Measure.ae_prod_iff_ae_ae hset]
    filter_upwards [ae_isUnit_det_conjTranspose_mul_iuEstMatrix hKL.le hγI] with _ hG
    exact Filter.Eventually.of_forall fun _ ↦ hG
  filter_upwards [hae_prod] with p hp
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact normSq_quadForm_orthProjCompl_le hp p.2

private lemma pmrtProjMatrix_def' {L K : ℕ} (Ghmu : Matrix (Fin L) (Fin K) ℂ) :
    pmrtProjMatrix Ghmu = Matrix.orthProjCompl Ghmu := rfl

private lemma pmrtPrecoder_def' (L K : ℕ) (γmjE : ℝ)
    (Ghmu : Matrix (Fin L) (Fin K) ℂ) (ghmjE : Fin L → ℂ) :
    pmrtPrecoder L K γmjE Ghmu ghmjE =
      (pmrtNormFactor L K γmjE : ℂ) • (pmrtProjMatrix Ghmu *ᵥ ghmjE) := rfl

/-- **Appendix B Eq. (42) (`appendixHE`, lines 1087–1116)**: under the Gaussian channel estimate
model `\hat{g}_{mj}^E \sim \mathcal{CN}(0, \gamma_{mj}^E I_L)` independent of the IU channel
estimate matrix `\hat{G}_m^I \sim \mathcal{CN}_{L, K}(0, \mathrm{diag}(\gamma_{m1}^I, \ldots,
\gamma_{mK}^I))` with `1 < L` and `K < L`,
`\mathbb{E}[\|(\hat{g}_{mj}^E)^H w_{E,mj}^{\mathrm{PMRT}}\|^2] = (L - K + 1)\gamma_{mj}^E`. -/
theorem integral_normSq_dotProduct_euChannelEst_pmrtPrecoder {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L K : ℕ} (_hL : 1 < L) (hKL : K < L)
    {γI : Fin K → ℝ} (hγI : ∀ k, 0 < γI k) {γE : ℝ} (hγE : 0 < γE)
    (Ghmu : Ω → Matrix (Fin L) (Fin K) ℂ) (ghatE : Ω → Fin L → ℂ)
    (hGhmu_law : HasLaw Ghmu
      (complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI k : ℂ))) μ)
    (hghatE_law : HasLaw ghatE
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((γE : ℂ) • 1)) μ)
    (hind : IndepFun Ghmu ghatE μ) :
    Integrable (fun ω ↦
        ‖star (ghatE ω) ⬝ᵥ pmrtPrecoder L K γE (Ghmu ω) (ghatE ω)‖ ^ 2) μ ∧
      ∫ ω, ‖star (ghatE ω) ⬝ᵥ pmrtPrecoder L K γE (Ghmu ω) (ghatE ω)‖ ^ 2 ∂μ =
        ((L : ℝ) - (K : ℝ) + 1) * γE := by
  let SigmaI := Matrix.diagonal fun k : Fin K ↦ (γI k : ℂ)
  let SigmaE := (γE : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)
  let μI := complexGaussianMatrix L K 0 SigmaI
  let μE := properComplexGaussianMeasure (0 : Fin L → ℂ) SigmaE
  have hSigmaE : SigmaE.PosSemidef := posSemidef_ofReal_smul_one' hγE.le
  have hprod_law : HasLaw (fun ω ↦ (Ghmu ω, ghatE ω)) (μI.prod μE) μ :=
    hind.hasLaw_prod hGhmu_law hghatE_law
  let f : Matrix (Fin L) (Fin K) ℂ × (Fin L → ℂ) → ℝ := fun p ↦
    ‖star p.2 ⬝ᵥ pmrtPrecoder L K γE p.1 p.2‖ ^ 2
  have hf_eq : f = fun p ↦ pmrtNormFactor L K γE ^ 2 *
      ‖star p.2 ⬝ᵥ (Matrix.orthProjCompl p.1 *ᵥ p.2)‖ ^ 2 := by
    funext p
    simp only [f, pmrtPrecoder_def', pmrtProjMatrix_def', dotProduct_smul, smul_eq_mul, norm_mul,
      mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hf_meas : Measurable f := by
    refine (continuous_norm.measurable.comp ?_).pow_const 2
    simp only [dotProduct, Pi.star_apply]
    refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
    have hf1 : Measurable (fun p : Matrix (Fin L) (Fin K) ℂ × (Fin L → ℂ) ↦ star (p.2 l)) :=
      continuous_star.measurable.comp ((measurable_pi_apply l).comp measurable_snd)
    have hf2 : Measurable (fun p : Matrix (Fin L) (Fin K) ℂ × (Fin L → ℂ) ↦
        pmrtPrecoder L K γE p.1 p.2 l) :=
      (measurable_pi_apply l).comp (measurable_pmrtPrecoder L K γE)
    exact hf1.mul hf2
  have hf_int : Integrable f (μI.prod μE) := by
    rw [hf_eq]
    exact (integrable_quadForm_orthProjCompl_normSq hKL hγI).const_mul _
  refine ⟨by
    have h1 := hf_int
    rw [← hprod_law.map_eq] at h1
    exact (integrable_map_measure hf_meas.aestronglyMeasurable hprod_law.aemeasurable).mp h1, ?_⟩
  have hmap : ∫ ω, f (Ghmu ω, ghatE ω) ∂μ = ∫ p, f p ∂(μI.prod μE) :=
    hprod_law.integral_comp hf_meas.aestronglyMeasurable
  change ∫ ω, f (Ghmu ω, ghatE ω) ∂μ = _
  rw [hmap, hf_eq, integral_const_mul,
    integral_prod _ (integrable_quadForm_orthProjCompl_normSq hKL hγI)]
  have hae_inner :
      (fun G : Matrix (Fin L) (Fin K) ℂ ↦
        ∫ Z : Fin L → ℂ, ‖star Z ⬝ᵥ (Matrix.orthProjCompl G *ᵥ Z)‖ ^ 2 ∂μE) =ᵐ[μI]
      fun _ ↦ ((L : ℝ) - (K : ℝ)) * ((L : ℝ) - (K : ℝ) + 1) * γE ^ 2 := by
    filter_upwards [ae_isUnit_det_conjTranspose_mul_iuEstMatrix hKL.le hγI] with G hG
    let B := Matrix.orthProjCompl G
    have hB_herm : B.IsHermitian := Matrix.orthProjCompl_conjTranspose G
    have hB_idem : B * B = B := Matrix.orthProjCompl_mul_orthProjCompl hG
    have hB_tr : B.trace.re = (L : ℝ) - (K : ℝ) := trace_orthProjCompl_re_eq hG
    dsimp only [μE]
    rw [integral_normSq_quadForm_isHermitian_properComplexGaussianMeasure hSigmaE hB_herm]
    have hSB : SigmaE * B = (γE : ℂ) • B := by
      dsimp only [SigmaE]; rw [Matrix.smul_mul, Matrix.one_mul]
    have hSBSB : SigmaE * B * SigmaE * B = (γE ^ 2 : ℂ) • B := by
      rw [Matrix.mul_assoc (SigmaE * B) SigmaE B, hSB, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hB_idem, sq]
    rw [hSBSB, hSB, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have hre1 : ((γE ^ 2 : ℂ) * B.trace).re = γE ^ 2 * B.trace.re := by
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    have hre2 : ((γE : ℂ) * B.trace).re = γE * B.trace.re := Complex.re_ofReal_mul γE B.trace
    rw [hre1, hre2, hB_tr]
    ring
  rw [integral_congr_ae hae_inner, integral_const, probReal_univ, one_smul,
    pmrtNormFactor_sq hKL.le hγE.le]
  have hLK_ne : (L : ℝ) - (K : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (by omega : L ≠ K))
  have hγE_ne : γE ≠ 0 := hγE.ne'
  field_simp

private lemma integral_normSq_quadForm_orthProjCompl_vec {L K : ℕ}
    {γI : Fin K → ℝ} (hL : 1 < L) (hKL : K ≤ L) (hγI : ∀ k, 0 < γI k)
    (v : Fin L → ℂ) :
    ∫ G : Matrix (Fin L) (Fin K) ℂ, ‖star v ⬝ᵥ (Matrix.orthProjCompl G *ᵥ v)‖ ^ 2
        ∂complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI k : ℂ)) =
      (((L : ℝ) - (K : ℝ)) * ((L : ℝ) - (K : ℝ) + 1) / ((L : ℝ) * ((L : ℝ) + 1))) *
        channelNormSq v ^ 2 := by
  let SigmaI := Matrix.diagonal fun k : Fin K ↦ (γI k : ℂ)
  let μI := complexGaussianMatrix L K 0 SigmaI
  have hSigmaI : SigmaI.PosDef := posDef_diagonal_ofReal' hγI
  have hpt : (fun G : Matrix (Fin L) (Fin K) ℂ ↦
      ‖star v ⬝ᵥ (Matrix.orthProjCompl G *ᵥ v)‖ ^ 2) =
      fun G ↦ ((star v ⬝ᵥ (Matrix.orthProjCompl G *ᵥ v)) *
        (star v ⬝ᵥ (Matrix.orthProjCompl G *ᵥ v))).re := by
    funext G
    have hself : star (star v ⬝ᵥ (Matrix.orthProjCompl G *ᵥ v)) =
        star v ⬝ᵥ (Matrix.orthProjCompl G *ᵥ v) := by
      rw [← Matrix.star_dotProduct, Matrix.star_mulVec,
        ← Matrix.dotProduct_mulVec, Matrix.orthProjCompl_conjTranspose]
    have hnorm : ((‖star v ⬝ᵥ (Matrix.orthProjCompl G *ᵥ v)‖ ^ 2 : ℝ) : ℂ) =
        (star v ⬝ᵥ (Matrix.orthProjCompl G *ᵥ v)) *
          (star v ⬝ᵥ (Matrix.orthProjCompl G *ᵥ v)) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, hself]
    rw [← Complex.ofReal_re (‖star v ⬝ᵥ (Matrix.orthProjCompl G *ᵥ v)‖ ^ 2), hnorm]
  have hint_c : Integrable (fun G : Matrix (Fin L) (Fin K) ℂ ↦
      (star v ⬝ᵥ (Matrix.orthProjCompl G *ᵥ v)) *
        (star v ⬝ᵥ (Matrix.orthProjCompl G *ᵥ v))) μI := by
    have hmeas : Measurable (fun G : Matrix (Fin L) (Fin K) ℂ ↦
        (star v ⬝ᵥ (Matrix.orthProjCompl G *ᵥ v)) *
          (star v ⬝ᵥ (Matrix.orthProjCompl G *ᵥ v))) := by
      have h1 : Measurable (fun G : Matrix (Fin L) (Fin K) ℂ ↦
          star v ⬝ᵥ (Matrix.orthProjCompl G *ᵥ v)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        exact Finset.measurable_sum Finset.univ fun l _ ↦
          measurable_const.mul (Finset.measurable_sum Finset.univ fun l' _ ↦
            ((Matrix.measurable_apply : Measurable fun M : Matrix (Fin L) (Fin L) ℂ ↦ M l l').comp
              measurable_orthProjCompl).mul measurable_const)
      exact h1.mul h1
    refine (integrable_const ((L : ℝ) ^ 2 * channelNormSq v ^ 2)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_isUnit_det_conjTranspose_mul_iuEstMatrix hKL hγI] with G hG
    rw [norm_mul, ← sq]
    exact normSq_quadForm_orthProjCompl_le hG v
  have hre := RCLike.reCLM.integral_comp_comm hint_c
  simp only [RCLike.reCLM_apply, RCLike.re_eq_complex_re] at hre
  rw [hpt, hre,
    integral_mul_quadForm_orthProjCompl_complexGaussianMatrix hL hKL hSigmaI v v v v,
    ← ofReal_channelNormSq_eq_dotProduct, Nat.cast_sub hKL, Nat.cast_sub (by omega : 1 ≤ L),
    Nat.cast_add, Nat.cast_one]
  have hval :
      (((L : ℂ) - (K : ℂ)) * ((L : ℂ) ^ 2 - (L : ℂ) * (K : ℂ) - 1) /
          ((L : ℂ) * ((L : ℂ) - 1) * ((L : ℂ) + 1)) *
          (channelNormSq v : ℂ) * (channelNormSq v : ℂ) +
        (K : ℂ) * ((L : ℂ) - (K : ℂ)) / ((L : ℂ) * ((L : ℂ) - 1) * ((L : ℂ) + 1)) *
          (channelNormSq v : ℂ) * (channelNormSq v : ℂ)) =
      (((((L : ℝ) - (K : ℝ)) * ((L : ℝ) ^ 2 - (L : ℝ) * (K : ℝ) - 1) /
            ((L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) + 1)) +
          (K : ℝ) * ((L : ℝ) - (K : ℝ)) /
            ((L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) + 1))) *
        channelNormSq v ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hval, Complex.ofReal_re]
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL1 : (L : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    linarith
  have hLp1 : (L : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hL0, hL1, hLp1]
  ring

/-- **Exact Non-Gaussian Cascaded BD-RIS Counterpart to Appendix B Eq. (41)–(42)**: on the true
non-Gaussian BD-RIS aggregated channel `g_{mj}^E = h_{mj}^E + H_m^H \Theta z_j` and its LMMSE
estimate `\hat{g}_{mj}^E` (`ChannelLmmseMoments.lean`),
`\mathbb{E}[\|(g_{mj}^E)^H w_{E,mj}^{\mathrm{PMRT}}\|^2] = (L - K + 1)\gamma_{mj}^E +`
`(\delta_{mj} - \gamma_{mj}^E) + ((L - K + 1)/\gamma_{mj}^E) (c s)^2`
`\mathrm{tr}((\bar{\Theta}_{mj})^2)`. -/
theorem integral_normSq_dotProduct_trueEuChannel_pmrtPrecoder {L K N : ℕ}
    (hL : 1 < L) (hKL : K < L) {τ ρu βmjE : ℝ} (hτ : 0 < τ) (hρ : 0 < ρu) (hβ : 0 < βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) {γI : Fin K → ℝ} (hγI : ∀ k, 0 < γI k) :
    let δmj := effectiveEuGain βmjE Θ Ωm Ψj
    let γmjE := estVariance τ ρu δmj
    let c := lmmseScale τ ρu δmj
    let s := Real.sqrt (τ * ρu)
    let μ := ((euChannelProductLaw L N βmjE Ωm Ψj).prod
        (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)).prod
      (complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI k : ℂ)))
    ∫ ω, ‖star (euAggregatedChannel Θ ω.1.1.1 ω.1.1.2.1 ω.1.1.2.2) ⬝ᵥ
          pmrtPrecoder L K γmjE ω.2
            (channelEstimate τ ρu δmj
              (euAggregatedChannel Θ ω.1.1.1 ω.1.1.2.1 ω.1.1.2.2) ω.1.2)‖ ^ 2 ∂μ =
      ((L : ℝ) - (K : ℝ) + 1) * γmjE + (δmj - γmjE) +
        (((L : ℝ) - (K : ℝ) + 1) / γmjE) * (c * s) ^ 2 *
          ((effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.re) := by
  intro δmj γmjE c s μ
  let μ_g := euChannelProductLaw L N βmjE Ωm Ψj
  let μ_w := properComplexGaussianMeasure (0 : Fin L → ℂ) 1
  let μI := complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI k : ℂ))
  have hSigmaI : (Matrix.diagonal fun k : Fin K ↦ (γI k : ℂ)).PosDef :=
    posDef_diagonal_ofReal' hγI
  have hδ_pos : 0 < δmj := lt_of_lt_of_le hβ (by
    dsimp only [δmj]
    rw [effectiveEuGain_def]
    linarith [effectiveCascadedCov_trace_re_nonneg hΩ hΨ Θ])
  have hγE_pos : 0 < γmjE := estVariance_pos hτ hρ hδ_pos
  let gfn : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) → Fin L → ℂ :=
    fun r ↦ euAggregatedChannel Θ r.1 r.2.1 r.2.2
  have hgfn_meas : Measurable gfn := measurable_euAggregatedChannel Θ
  have hsplit : ∀ (r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ))
      (w : Fin L → ℂ) (G : Matrix (Fin L) (Fin K) ℂ),
      star (gfn r) ⬝ᵥ (Matrix.orthProjCompl G *ᵥ channelEstimate τ ρu δmj (gfn r) w) =
        ((c * s : ℝ) : ℂ) * (star (gfn r) ⬝ᵥ (Matrix.orthProjCompl G *ᵥ gfn r)) +
          star ((c : ℂ) • (Matrix.orthProjCompl G *ᵥ gfn r)) ⬝ᵥ w := by
    intro r w G
    have hce : channelEstimate τ ρu δmj (gfn r) w = ((c * s : ℝ) : ℂ) • gfn r + (c : ℂ) • w := by
      ext l; simp only [channelEstimate_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c, s]
      push_cast; ring
    have hstarB : star ((c : ℂ) • (Matrix.orthProjCompl G *ᵥ gfn r)) ⬝ᵥ w =
        (c : ℂ) * (star (gfn r) ⬝ᵥ (Matrix.orthProjCompl G *ᵥ w)) := by
      rw [star_smul, smul_dotProduct, smul_eq_mul, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.orthProjCompl_conjTranspose G, Complex.star_def, Complex.conj_ofReal]
    rw [hce, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hstarB]
  have hquad_exp : ∀ (z₁ : ℂ) (u w : Fin L → ℂ),
      ‖z₁ + star u ⬝ᵥ w‖ ^ 2 =
        ‖z₁‖ ^ 2 + ‖star u ⬝ᵥ w‖ ^ 2 + 2 * (z₁ * star (star u ⬝ᵥ w)).re := by
    intro z₁ u w
    have h1 : ((‖z₁ + star u ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) =
        (z₁ + star u ⬝ᵥ w) * star (z₁ + star u ⬝ᵥ w) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have h2 : ((‖z₁‖ ^ 2 : ℝ) : ℂ) = z₁ * star z₁ := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have h3 : ((‖star u ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) = (star u ⬝ᵥ w) * star (star u ⬝ᵥ w) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have h4 : (((2 * (z₁ * star (star u ⬝ᵥ w)).re : ℝ) : ℂ)) =
        z₁ * star (star u ⬝ᵥ w) + (star u ⬝ᵥ w) * star z₁ := by
      have hconj : star (z₁ * star (star u ⬝ᵥ w)) = (star u ⬝ᵥ w) * star z₁ := by
        rw [star_mul', star_star]; ring
      rw [← hconj, Complex.star_def, ← Complex.add_conj]
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_add, Complex.ofReal_add, h1, h2, h3, h4, star_add]
    ring
  have hw_dot_int : ∀ u : Fin L → ℂ, Integrable (fun w : Fin L → ℂ ↦ star u ⬝ᵥ w) μ_w := by
    intro u; simp only [dotProduct, Pi.star_apply]
    exact integrable_finsetSum Finset.univ fun l _ ↦
      ((memLp_apply_properComplexGaussianMeasure (0 : Fin L → ℂ) 1 l 1 (by simp)).integrable
        le_rfl).const_mul _
  have hw_dot_zero : ∀ u : Fin L → ℂ, ∫ w : Fin L → ℂ, star u ⬝ᵥ w ∂μ_w = 0 := by
    intro u; simp only [dotProduct, Pi.star_apply]
    rw [integral_finsetSum Finset.univ fun l _ ↦
      ((memLp_apply_properComplexGaussianMeasure (0 : Fin L → ℂ) 1 l 1 (by simp)).integrable
        le_rfl).const_mul _]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hint_id : Integrable (id : (Fin L → ℂ) → (Fin L → ℂ)) μ_w :=
      integrable_pi_iff.mpr fun j ↦
        (memLp_apply_properComplexGaussianMeasure (0 : Fin L → ℂ) 1 j 2 (by simp)).integrable
          (by norm_num)
    have hz : ∫ z : Fin L → ℂ, z l ∂μ_w = 0 := by
      simpa [μ_w, integral_id_properComplexGaussianMeasure] using
        (ContinuousLinearMap.proj l : (Fin L → ℂ) →L[ℝ] ℂ).integral_comp_comm hint_id
    rw [integral_const_mul, hz, mul_zero]
  have hw_dot_normSq : ∀ u : Fin L → ℂ,
      Integrable (fun w : Fin L → ℂ ↦ ‖star u ⬝ᵥ w‖ ^ 2) μ_w ∧
        ∫ w : Fin L → ℂ, ‖star u ⬝ᵥ w‖ ^ 2 ∂μ_w = channelNormSq u := by
    intro u
    by_cases hu : channelNormSq u = 0
    · have hu0 : u = 0 := by
        ext l
        have hsum0 : ∑ l' : Fin L, ‖u l'‖ ^ 2 = 0 := hu
        have hl0 : ‖u l‖ ^ 2 = 0 := le_antisymm
          ((Finset.single_le_sum (fun l' _ ↦ sq_nonneg ‖u l'‖) (Finset.mem_univ l)).trans hsum0.le)
          (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hl0)
      subst hu0; simp [channelNormSq_def]
    · have hu_pos : 0 < channelNormSq u :=
        lt_of_le_of_ne (channelNormSq_nonneg u) (Ne.symm hu)
      let a : ℝ := Real.sqrt (channelNormSq u)
      let u_unit : Fin L → ℂ := (a⁻¹ : ℂ) • u
      have hu_norm : vecNormSq u_unit = 1 := by
        rw [vecNormSq_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
          Real.sq_sqrt hu_pos.le, vecNormSq_apply, ← channelNormSq_def, inv_mul_cancel₀ hu_pos.ne']
      have hw_cov : ∀ l₁ l₂ : Fin L,
          ∫ w : Fin L → ℂ, w l₁ * star (w l₂) ∂μ_w = if l₁ = l₂ then (1 : ℂ) else 0 := by
        intro l₁ l₂
        have h := integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin L → ℂ)
          (Matrix.PosDef.one.posSemidef : (1 : Matrix (Fin L) (Fin L) ℂ).PosSemidef) l₁ l₂
        simpa [Pi.zero_apply, sub_zero, Matrix.one_apply] using h
      have hunit := integral_normSq_dotProduct_indep_unitPrecoder (μ := μ_w)
        (gE := id) (w := fun _ ↦ u_unit) (δmj := 1)
        (fun l ↦ measurable_pi_apply l) (fun _ ↦ measurable_const)
        (fun l ↦ memLp_apply_properComplexGaussianMeasure (0 : Fin L → ℂ) 1 l 2 (by simp))
        (integrable_const _) hw_cov
        (by simp only [integral_const, probReal_univ, one_smul, hu_norm])
        (indepFun_const_right id u_unit)
      have hpt_u : (fun w : Fin L → ℂ ↦ ‖star u ⬝ᵥ w‖ ^ 2) =
          fun w ↦ channelNormSq u * ‖star w ⬝ᵥ u_unit‖ ^ 2 := by
        funext w
        have hdot : star w ⬝ᵥ u_unit = (a⁻¹ : ℂ) * star (star u ⬝ᵥ w) := by
          simp only [u_unit, dotProduct_smul, smul_eq_mul]
          rw [Matrix.star_dotProduct]
        have hnorm_dot : ‖star w ⬝ᵥ u_unit‖ ^ 2 = (channelNormSq u)⁻¹ * ‖star u ⬝ᵥ w‖ ^ 2 := by
          rw [hdot, norm_mul, norm_star, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            mul_pow, inv_pow, sq_abs, Real.sq_sqrt hu_pos.le]
        rw [hnorm_dot, ← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul]
      rw [hpt_u]
      exact ⟨hunit.1.const_mul _, by
        dsimp only [id] at hunit
        rw [integral_const_mul, hunit.2, mul_one]⟩
  have hae_gram : ∀ᵐ p ∂(μ_g.prod μI), IsUnit (p.2ᴴ * p.2).det := by
    have hset : MeasurableSet {p : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) ×
        Matrix (Fin L) (Fin K) ℂ | IsUnit (p.2ᴴ * p.2).det} :=
      measurableSet_isUnit_det_gram'.preimage measurable_snd
    rw [Measure.ae_prod_iff_ae_ae hset]
    exact Filter.Eventually.of_forall fun _ ↦
      ae_isUnit_det_conjTranspose_mul_iuEstMatrix hKL.le hγI
  let T1 : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) ×
      Matrix (Fin L) (Fin K) ℂ → ℝ := fun p ↦
    (c * s) ^ 2 * ‖star (gfn p.1) ⬝ᵥ (Matrix.orthProjCompl p.2 *ᵥ gfn p.1)‖ ^ 2
  let T2 : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) ×
      Matrix (Fin L) (Fin K) ℂ → ℝ := fun p ↦
    c ^ 2 * channelNormSq (Matrix.orthProjCompl p.2 *ᵥ gfn p.1)
  have hT1_int : Integrable T1 (μ_g.prod μI) := by
    have hm : Measurable T1 := by
      refine measurable_const.mul ((continuous_norm.measurable.comp ?_).pow_const 2)
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
      have hf1 : Measurable (fun p : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) ×
          Matrix (Fin L) (Fin K) ℂ ↦ star (gfn p.1 l)) :=
        continuous_star.measurable.comp ((measurable_pi_apply l).comp
          (hgfn_meas.comp measurable_fst))
      have hf2 : Measurable (fun p : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) ×
          Matrix (Fin L) (Fin K) ℂ ↦ ∑ l' : Fin L, Matrix.orthProjCompl p.2 l l' * gfn p.1 l') :=
        Finset.measurable_sum Finset.univ fun l' _ ↦
          ((Matrix.measurable_apply : Measurable fun M : Matrix (Fin L) (Fin L) ℂ ↦ M l l').comp
            (measurable_orthProjCompl.comp measurable_snd)).mul
            ((measurable_pi_apply l').comp (hgfn_meas.comp measurable_fst))
      exact hf1.mul hf2
    have hg4 := integrable_channelNormSq_sq_euAggregatedChannel L N hβ.le hΩ hΨ Θ
    refine (((hg4.comp_fst μI).const_mul ((L : ℝ) ^ 2)).const_mul ((c * s) ^ 2)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [hae_gram] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (normSq_quadForm_orthProjCompl_le hp (gfn p.1)) (sq_nonneg _)
  have hT2_int : Integrable T2 (μ_g.prod μI) := by
    have hm : Measurable T2 := by
      refine measurable_const.mul (measurable_channelNormSq'.comp (Measurable.of_eval fun l ↦ ?_))
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun l' _ ↦
        ((Matrix.measurable_apply : Measurable fun M : Matrix (Fin L) (Fin L) ℂ ↦ M l l').comp
          (measurable_orthProjCompl.comp measurable_snd)).mul
          ((measurable_pi_apply l').comp (hgfn_meas.comp measurable_fst))
    have hg2 := integrable_channelNormSq_euAggregatedChannel L N βmjE Θ Ωm Ψj
    refine (((hg2.comp_fst μI).const_mul ((L : ℝ) ^ 2)).const_mul (c ^ 2)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [hae_gram] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (channelNormSq_nonneg _))]
    have hle : channelNormSq (Matrix.orthProjCompl p.2 *ᵥ gfn p.1) ≤
        (L : ℝ) ^ 2 * channelNormSq (gfn p.1) := by
      simp only [channelNormSq_def, Matrix.mulVec, dotProduct]
      calc ∑ l : Fin L, ‖∑ l' : Fin L, Matrix.orthProjCompl p.2 l l' * gfn p.1 l'‖ ^ 2
          ≤ ∑ l : Fin L, (L : ℝ) * ∑ l' : Fin L, ‖gfn p.1 l'‖ ^ 2 := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            have h1 : ‖∑ l' : Fin L, Matrix.orthProjCompl p.2 l l' * gfn p.1 l'‖ ≤
                ∑ l' : Fin L, ‖gfn p.1 l'‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun l' _ ↦ by
                rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _)
                  (Matrix.norm_orthProjCompl_apply_le_one hp l l'))
            calc ‖∑ l' : Fin L, Matrix.orthProjCompl p.2 l l' * gfn p.1 l'‖ ^ 2
                ≤ (∑ l' : Fin L, ‖gfn p.1 l'‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
              _ ≤ (L : ℝ) * ∑ l' : Fin L, ‖gfn p.1 l'‖ ^ 2 := by
                  simpa [Finset.card_univ, Fintype.card_fin, mul_comm] using
                    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
                      (fun l' ↦ ‖gfn p.1 l'‖) (fun _ ↦ (1 : ℝ))
        _ = (L : ℝ) ^ 2 * ∑ l' : Fin L, ‖gfn p.1 l'‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  let e_rearr :
      ((((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ)) ×
        Matrix (Fin L) (Fin K) ℂ) ≃ᵐ
      ((((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × Matrix (Fin L) (Fin K) ℂ) ×
        (Fin L → ℂ)) :=
    MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm)
  have hmp_rearr : MeasurePreserving e_rearr ((μ_g.prod μ_w).prod μI) ((μ_g.prod μI).prod μ_w) :=
    (measurePreserving_prodAssoc μ_g μ_w μI).trans
      (((MeasurePreserving.id μ_g).prod Measure.measurePreserving_swap).trans
        (measurePreserving_prodAssoc μ_g μI μ_w).symm)
  let G_rearr : (((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) ×
      Matrix (Fin L) (Fin K) ℂ) × (Fin L → ℂ) → ℝ := fun q ↦
    ‖star (gfn q.1.1) ⬝ᵥ (Matrix.orthProjCompl q.1.2 *ᵥ
      channelEstimate τ ρu δmj (gfn q.1.1) q.2)‖ ^ 2
  have hG_w : ∀ p : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) ×
      Matrix (Fin L) (Fin K) ℂ,
      Integrable (fun w : Fin L → ℂ ↦ G_rearr (p, w)) μ_w ∧
        ∫ w : Fin L → ℂ, G_rearr (p, w) ∂μ_w = T1 p + T2 p := by
    intro p
    let z₁ : ℂ := ((c * s : ℝ) : ℂ) * (star (gfn p.1) ⬝ᵥ (Matrix.orthProjCompl p.2 *ᵥ gfn p.1))
    let u : Fin L → ℂ := (c : ℂ) • (Matrix.orthProjCompl p.2 *ᵥ gfn p.1)
    have hpt_w : (fun w : Fin L → ℂ ↦ G_rearr (p, w)) =
        fun w ↦ ‖z₁‖ ^ 2 + ‖star u ⬝ᵥ w‖ ^ 2 + 2 * (z₁ * star (star u ⬝ᵥ w)).re := by
      funext w; dsimp only [G_rearr]; rw [hsplit p.1 w p.2, hquad_exp z₁ u w]
    have hcross_int : Integrable (fun w : Fin L → ℂ ↦
        2 * (z₁ * star (star u ⬝ᵥ w)).re) μ_w :=
      (Complex.reCLM.integrable_comp
        ((Complex.conjCLE.toContinuousLinearMap.integrable_comp
          (hw_dot_int u)).const_mul z₁)).const_mul 2
    have hcross_zero : ∫ w : Fin L → ℂ, 2 * (z₁ * star (star u ⬝ᵥ w)).re ∂μ_w = 0 := by
      have hc1 : Integrable (fun w : Fin L → ℂ ↦ z₁ * star (star u ⬝ᵥ w)) μ_w :=
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hw_dot_int u)).const_mul z₁
      rw [integral_const_mul, ← RCLike.re_eq_complex_re, integral_re hc1, RCLike.re_eq_complex_re,
        integral_const_mul]
      have hconj_int : ∫ w : Fin L → ℂ, star (star u ⬝ᵥ w) ∂μ_w = 0 := by
        simpa [hw_dot_zero u] using
          Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hw_dot_int u)
      rw [hconj_int, mul_zero, Complex.zero_re, mul_zero]
    rw [hpt_w]
    refine ⟨((integrable_const _).add (hw_dot_normSq u).1).add hcross_int, ?_⟩
    rw [integral_add (f := fun w : Fin L → ℂ ↦ ‖z₁‖ ^ 2 + ‖star u ⬝ᵥ w‖ ^ 2)
        ((integrable_const _).add (hw_dot_normSq u).1) hcross_int,
      integral_add (f := fun _ : Fin L → ℂ ↦ ‖z₁‖ ^ 2) (integrable_const _) (hw_dot_normSq u).1,
      integral_const, probReal_univ, one_smul, (hw_dot_normSq u).2, hcross_zero, add_zero]
    have hz1_sq : ‖z₁‖ ^ 2 = T1 p := by
      simp only [z₁, T1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hu_sq : channelNormSq u = T2 p := by
      simp only [u, T2, channelNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
    rw [hz1_sq, hu_sq]
  have hG_int : Integrable G_rearr ((μ_g.prod μI).prod μ_w) := by
    rw [integrable_prod_iff (by
      have hG_meas : Measurable G_rearr := by
        refine (continuous_norm.measurable.comp ?_).pow_const 2
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        have hce : Measurable fun q :
            (((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) ×
            Matrix (Fin L) (Fin K) ℂ) × (Fin L → ℂ) ↦
            channelEstimate τ ρu δmj (gfn q.1.1) q.2 :=
          (measurable_channelEstimate τ ρu δmj).comp
            ((hgfn_meas.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
        refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
        have hf1 : Measurable fun q :
            (((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) ×
            Matrix (Fin L) (Fin K) ℂ) × (Fin L → ℂ) ↦ star (gfn q.1.1 l) :=
          continuous_star.measurable.comp ((measurable_pi_apply l).comp
            (hgfn_meas.comp (measurable_fst.comp measurable_fst)))
        have hf2 : Measurable fun q :
            (((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) ×
            Matrix (Fin L) (Fin K) ℂ) × (Fin L → ℂ) ↦
            ∑ l' : Fin L, Matrix.orthProjCompl q.1.2 l l' *
              channelEstimate τ ρu δmj (gfn q.1.1) q.2 l' :=
          Finset.measurable_sum Finset.univ fun l' _ ↦
            ((Matrix.measurable_apply : Measurable fun M : Matrix (Fin L) (Fin L) ℂ ↦ M l l').comp
              (measurable_orthProjCompl.comp (measurable_snd.comp measurable_fst))).mul
              ((measurable_pi_apply l').comp hce)
        exact hf1.mul hf2
      exact hG_meas.aestronglyMeasurable)]
    refine ⟨Filter.Eventually.of_forall fun p ↦ (hG_w p).1, ?_⟩
    have hnorm_eq : (fun p ↦ ∫ w : Fin L → ℂ, ‖G_rearr (p, w)‖ ∂μ_w) = fun p ↦ T1 p + T2 p := by
      funext p
      have hn : (fun w : Fin L → ℂ ↦ ‖G_rearr (p, w)‖) = fun w ↦ G_rearr (p, w) :=
        funext fun w ↦ Real.norm_of_nonneg (sq_nonneg _)
      rw [hn, (hG_w p).2]
    rw [hnorm_eq]; exact hT1_int.add hT2_int
  have hpt_all : (fun ω :
      (((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ)) ×
      Matrix (Fin L) (Fin K) ℂ ↦
      ‖star (gfn ω.1.1) ⬝ᵥ pmrtPrecoder L K γmjE ω.2
        (channelEstimate τ ρu δmj (gfn ω.1.1) ω.1.2)‖ ^ 2) =
      fun ω ↦ pmrtNormFactor L K γmjE ^ 2 * G_rearr (e_rearr ω) := by
    funext ω
    simp only [G_rearr, pmrtPrecoder_def', pmrtProjMatrix_def', dotProduct_smul, smul_eq_mul,
      norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rfl
  change ∫ ω, ‖star (gfn ω.1.1) ⬝ᵥ pmrtPrecoder L K γmjE ω.2
    (channelEstimate τ ρu δmj (gfn ω.1.1) ω.1.2)‖ ^ 2 ∂((μ_g.prod μ_w).prod μI) = _
  rw [hpt_all, integral_const_mul, hmp_rearr.integral_comp', integral_prod _ hG_int]
  simp_rw [fun p ↦ (hG_w p).2]
  rw [integral_add hT1_int hT2_int]
  have hT1_val : ∫ p, T1 p ∂(μ_g.prod μI) =
      (c * s) ^ 2 * ((L : ℝ) - (K : ℝ)) * ((L : ℝ) - (K : ℝ) + 1) *
        (δmj ^ 2 + (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.re) := by
    let T1₀ : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) ×
        Matrix (Fin L) (Fin K) ℂ → ℝ := fun p ↦
      ‖star (gfn p.1) ⬝ᵥ (Matrix.orthProjCompl p.2 *ᵥ gfn p.1)‖ ^ 2
    have hT1₀_int : Integrable T1₀ (μ_g.prod μI) := by
      have hm : Measurable T1₀ := by
        refine (continuous_norm.measurable.comp ?_).pow_const 2
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
        have hf1 : Measurable (fun p : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) ×
            Matrix (Fin L) (Fin K) ℂ ↦ star (gfn p.1 l)) :=
          continuous_star.measurable.comp ((measurable_pi_apply l).comp
            (hgfn_meas.comp measurable_fst))
        have hf2 : Measurable (fun p : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) ×
            Matrix (Fin L) (Fin K) ℂ ↦ ∑ l' : Fin L, Matrix.orthProjCompl p.2 l l' * gfn p.1 l') :=
          Finset.measurable_sum Finset.univ fun l' _ ↦
            ((Matrix.measurable_apply : Measurable fun M : Matrix (Fin L) (Fin L) ℂ ↦ M l l').comp
              (measurable_orthProjCompl.comp measurable_snd)).mul
              ((measurable_pi_apply l').comp (hgfn_meas.comp measurable_fst))
        exact hf1.mul hf2
      have hg4 := integrable_channelNormSq_sq_euAggregatedChannel L N hβ.le hΩ hΨ Θ
      refine ((hg4.comp_fst μI).const_mul ((L : ℝ) ^ 2)).mono' hm.aestronglyMeasurable ?_
      filter_upwards [hae_gram] with p hp
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact normSq_quadForm_orthProjCompl_le hp (gfn p.1)
    change ∫ p, (c * s) ^ 2 * T1₀ p ∂(μ_g.prod μI) = _
    rw [integral_const_mul, integral_prod _ hT1₀_int]
    dsimp only [T1₀]
    simp_rw [show μI = complexGaussianMatrix L K 0 (Matrix.diagonal fun k : Fin K ↦ (γI k : ℂ))
        from rfl, integral_normSq_quadForm_orthProjCompl_vec hL hKL.le hγI]
    rw [integral_const_mul, integral_channelNormSq_sq_euAggregatedChannel L N hβ.le hΩ hΨ Θ]
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hLp1 : (L : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hL0, hLp1]
    ring
  have hT2_val : ∫ p, T2 p ∂(μ_g.prod μI) = c ^ 2 * ((L : ℝ) - (K : ℝ)) * δmj := by
    let T2₀ : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) ×
        Matrix (Fin L) (Fin K) ℂ → ℝ := fun p ↦
      channelNormSq (Matrix.orthProjCompl p.2 *ᵥ gfn p.1)
    have hT2₀_int : Integrable T2₀ (μ_g.prod μI) := by
      have hm : Measurable T2₀ := by
        refine measurable_channelNormSq'.comp (Measurable.of_eval fun l ↦ ?_)
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum Finset.univ fun l' _ ↦
          ((Matrix.measurable_apply : Measurable fun M : Matrix (Fin L) (Fin L) ℂ ↦ M l l').comp
            (measurable_orthProjCompl.comp measurable_snd)).mul
            ((measurable_pi_apply l').comp (hgfn_meas.comp measurable_fst))
      have hg2 := integrable_channelNormSq_euAggregatedChannel L N βmjE Θ Ωm Ψj
      refine ((hg2.comp_fst μI).const_mul ((L : ℝ) ^ 2)).mono' hm.aestronglyMeasurable ?_
      filter_upwards [hae_gram] with p hp
      rw [Real.norm_of_nonneg (channelNormSq_nonneg _)]
      simp only [channelNormSq_def, Matrix.mulVec, dotProduct]
      calc ∑ l : Fin L, ‖∑ l' : Fin L, Matrix.orthProjCompl p.2 l l' * gfn p.1 l'‖ ^ 2
          ≤ ∑ l : Fin L, (L : ℝ) * ∑ l' : Fin L, ‖gfn p.1 l'‖ ^ 2 := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            have h1 : ‖∑ l' : Fin L, Matrix.orthProjCompl p.2 l l' * gfn p.1 l'‖ ≤
                ∑ l' : Fin L, ‖gfn p.1 l'‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun l' _ ↦ by
                rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _)
                  (Matrix.norm_orthProjCompl_apply_le_one hp l l'))
            calc ‖∑ l' : Fin L, Matrix.orthProjCompl p.2 l l' * gfn p.1 l'‖ ^ 2
                ≤ (∑ l' : Fin L, ‖gfn p.1 l'‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
              _ ≤ (L : ℝ) * ∑ l' : Fin L, ‖gfn p.1 l'‖ ^ 2 := by
                  simpa [Finset.card_univ, Fintype.card_fin, mul_comm] using
                    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
                      (fun l' ↦ ‖gfn p.1 l'‖) (fun _ ↦ (1 : ℝ))
        _ = (L : ℝ) ^ 2 * ∑ l' : Fin L, ‖gfn p.1 l'‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, sq]
    change ∫ p, c ^ 2 * T2₀ p ∂(μ_g.prod μI) = _
    rw [integral_const_mul, integral_prod _ hT2₀_int]
    have hinner : ∀ r, (∫ G : Matrix (Fin L) (Fin K) ℂ, T2₀ (r, G) ∂μI) =
        (((L : ℝ) - (K : ℝ)) / (L : ℝ)) * channelNormSq (gfn r) := by
      intro r
      have hae : (fun G : Matrix (Fin L) (Fin K) ℂ ↦ T2₀ (r, G)) =ᵐ[μI]
          fun G ↦ (star (gfn r) ⬝ᵥ (Matrix.orthProjCompl G *ᵥ gfn r)).re := by
        filter_upwards [ae_isUnit_det_conjTranspose_mul_iuEstMatrix hKL.le hγI] with G hG
        dsimp only [T2₀]
        rw [← Complex.ofReal_re (channelNormSq _), ofReal_channelNormSq_eq_dotProduct]
        have hdot : star (Matrix.orthProjCompl G *ᵥ gfn r) ⬝ᵥ (Matrix.orthProjCompl G *ᵥ gfn r) =
            star (gfn r) ⬝ᵥ (Matrix.orthProjCompl G *ᵥ gfn r) := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            Matrix.orthProjCompl_conjTranspose, Matrix.orthProjCompl_mul_orthProjCompl hG]
        rw [hdot]
      rw [integral_congr_ae hae]
      have hint_entry (l l' : Fin L) :
          Integrable (fun Z : Matrix (Fin L) (Fin K) ℂ ↦ Matrix.orthProjCompl Z l l') μI := by
        refine (integrable_const (1 : ℝ)).mono'
          ((Matrix.measurable_apply : Measurable fun M : Matrix (Fin L) (Fin L) ℂ ↦ M l l').comp
            measurable_orthProjCompl).aestronglyMeasurable ?_
        filter_upwards [ae_isUnit_det_conjTranspose_mul_iuEstMatrix hKL.le hγI] with Z hZ
        exact Matrix.norm_orthProjCompl_apply_le_one hZ l l'
      have hint_qf : Integrable (fun G : Matrix (Fin L) (Fin K) ℂ ↦
          star (gfn r) ⬝ᵥ (Matrix.orthProjCompl G *ᵥ gfn r)) μI := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        exact integrable_finsetSum Finset.univ fun l _ ↦
          (integrable_finsetSum Finset.univ fun l' _ ↦ (hint_entry l l').mul_const _).const_mul _
      have hre := RCLike.reCLM.integral_comp_comm hint_qf
      simp only [RCLike.reCLM_apply, RCLike.re_eq_complex_re] at hre
      rw [hre, integral_quadForm_orthProjCompl_complexGaussianMatrix hKL.le hSigmaI _ _,
        ← ofReal_channelNormSq_eq_dotProduct, Nat.cast_sub hKL.le, ← Complex.ofReal_natCast,
        ← Complex.ofReal_natCast, ← Complex.ofReal_sub, ← Complex.ofReal_div,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hinner]
    rw [integral_const_mul, integral_channelNormSq_euAggregatedChannel L N hβ.le hΩ hΨ Θ]
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hL0]
    rfl
  rw [hT1_val, hT2_val, pmrtNormFactor_sq hKL.le hγE_pos.le, mul_inv]
  have hLK : (L : ℝ) - (K : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (by omega : L ≠ K))
  have hγ0 : γmjE ≠ 0 := hγE_pos.ne'
  have hden : τ * ρu * δmj + 1 ≠ 0 := by positivity
  have hsq : s ^ 2 = τ * ρu := Real.sq_sqrt (mul_nonneg hτ.le hρ.le)
  have hrel : (c * s) ^ 2 * δmj ^ 2 + c ^ 2 * δmj = δmj * γmjE ∧
      (c * s) ^ 2 * δmj ^ 2 = γmjE ^ 2 := by
    have hc_def : c = s * δmj / (τ * ρu * δmj + 1) := rfl
    have hγ_def : γmjE = τ * ρu * δmj ^ 2 / (τ * ρu * δmj + 1) := rfl
    constructor
    · rw [hc_def, hγ_def]; field_simp [hden]; rw [hsq]; ring
    · rw [hc_def, hγ_def]; field_simp [hden]
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hsq]; ring
  have hnum :
      (c * s) ^ 2 * ((L : ℝ) - (K : ℝ)) * ((L : ℝ) - (K : ℝ) + 1) *
          (δmj ^ 2 + (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.re) +
        c ^ 2 * ((L : ℝ) - (K : ℝ)) * δmj =
      ((L : ℝ) - (K : ℝ)) *
        (((L : ℝ) - (K : ℝ)) * ((c * s) ^ 2 * δmj ^ 2) +
          ((c * s) ^ 2 * δmj ^ 2 + c ^ 2 * δmj) +
          ((L : ℝ) - (K : ℝ) + 1) * (c * s) ^ 2 *
            (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.re) := by
    ring
  rw [hnum, hrel.1, hrel.2]
  field_simp [hLK, hγ0]
  ring


end Papers.arxiv_2402_00646
