module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Ponce, Horst R. Thieme, "A
   Kermack--McKendrick type epidemic model with double threshold phenomenon (and a possible
   application to Covid-19)", arXiv:2409.17278 (v1), https://arxiv.org/abs/2409.17278v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17278.AbstractConvexJumps
public import Papers.arxiv_2409_17278.DistributedVolterra
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Gamma-Distributed Host Resistance: Threshold Calculus, Smoothness, and Jumps

Formalization of Section 7 of Joan Ponce and Horst R. Thieme, *"A Kermack--McKendrick type
epidemic model with double threshold phenomenon (and a possible application to Covid-19)"*
(`arXiv:2409.17278v1`), under standard Lean axioms.

## Main declarations
- `gammaScale_pos`, `gammaDensity_nonneg`, `integral_gammaDensity`, `integral_mul_gammaDensity`,
  `hasDerivAt_gammaDensity`, `gammaDensity_monotonicity`, `gammaKernel_eq_integral_sub`,
  `gammaKernel_zero`, `continuousOn_gammaKernel`, `monotoneOn_gammaKernel`,
  `bddAbove_image_gammaKernel`, `tendsto_gammaKernel_atTop`, `hasDerivWithinAt_gammaKernel`,
  `hasDerivAt_gammaKernel`, `hasDerivAt_deriv_gammaKernel`, `contDiffOn_gammaKernel`,
  `gammaKernel_convex_concave`, `jumpThreshold_gammaKernel`, `excessMap_gammaKernel_properties`
- `gamma_subthreshold`, `gamma_subthreshold_not_c2_at_zero`, `gamma_superthreshold`,
  `gammaKernel_two_eq`, `gammaThreshold_two_gt_one_iff`, `two_mul_exp_three_div_nine_mem_Ioo`,
  `finalSizeCurve_eq_log_div_finalSusceptibles`, `gamma_superthreshold_witness`

## Source correspondence
- `main.tex`, `sec:example-Gamma` (lines 2209--2471):
  `(eq:Gamma)`--`(eq:E-illus)`, `subsec:subth`, `subsec:dist-superth`, and `subsec:num-illus`.

## Formalization Notes
- **Boundary $C^2$ regularity at $0$ for $-1 < \alpha < 0$**: Line 2299 (cf. lines 2233, 2254,
  2285) writes $z \in C^2(\mathbb{R}_+)$ and $E \in C^\infty(\mathbb{R}_+)$ for $\alpha > -1$,
  $\mathcal{T} < 1$. On $(0, \infty)$, $F, E, z \in C^\infty$ for all $\alpha > -1$, and $z \in
  C^2([0, \infty))$ holds for $\alpha \ge 0$ ($F, E \in C^\infty([0, \infty))$ for $\alpha \in
  \mathbb{N}$), whereas for $-1 < \alpha < 0$ the right slope of $z'$ at $0$ diverges
  (`gamma_subthreshold_not_c2_at_zero`). Also $[0, \alpha]$ (lines 2233--2236) requires
  $\alpha > 0$, while $\sigma$ is strictly decreasing on $(0, \infty)$ for $-1 < \alpha \le 0$.
- **Minor slips**: Line 2241 repeats $\beta$; line 2378 writes "concave" for strict convexity of
  $E$ on $(z_3, \infty)$; line 2422 omits the minus sign in $z(x) = -\ln(S_\infty / S_0) =
  \ln(S_0 / S_\infty)$; and $4.46$ on line 2399 rounds $2 e^3 / 9 \in (4.46, 4.47)$.
-/

public section
namespace Papers.arxiv_2409_17278
open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### Gamma resistance density, normalization, mean, and monotonicity -/

/-- For $\alpha > -1$, the normalization factor $\beta = \Gamma(\alpha + 1)^{-1}$ is positive. -/
theorem gammaScale_pos {α : ℝ} (hα : -1 < α) : 0 < gammaScale α :=
  gammaScale_apply α ▸ inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
/-- For $\alpha > -1$ and $m \ge 0$, `gammaDensity α m` is nonnegative. -/
theorem gammaDensity_nonneg {α m : ℝ} (hα : -1 < α) (hm : 0 ≤ m) : 0 ≤ gammaDensity α m :=
  gammaDensity_apply α m ▸ mul_nonneg
    (mul_nonneg (gammaScale_pos hα).le (Real.rpow_nonneg hm α)) (Real.exp_pos _).le
private lemma integrableOn_rpow_mul_exp_Ici {q : ℝ} (hq : -1 < q) :
    IntegrableOn (fun m : ℝ ↦ m ^ q * Real.exp (-m)) (Ici 0) volume ∧
      (∫ m in Ici (0 : ℝ), m ^ q * Real.exp (-m)) = Real.Gamma (q + 1) := by
  have hc : EqOn (fun m : ℝ ↦ m ^ q * Real.exp (-m ^ (1 : ℝ)))
      (fun m : ℝ ↦ m ^ q * Real.exp (-m)) (Ioi 0) := fun m _ ↦ by dsimp only; rw [Real.rpow_one]
  refine ⟨((integrableOn_rpow_mul_exp_neg_rpow hq zero_lt_one).congr_fun hc
      measurableSet_Ioi).congr_set_ae Ioi_ae_eq_Ici.symm,
    (setIntegral_congr_set Ioi_ae_eq_Ici.symm).trans ?_⟩
  simpa [add_sub_cancel_right] using
    Real.integral_rpow_mul_exp_neg_mul_Ioi (a := q + 1) (r := 1) (by linarith) zero_lt_one
/-- For $\alpha > -1$, `gammaDensity α` is integrable on $[0, \infty)$ with integral $1$. -/
theorem integral_gammaDensity {α : ℝ} (hα : -1 < α) :
    IntegrableOn (gammaDensity α) (Ici 0) volume ∧ (∫ m in Ici (0 : ℝ), gammaDensity α m) = 1 := by
  obtain ⟨hint, hval⟩ := integrableOn_rpow_mul_exp_Ici hα
  have hfn : gammaDensity α = fun m ↦ gammaScale α * (m ^ α * Real.exp (-m)) :=
    funext fun m ↦ by rw [gammaDensity_apply, mul_assoc]
  rw [hfn]; exact ⟨hint.const_mul (gammaScale α), by
    rw [integral_const_mul, hval, gammaScale_apply]
    exact inv_mul_cancel₀ (Real.Gamma_pos_of_pos (by linarith)).ne'⟩
/-- For $\alpha > -1$, $m \mapsto m \sigma(m)$ has mean $\alpha + 1$ on $[0, \infty)$. -/
theorem integral_mul_gammaDensity {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun m ↦ m * gammaDensity α m) (Ici 0) volume ∧
      (∫ m in Ici (0 : ℝ), m * gammaDensity α m) = α + 1 := by
  obtain ⟨hint, hval⟩ := integrableOn_rpow_mul_exp_Ici (q := α + 1) (by linarith)
  have hc : EqOn (fun m ↦ gammaScale α * (m ^ (α + 1) * Real.exp (-m)))
      (fun m ↦ m * gammaDensity α m) (Ioi 0) := fun m (hm : 0 < m) ↦ by
    dsimp only; rw [gammaDensity_apply, Real.rpow_add_one hm.ne' α]; ring
  refine ⟨(IntegrableOn.congr_fun ((hint.mono_set Ioi_subset_Ici_self).const_mul (gammaScale α))
      hc measurableSet_Ioi).congr_set_ae Ioi_ae_eq_Ici.symm, ?_⟩
  rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm, ← setIntegral_congr_fun measurableSet_Ioi hc,
    setIntegral_congr_set Ioi_ae_eq_Ici, integral_const_mul, hval,
    Real.Gamma_add_one (by linarith : α + 1 ≠ 0), gammaScale_apply]
  have hG := (Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne'; field_simp
/-- Derivative of `gammaDensity α` at every $m > 0$. -/
theorem hasDerivAt_gammaDensity {α m : ℝ} (hm : 0 < m) :
    HasDerivAt (gammaDensity α) (gammaScale α * (α * m ^ (α - 1) - m ^ α) * Real.exp (-m)) m := by
  have hfn : gammaDensity α = fun u ↦ gammaScale α * (u ^ α * Real.exp (-u)) :=
    funext fun u ↦ by rw [gammaDensity_apply, mul_assoc]
  rw [hfn]; convert ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hm.ne')).mul
    (hasDerivAt_neg m).exp).const_mul (gammaScale α) using 1; ring
private lemma continuous_rpow_of_nonneg {q : ℝ} (hq : 0 ≤ q) : Continuous (fun x : ℝ ↦ x ^ q) :=
  continuous_iff_continuousAt.mpr fun x ↦ Real.continuousAt_rpow_const x q (Or.inr hq)
/-- Monotonicity of `gammaDensity α` across $\alpha > 0$, $\alpha = 0$, and $-1 < \alpha \le 0$. -/
theorem gammaDensity_monotonicity :
    (∀ {α : ℝ}, 0 < α →
      StrictMonoOn (gammaDensity α) (Icc 0 α) ∧ StrictAntiOn (gammaDensity α) (Ici α)) ∧
    StrictAntiOn (gammaDensity 0) (Ici 0) ∧
    ∀ {α : ℝ}, -1 < α → α ≤ 0 → StrictAntiOn (gammaDensity α) (Ioi 0) := by
  have hds : ∀ {α m : ℝ}, 0 < m →
      deriv (gammaDensity α) m = gammaScale α * m ^ (α - 1) * Real.exp (-m) * (α - m) :=
    fun {α m} hm ↦ by
      have hmα : m ^ α = m ^ (α - 1) * m := by
        simpa [sub_add_cancel] using Real.rpow_add_one hm.ne' (α - 1)
      rw [(hasDerivAt_gammaDensity (α := α) hm).deriv, hmα]; ring
  have hpos : ∀ {α m : ℝ}, -1 < α → 0 < m → 0 < gammaScale α * m ^ (α - 1) * Real.exp (-m) :=
    fun hα hm ↦ mul_pos (mul_pos (gammaScale_pos hα) (Real.rpow_pos_of_pos hm _)) (Real.exp_pos _)
  refine ⟨fun {α} hα ↦ ?_, fun _ _ _ _ h ↦ ?_, fun {α} hα hα0 ↦ ?_⟩
  · have hcont : Continuous (gammaDensity α) := gammaDensity_def α ▸
      (continuous_const.mul (continuous_rpow_of_nonneg hα.le)).mul
        (Real.continuous_exp.comp continuous_neg)
    refine ⟨strictMonoOn_of_deriv_pos (convex_Icc 0 α) hcont.continuousOn fun m hm ↦ ?_,
      strictAntiOn_of_deriv_neg (convex_Ici α) hcont.continuousOn fun m hm ↦ ?_⟩
    · rw [interior_Icc] at hm; rw [hds hm.1]
      exact mul_pos (hpos (by linarith) hm.1) (sub_pos.mpr hm.2)
    · rw [interior_Ici] at hm; rw [hds (hα.trans hm)]
      exact mul_neg_of_pos_of_neg (hpos (by linarith) (hα.trans hm)) (sub_neg.mpr hm)
  · simp only [gammaDensity_apply, gammaScale_apply, zero_add, Real.Gamma_one, inv_one,
      Real.rpow_zero, one_mul]; exact Real.exp_lt_exp.mpr (neg_lt_neg h)
  · refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun _ hm ↦ (hasDerivAt_gammaDensity hm).continuousAt.continuousWithinAt) fun m hm ↦ ?_
    rw [interior_Ioi] at hm; rw [hds hm]
    exact mul_neg_of_pos_of_neg (hpos hα hm) (sub_neg.mpr (hα0.trans_lt hm))

/-! ### Gamma final-size kernel, calculus, convexity/concavity, and jump threshold -/

/-- Integral decomposition of `gammaKernel R_d α y` for $\alpha > -1$. -/
theorem gammaKernel_eq_integral_sub (R_d : ℝ) {α : ℝ} (hα : -1 < α) (y : ℝ) :
    gammaKernel R_d α y = R_d * gammaScale α *
      ((∫ m in (0 : ℝ)..y, m ^ α * Real.exp (-m)) - y ^ (α + 1) / (α + 1) * Real.exp (-y)) := by
  have hfn : (fun m ↦ gammaDensity α m * skellam (y - m)) =
      fun m ↦ gammaScale α * (m ^ α * Real.exp (-m) - Real.exp (-y) * m ^ α) := funext fun m ↦ by
    rw [gammaDensity_apply, skellam_apply]
    linear_combination -gammaScale α * m ^ α *
      (by rw [← Real.exp_add]; congr 1; ring : Real.exp (-m) * Real.exp (-(y - m)) = Real.exp (-y))
  rw [gammaKernel_apply, distributedKernel_apply, hfn, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (TauCeti.intervalIntegrable_rpow_mul_exp_neg hα 0 y)
      ((intervalIntegral.intervalIntegrable_rpow' hα).const_mul (Real.exp (-y))),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl hα),
    Real.zero_rpow (by linarith : α + 1 ≠ 0), sub_zero]; ring
private lemma gammaKernel_eq_regularizedGamma (R_d : ℝ) {α y : ℝ} (hα : -1 < α) (hy : 0 ≤ y) :
    gammaKernel R_d α y = R_d * TauCeti.regularizedGamma (α + 2) y := by
  have hs : 0 < α + 1 := by linarith
  have hinc : (∫ m in (0 : ℝ)..y, m ^ α * Real.exp (-m)) =
      TauCeti.lowerIncompleteGamma (α + 1) y := by
    simpa [add_sub_cancel_right] using
      (TauCeti.lowerIncompleteGamma_eq_integral (s := α + 1) hy).symm
  rw [gammaKernel_eq_integral_sub R_d hα y, hinc, show α + 2 = (α + 1) + 1 by ring,
    TauCeti.regularizedGamma_add_one hs hy, TauCeti.regularizedGamma_eq_div,
    Real.Gamma_add_one hs.ne', gammaScale_apply]
  field_simp [hs.ne', (Real.Gamma_pos_of_pos hs).ne']
/-- The Gamma final-size kernel vanishes at $0$: $F(0) = 0$. -/
theorem gammaKernel_zero (R_d α : ℝ) : gammaKernel R_d α 0 = 0 := by
  simp [gammaKernel_apply, distributedKernel_apply]
/-- For $\alpha > -1$, `gammaKernel R_d α` is continuous on $[0, \infty)$. -/
theorem continuousOn_gammaKernel (R_d : ℝ) {α : ℝ} (hα : -1 < α) :
    ContinuousOn (gammaKernel R_d α) (Ici 0) :=
  (continuous_const.mul (TauCeti.continuous_regularizedGamma (α + 2))).continuousOn.congr
    fun _ hy ↦ gammaKernel_eq_regularizedGamma R_d hα hy
/-- For $\alpha > -1$ and $R_d \ge 0$, `gammaKernel R_d α` is monotone on $[0, \infty)$. -/
theorem monotoneOn_gammaKernel {R_d α : ℝ} (hR : 0 ≤ R_d) (hα : -1 < α) :
    MonotoneOn (gammaKernel R_d α) (Ici 0) := fun _ hy₁ _ hy₂ hle ↦ by
  rw [gammaKernel_eq_regularizedGamma R_d hα hy₁, gammaKernel_eq_regularizedGamma R_d hα hy₂]
  exact mul_le_mul_of_nonneg_left (TauCeti.regularizedGamma_monotone (α + 2) hle) hR
/-- For $\alpha > -1$ and $R_d \ge 0$, `gammaKernel R_d α` is bounded above on $[0, \infty)$. -/
theorem bddAbove_image_gammaKernel {R_d α : ℝ} (hR : 0 ≤ R_d) (hα : -1 < α) :
    BddAbove (gammaKernel R_d α '' Ici 0) := ⟨R_d, by
  rintro _ ⟨y, hy, rfl⟩; rw [gammaKernel_eq_regularizedGamma R_d hα hy]
  exact mul_le_of_le_one_right hR (TauCeti.regularizedGamma_le_one (α + 2) y)⟩
/-- Limit $R_d$ at $+\infty$ and `kernelLimit` of `gammaKernel R_d α` for $\alpha > -1$. -/
theorem tendsto_gammaKernel_atTop (R_d : ℝ) {α : ℝ} (hα : -1 < α) :
    Tendsto (gammaKernel R_d α) atTop (𝓝 R_d) ∧
      (0 ≤ R_d → kernelLimit (gammaKernel R_d α) = R_d) := by
  have ht : Tendsto (gammaKernel R_d α) atTop (𝓝 R_d) := by
    simpa using ((TauCeti.tendsto_regularizedGamma_atTop (by linarith : 0 < α + 2)).const_mul
      R_d).congr' (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with y hy using
        (gammaKernel_eq_regularizedGamma R_d hα hy).symm)
  exact ⟨ht, fun hR ↦ tendsto_nhds_unique
    (tendsto_kernelLimit (monotoneOn_gammaKernel hR hα) (bddAbove_image_gammaKernel hR hα)) ht⟩
private noncomputable def gammaKernelDeriv (R_d α y : ℝ) : ℝ :=
  gammaScale α * R_d * (α + 1)⁻¹ * y ^ (α + 1) * Real.exp (-y)
private lemma continuous_gammaKernelDeriv (R_d : ℝ) {α : ℝ} (hα : -1 < α) :
    Continuous (gammaKernelDeriv R_d α) :=
  (continuous_const.mul (continuous_rpow_of_nonneg (by linarith))).mul
    (Real.continuous_exp.comp continuous_neg)
private lemma gammaKernel_eq_integral_deriv (R_d : ℝ) {α y : ℝ} (hα : -1 < α) (hy : 0 ≤ y) :
    ∫ t in (0 : ℝ)..y, gammaKernelDeriv R_d α t = gammaKernel R_d α y := by
  have hs : 0 < α + 1 := by linarith
  have hinc : (∫ t in (0 : ℝ)..y, t ^ (α + 1) * Real.exp (-t)) =
      TauCeti.lowerIncompleteGamma (α + 2) y := by
    simpa [show α + 2 - 1 = α + 1 by ring] using
      (TauCeti.lowerIncompleteGamma_eq_integral (s := α + 2) hy).symm
  simp_rw [gammaKernelDeriv, mul_assoc (gammaScale α * R_d * (α + 1)⁻¹),
    intervalIntegral.integral_const_mul, hinc, gammaKernel_eq_regularizedGamma R_d hα hy,
    TauCeti.regularizedGamma_eq_div, show α + 2 = (α + 1) + 1 by ring, Real.Gamma_add_one hs.ne',
    gammaScale_apply]; field_simp [hs.ne', (Real.Gamma_pos_of_pos hs).ne']
/-- Right-hand derivative of `gammaKernel R_d α` on $[0, \infty)$ for $\alpha > -1$. -/
theorem hasDerivWithinAt_gammaKernel (R_d : ℝ) {α y : ℝ} (hα : -1 < α) (hy : 0 ≤ y) :
    HasDerivWithinAt (gammaKernel R_d α)
      (gammaScale α * R_d * (α + 1)⁻¹ * y ^ (α + 1) * Real.exp (-y)) (Ici 0) y := by
  have hc := continuous_gammaKernelDeriv R_d hα
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
    (hc.stronglyMeasurableAtFilter volume (𝓝 y)) hc.continuousAt).hasDerivWithinAt.congr
    (fun _ hu ↦ (gammaKernel_eq_integral_deriv R_d hα hu).symm)
    (gammaKernel_eq_integral_deriv R_d hα hy).symm
/-- Derivative of `gammaKernel R_d α` at $y > 0$ for $\alpha > -1$. -/
theorem hasDerivAt_gammaKernel (R_d : ℝ) {α y : ℝ} (hα : -1 < α) (hy : 0 < y) :
    HasDerivAt (gammaKernel R_d α)
      (gammaScale α * R_d * (α + 1)⁻¹ * y ^ (α + 1) * Real.exp (-y)) y :=
  (hasDerivWithinAt_gammaKernel R_d hα hy.le).hasDerivAt (Ici_mem_nhds hy)
private lemma derivWithin_gammaKernel_eq (R_d : ℝ) {α y : ℝ} (hα : -1 < α) (hy : 0 ≤ y) :
    derivWithin (gammaKernel R_d α) (Ici 0) y = gammaKernelDeriv R_d α y :=
  (hasDerivWithinAt_gammaKernel R_d hα hy).derivWithin (uniqueDiffOn_Ici 0 y hy)
private lemma hasDerivAt_gammaKernelDeriv (R_d : ℝ) {α y : ℝ} (hα : -1 < α) (hy : y ≠ 0 ∨ 0 ≤ α) :
    HasDerivAt (gammaKernelDeriv R_d α)
      (gammaScale α * R_d * (y ^ α - (α + 1)⁻¹ * y ^ (α + 1)) * Real.exp (-y)) y := by
  have hp : HasDerivAt (fun u : ℝ ↦ u ^ (α + 1)) ((α + 1) * y ^ α) y := by
    simpa [add_sub_cancel_right] using
      Real.hasDerivAt_rpow_const (p := α + 1) (hy.imp_right fun h ↦ by linarith)
  convert (hp.mul (hasDerivAt_neg y).exp).const_mul (gammaScale α * R_d * (α + 1)⁻¹) using 1
  · ext u; simp [gammaKernelDeriv, mul_assoc]
  · field_simp [(by linarith : α + 1 ≠ 0)]; ring
/-- Second derivative of `gammaKernel R_d α` at $y > 0$ for $\alpha > -1$. -/
theorem hasDerivAt_deriv_gammaKernel (R_d : ℝ) {α y : ℝ} (hα : -1 < α) (hy : 0 < y) :
    HasDerivAt (deriv (gammaKernel R_d α))
      (gammaScale α * R_d * (y ^ α - (α + 1)⁻¹ * y ^ (α + 1)) * Real.exp (-y)) y :=
  (hasDerivAt_gammaKernelDeriv R_d hα (Or.inl hy.ne')).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hy] with u hu using (hasDerivAt_gammaKernel R_d hα hu).deriv)
/-- Smoothness of `gammaKernel R_d α` ($\alpha > -1$): $C^1([0, \infty))$, $C^\infty((0, \infty))$,
analytic on $[0, \infty)$ for $\alpha \in \mathbb{N}$, and $C^2([0, \infty))$ for $\alpha \ge 0$. -/
theorem contDiffOn_gammaKernel (R_d : ℝ) {α : ℝ} (hα : -1 < α) :
    ContDiffOn ℝ 1 (gammaKernel R_d α) (Ici 0) ∧ ContDiffOn ℝ ∞ (gammaKernel R_d α) (Ioi 0) ∧
      (∀ n : ℕ, ContDiffOn ℝ ⊤ (gammaKernel R_d (n : ℝ)) (Ici 0)) ∧
      (0 ≤ α → (∀ y ≥ 0, HasDerivWithinAt (derivWithin (gammaKernel R_d α) (Ici 0))
          (gammaScale α * R_d * (y ^ α - (α + 1)⁻¹ * y ^ (α + 1)) * Real.exp (-y)) (Ici 0) y) ∧
        ContDiffOn ℝ 2 (gammaKernel R_d α) (Ici 0)) := by
  refine ⟨(contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mpr
      ⟨fun _ hy ↦ (hasDerivWithinAt_gammaKernel R_d hα hy).differentiableWithinAt,
        (continuous_gammaKernelDeriv R_d hα).continuousOn.congr
          fun _ hy ↦ derivWithin_gammaKernel_eq R_d hα hy⟩,
    (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mpr
      ⟨fun _ hy ↦ (hasDerivAt_gammaKernel R_d hα hy).differentiableAt.differentiableWithinAt,
        ((contDiffOn_const.mul fun _ hy ↦
          (Real.contDiffAt_rpow_const_of_ne (mem_Ioi.mp hy).ne').contDiffWithinAt).mul
          (Real.contDiff_exp.comp contDiff_neg).contDiffOn).congr
          fun _ hy ↦ (hasDerivAt_gammaKernel R_d hα hy).deriv⟩, fun n ↦ ?_, fun hα0 ↦ ?_⟩
  · refine (by fun_prop : ContDiff ℝ ⊤ fun y : ℝ ↦ R_d * (1 - Real.exp (-y) *
        ∑ j ∈ Finset.range (n + 2), y ^ j / (j.factorial : ℝ))).contDiffOn.congr fun y hy ↦ ?_
    rw [gammaKernel_eq_regularizedGamma R_d (by linarith [Nat.cast_nonneg (α := ℝ) n]) hy,
      show (n : ℝ) + 2 = ((n + 2 : ℕ) : ℝ) by push_cast; ring,
      TauCeti.regularizedGamma_natCast (Nat.succ_ne_zero (n + 1)) hy]
  · have hhdw : ∀ y ≥ 0, HasDerivWithinAt (derivWithin (gammaKernel R_d α) (Ici 0))
        (gammaScale α * R_d * (y ^ α - (α + 1)⁻¹ * y ^ (α + 1)) * Real.exp (-y)) (Ici 0) y :=
      fun y hy ↦ (hasDerivAt_gammaKernelDeriv R_d hα (Or.inr hα0)).hasDerivWithinAt.congr
        (fun _ hu ↦ derivWithin_gammaKernel_eq R_d hα hu) (derivWithin_gammaKernel_eq R_d hα hy)
    refine ⟨hhdw, ?_⟩; rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0),
      show ((1 : ℕ) : WithTop ℕ∞) = 1 by rfl, contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    exact ⟨fun _ hy ↦ (hasDerivWithinAt_gammaKernel R_d hα hy).differentiableWithinAt, by simp,
      fun _ hy ↦ (hhdw _ hy).differentiableWithinAt,
      (((continuous_const.mul ((continuous_rpow_of_nonneg hα0).sub
        (continuous_const.mul (continuous_rpow_of_nonneg (by linarith))))).mul
        (Real.continuous_exp.comp continuous_neg)).continuousOn).congr
        fun y hy ↦ (hhdw y hy).derivWithin (uniqueDiffOn_Ici 0 y hy)⟩
/-- Monotonicity of $F'$, strict convexity/concavity of `gammaKernel R_d α` split at $\alpha + 1$,
and unique maximum `gammaThreshold R_d α` of $F'$ at $\alpha + 1$. -/
theorem gammaKernel_convex_concave {R_d α : ℝ} (hR : 0 < R_d) (hα : -1 < α) :
    let F := gammaKernel R_d α
    StrictMonoOn (derivWithin F (Ici 0)) (Icc 0 (α + 1)) ∧
      StrictAntiOn (derivWithin F (Ici 0)) (Ici (α + 1)) ∧
      StrictConvexOn ℝ (Icc 0 (α + 1)) F ∧ StrictConcaveOn ℝ (Ici (α + 1)) F ∧
      IsGreatest (derivWithin F (Ici 0) '' Ici 0) (gammaThreshold R_d α) ∧
      derivWithin F (Ici 0) (α + 1) = gammaThreshold R_d α ∧
      ∀ y ∈ Ici 0, y ≠ α + 1 → derivWithin F (Ici 0) y < gammaThreshold R_d α := by
  intro F; have hs : 0 < α + 1 := by linarith
  have hds : ∀ y > 0, deriv (gammaKernelDeriv R_d α) y =
      gammaScale α * R_d * (α + 1)⁻¹ * y ^ α * Real.exp (-y) * (α + 1 - y) := fun y hy ↦ by
    rw [(hasDerivAt_gammaKernelDeriv R_d hα (Or.inl hy.ne')).deriv, Real.rpow_add_one hy.ne' α]
    field_simp [hs.ne']
  have hpos : ∀ y > 0, 0 < gammaScale α * R_d * (α + 1)⁻¹ * y ^ α * Real.exp (-y) := fun y hy ↦
    mul_pos (mul_pos (mul_pos (mul_pos (gammaScale_pos hα) hR) (inv_pos.mpr hs))
      (Real.rpow_pos_of_pos hy α)) (Real.exp_pos (-y))
  have hsm : StrictMonoOn (derivWithin F (Ici 0)) (Icc 0 (α + 1)) :=
    (strictMonoOn_of_deriv_pos (convex_Icc 0 (α + 1))
      (continuous_gammaKernelDeriv R_d hα).continuousOn fun y hy ↦ by
        rw [interior_Icc] at hy; rw [hds y hy.1]
        exact mul_pos (hpos y hy.1) (sub_pos.mpr hy.2)).congr
      fun _ hy ↦ (derivWithin_gammaKernel_eq R_d hα hy.1).symm
  have hsa : StrictAntiOn (derivWithin F (Ici 0)) (Ici (α + 1)) :=
    (strictAntiOn_of_deriv_neg (convex_Ici (α + 1))
      (continuous_gammaKernelDeriv R_d hα).continuousOn fun y hy ↦ by
        rw [interior_Ici, mem_Ioi] at hy; rw [hds y (hs.trans hy)]
        exact mul_neg_of_pos_of_neg (hpos y (hs.trans hy)) (sub_neg.mpr hy)).congr
      fun _ hy ↦ (derivWithin_gammaKernel_eq R_d hα (hs.le.trans hy)).symm
  have hsconv : StrictConvexOn ℝ (Icc 0 (α + 1)) F :=
    StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 (α + 1))
      ((continuousOn_gammaKernel R_d hα).mono Icc_subset_Ici_self)
      (interior_Icc (a := 0) (b := α + 1) ▸ (hsm.mono Ioo_subset_Icc_self).congr
        fun _ hy ↦ derivWithin_of_mem_nhds (Ici_mem_nhds hy.1))
  have hsconc : StrictConcaveOn ℝ (Ici (α + 1)) F :=
    StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici (α + 1))
      ((continuousOn_gammaKernel R_d hα).mono (Ici_subset_Ici.mpr hs.le))
      (interior_Ici (a := α + 1) ▸ (hsa.mono Ioi_subset_Ici_self).congr
        fun _ hy ↦ derivWithin_of_mem_nhds (Ici_mem_nhds (hs.trans (mem_Ioi.mp hy))))
  have hmean : derivWithin F (Ici 0) (α + 1) = gammaThreshold R_d α := by
    rw [derivWithin_gammaKernel_eq R_d hα hs.le, gammaKernelDeriv, gammaThreshold_def,
      Real.rpow_add_one hs.ne' α]; field_simp [hs.ne']
  have hstrict : ∀ y ∈ Ici 0, y ≠ α + 1 → derivWithin F (Ici 0) y < gammaThreshold R_d α :=
    fun y hy hne ↦ hmean ▸ (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ hsm ⟨hy, hlt.le⟩ ⟨hs.le, le_rfl⟩ hlt)
      fun hgt ↦ hsa (le_rfl : α + 1 ∈ Ici (α + 1)) hgt.le hgt
  refine ⟨hsm, hsa, hsconv, hsconc, ⟨⟨α + 1, hs.le, hmean⟩, ?_⟩, hmean, hstrict⟩
  rintro _ ⟨y, hy, rfl⟩; exact (eq_or_ne y (α + 1)).elim (fun h ↦ h ▸ hmean.le)
    fun hne ↦ (hstrict y hy hne).le
/-- Both `jumpThreshold (gammaKernel R_d α)` ($\mathcal{R}_\diamond > 0$) and
`distributedJumpThreshold R_d (gammaDensity α)` equal `gammaThreshold R_d α` ($\alpha > -1$). -/
theorem jumpThreshold_gammaKernel {R_d α : ℝ} (hR : 0 < R_d) (hα : -1 < α) :
    jumpThreshold (gammaKernel R_d α) = gammaThreshold R_d α ∧
      distributedJumpThreshold R_d (gammaDensity α) = gammaThreshold R_d α := by
  refine ⟨jumpThreshold_def _ ▸ (gammaKernel_convex_concave hR hα).2.2.2.2.1.csSup_eq, ?_⟩
  have hfn : ∀ y, (fun m ↦ gammaDensity α m * Real.exp (m - y)) =
      fun m ↦ gammaScale α * Real.exp (-y) * m ^ α := fun y ↦ funext fun m ↦ by
    rw [gammaDensity_apply, mul_assoc (gammaScale α * m ^ α), ← Real.exp_add,
      show -m + (m - y) = -y by ring]; ring
  have himg : distributedDerivIntegral (gammaDensity α) '' Ici 0 =
      derivWithin (gammaKernel 1 α) (Ici 0) '' Ici 0 := image_congr fun y hy ↦ by
    rw [distributedDerivIntegral_apply, hfn y, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl hα), Real.zero_rpow (by linarith : α + 1 ≠ 0),
      derivWithin_gammaKernel_eq 1 hα hy, gammaKernelDeriv]; ring
  have hgreat : IsGreatest (distributedDerivIntegral (gammaDensity α) '' Ici 0)
      (gammaScale α * (α + 1) ^ α * Real.exp (-(α + 1))) := by
    rw [himg]; convert (gammaKernel_convex_concave (R_d := 1) zero_lt_one hα).2.2.2.2.1 using 1
    rw [gammaThreshold_def]; ring
  rw [distributedJumpThreshold_def, hgreat.csSup_eq, gammaThreshold_def]; ring
/-- Excess-map properties of `gammaKernel R_d α` for $\alpha > -1$ and $R_d > 0$. -/
theorem excessMap_gammaKernel_properties {R_d α : ℝ} (hR : 0 < R_d) (hα : -1 < α) :
    let F := gammaKernel R_d α; let E := excessMap F
    (∀ y > 0, E y < y) ∧ Ici (0 : ℝ) ⊆ E '' Ici 0 ∧ ContDiffOn ℝ ∞ E (Ioi 0) ∧
      (∀ n : ℕ, ContDiffOn ℝ ⊤ (excessMap (gammaKernel R_d (n : ℝ))) (Ici 0)) ∧
      StrictConcaveOn ℝ (Icc 0 (α + 1)) E ∧ StrictConcaveOn ℝ (Ico 0 (α + 1)) E ∧
      StrictConvexOn ℝ (Ici (α + 1)) E ∧ StrictConvexOn ℝ (Ioi (α + 1)) E := by
  intro F E; have hcc := gammaKernel_convex_concave hR hα; have hcd := contDiffOn_gammaKernel R_d hα
  have hE_eq : E = id + -F := by ext y; simp [E, excessMap_apply, sub_eq_add_neg]
  have hconc := hE_eq ▸ (concaveOn_id (convex_Icc 0 (α + 1))).add_strictConcaveOn hcc.2.2.1.neg
  have hconv := hE_eq ▸ (convexOn_id (convex_Ici (α + 1))).add_strictConvexOn hcc.2.2.2.1.neg
  refine ⟨fun y hy ↦ ?_,
    Ici_subset_image_excessMap (continuousOn_gammaKernel R_d hα) (monotoneOn_gammaKernel hR.le hα)
      (bddAbove_image_gammaKernel hR.le hα) (gammaKernel_zero R_d α),
    by dsimp only [E]; rw [excessMap_def]; exact contDiffOn_id.sub hcd.2.1,
    fun n ↦ by rw [excessMap_def]; exact contDiffOn_id.sub (hcd.2.2.1 n),
    hconc, hconc.subset Ico_subset_Icc_self (convex_Ico 0 (α + 1)),
    hconv, hconv.subset Ioi_subset_Ici_self (convex_Ioi (α + 1))⟩
  have hpos : F 0 < F y := by
    dsimp only [F]; rw [gammaKernel_eq_regularizedGamma R_d hα le_rfl,
      gammaKernel_eq_regularizedGamma R_d hα hy.le]
    exact mul_lt_mul_of_pos_left
      (TauCeti.strictMonoOn_regularizedGamma (by linarith) (le_rfl : (0 : ℝ) ∈ Ici 0) hy.le hy) hR
  dsimp only [E]; rw [excessMap_apply]; linarith [gammaKernel_zero R_d α]

/-! ### Subsection 7.1: Subthreshold case and boundary counterexample -/

private lemma strictConvexOn_of_strictConcaveOn_rightInv {f g : ℝ → ℝ} {s t : Set ℝ}
    (hs : Convex ℝ s) (ht : Convex ℝ t) (hf_mono : MonotoneOn f t) (hf_conc : StrictConcaveOn ℝ t f)
    (hg : MapsTo g s t) (hfg : ∀ x ∈ s, f (g x) = x) : StrictConvexOn ℝ s g := by
  refine ⟨hs, fun u hu v hv huv a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hc := hf_conc.2 (hg hu) (hg hv) (fun h ↦ huv (by rw [← hfg u hu, ← hfg v hv, h])) ha hb hab
  simp only [smul_eq_mul, hfg u hu, hfg v hv] at hc
  rw [← hfg (a * u + b * v) (hs hu hv ha.le hb.le hab)] at hc; by_contra! hge
  exact hc.not_ge (hf_mono (ht (hg hu) (hg hv) ha.le hb.le hab)
    (hg (hs hu hv ha.le hb.le hab)) hge)
private lemma strictConcaveOn_of_strictConvexOn_rightInv {f g : ℝ → ℝ} {s t : Set ℝ}
    (hs : Convex ℝ s) (ht : Convex ℝ t) (hf_mono : MonotoneOn f t) (hf_conv : StrictConvexOn ℝ t f)
    (hg : MapsTo g s t) (hfg : ∀ x ∈ s, f (g x) = x) : StrictConcaveOn ℝ s g := by
  refine ⟨hs, fun u hu v hv huv a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hc := hf_conv.2 (hg hu) (hg hv) (fun h ↦ huv (by rw [← hfg u hu, ← hfg v hv, h])) ha hb hab
  simp only [smul_eq_mul, hfg u hu, hfg v hv] at hc
  rw [← hfg (a * u + b * v) (hs hu hv ha.le hb.le hab)] at hc; by_contra! hle
  exact hc.not_ge (hf_mono (hg (hs hu hv ha.le hb.le hab))
    (ht (hg hu) (hg hv) ha.le hb.le hab) hle)
/-- Subthreshold theorem for Gamma-distributed resistance ($\alpha > -1$, $\mathcal{R}_\diamond >
0$, $\mathcal{T} < 1$): invertibility, $C^1([0, \infty))$, $C^\infty((0, \infty))$, and (when
$\alpha \ge 0$) $C^2([0, \infty))$ regularity, linear bound, convexity/concavity, and IVP. -/
theorem gamma_subthreshold {R_d α : ℝ} (hα : -1 < α) (hR : 0 < R_d)
    (hT : gammaThreshold R_d α < 1) :
    let F := gammaKernel R_d α; let E := excessMap F; let z := finalSizeCurve F
    StrictMonoOn E (Ici 0) ∧ InvOn z E (Ici 0) (Ici 0) ∧
      ContDiffOn ℝ 1 z (Ici 0) ∧ ContDiffOn ℝ 2 z (Ioi 0) ∧ ContDiffOn ℝ ∞ z (Ioi 0) ∧
      (0 ≤ α → ContDiffOn ℝ 2 z (Ici 0)) ∧ (∀ x ≥ 0, z x ≤ x + R_d) ∧
      StrictConvexOn ℝ (Icc 0 (E (α + 1))) z ∧ StrictConvexOn ℝ (Ico 0 (E (α + 1))) z ∧
      StrictConcaveOn ℝ (Ici (E (α + 1))) z ∧ StrictConcaveOn ℝ (Ioi (E (α + 1))) z ∧
      z 0 = 0 ∧ ∀ x ≥ 0, HasDerivWithinAt z ((1 - derivWithin F (Ici 0) (z x))⁻¹) (Ici 0) x := by
  intro F E z; have hα_pos : 0 < α + 1 := by linarith
  have hF_cont := continuousOn_gammaKernel R_d hα; have hF_mono := monotoneOn_gammaKernel hR.le hα
  have hF_bdd := bddAbove_image_gammaKernel hR.le hα; have hF0 := gammaKernel_zero R_d α
  have hF_diff : DifferentiableOn ℝ F (Ici 0) :=
    fun _ hy ↦ (hasDerivWithinAt_gammaKernel R_d hα hy).differentiableWithinAt
  have hcc := gammaKernel_convex_concave hR hα; have hcd := contDiffOn_gammaKernel R_d hα
  have hF_lt1 : ∀ y ∈ Ici 0, derivWithin F (Ici 0) y < 1 := fun y hy ↦
    (hcc.2.2.2.2.1.2 ⟨y, hy, rfl⟩).trans_lt hT
  obtain ⟨hE_sm, hinv, hz0, hz_diff, hz_dw_all, hz_da⟩ :=
    sol_nojumps_app hF_cont hF_mono hF_bdd hF0 hF_diff hF_lt1
  have hz_cont := (strictMonoOn_excessMap_iff_continuousOn_finalSizeCurve
    hF_cont hF_mono hF_bdd hF0).mp hE_sm
  have hz_nn : MapsTo z (Ici 0) (Ici 0) := fun _ hx ↦ finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx
  have h1g_ne : ∀ x ∈ Ici 0, 1 - derivWithin F (Ici 0) (z x) ≠ 0 :=
    fun x hx ↦ sub_ne_zero.mpr (hF_lt1 (z x) (hz_nn hx)).ne'
  have hz_c1 : ContDiffOn ℝ 1 z (Ici 0) := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mpr
    ⟨hz_diff, ((continuousOn_const.sub (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp
      hcd.1).2.comp hz_cont hz_nn)).inv₀ h1g_ne).congr fun x hx ↦ (hz_dw_all x hx).2⟩
  have hz_cn_Ioi : ∀ n : ℕ, ContDiffOn ℝ n z (Ioi 0) := fun n ↦ by
    induction n with
    | zero => exact contDiffOn_zero.mpr (hz_cont.mono Ioi_subset_Ici_self)
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioi 0)]
      refine ⟨fun x hx ↦ (hz_da x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      have hg_ck := contDiffOn_infty.mp (((contDiffOn_infty_iff_deriv_of_isOpen
        isOpen_Ioi).mp hcd.2.1).2) k
      have hz_maps_Ioi : MapsTo z (Ioi 0) (Ioi 0) :=
        fun x (hx : 0 < x) ↦ hx.trans_le (le_finalSizeCurve hF_mono hF_bdd hF0 hx.le)
      refine ((contDiffOn_const.sub (hg_ck.comp ih hz_maps_Ioi)).inv fun x hx ↦ ?_).congr
        fun x hx ↦ (derivWithin_of_isOpen isOpen_Ioi hx).trans (hz_da x hx).deriv
      dsimp only [Function.comp_apply]
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (hz_maps_Ioi hx))]; exact h1g_ne x hx.le
  have hz_c2_Ici : 0 ≤ α → ContDiffOn ℝ 2 z (Ici 0) := fun hα0 ↦ by
    have hc2 := (hcd.2.2.2 hα0).2; rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)] at hc2 ⊢
    exact ⟨hz_diff, by simp, ((contDiffOn_const.sub (hc2.2.2.comp hz_c1 hz_nn)).inv
      h1g_ne).congr fun x hx ↦ (hz_dw_all x hx).2⟩
  have hE_props := excessMap_gammaKernel_properties hR hα
  have hEα_nn : 0 ≤ E (α + 1) := by
    simpa [E, F, gammaKernel_zero] using (hE_sm (le_rfl : (0 : ℝ) ∈ Ici 0) hα_pos.le hα_pos).le
  have hz_Eα : z (E (α + 1)) = α + 1 := hinv.1 hα_pos.le
  have hz_mono := monotoneOn_finalSizeCurve hF_mono hF_bdd hF0
  have hz_sconv : StrictConvexOn ℝ (Icc 0 (E (α + 1))) z :=
    strictConvexOn_of_strictConcaveOn_rightInv (convex_Icc 0 (E (α + 1))) (convex_Icc 0 (α + 1))
      (hE_sm.monotoneOn.mono Icc_subset_Ici_self) hE_props.2.2.2.2.1
      (fun _ hx ↦ ⟨hz_nn hx.1, hz_Eα ▸ hz_mono hx.1 hEα_nn hx.2⟩) fun _ hx ↦ hinv.2 hx.1
  have hz_sconc : StrictConcaveOn ℝ (Ici (E (α + 1))) z :=
    strictConcaveOn_of_strictConvexOn_rightInv (convex_Ici (E (α + 1))) (convex_Ici (α + 1))
      (hE_sm.monotoneOn.mono (Ici_subset_Ici.mpr hα_pos.le)) hE_props.2.2.2.2.2.2.1
      (fun _ (hx : E (α + 1) ≤ _) ↦ hz_Eα ▸ hz_mono hEα_nn (hEα_nn.trans hx) hx)
      fun _ (hx : E (α + 1) ≤ _) ↦ hinv.2 (hEα_nn.trans hx)
  refine ⟨hE_sm, hinv, hz_c1, hz_cn_Ioi 2, contDiffOn_infty.mpr hz_cn_Ioi, hz_c2_Ici, fun x hx ↦ ?_,
    hz_sconv, hz_sconv.subset Ico_subset_Icc_self (convex_Ico 0 (E (α + 1))), hz_sconc,
    hz_sconc.subset Ioi_subset_Ici_self (convex_Ioi (E (α + 1))), hz0,
    fun x hx ↦ (hz_dw_all x hx).2 ▸ (hz_diff x hx).hasDerivWithinAt⟩
  have hsub := (finalSizeCurve_sub_le_kernelLimit hF_mono hF_bdd hF0 hx).2
  rw [(tendsto_gammaKernel_atTop R_d hα).2 hR.le] at hsub; linarith
/-- Boundary counterexample at $x = 0$ for $-1 < \alpha < 0$ ($\alpha = -1/2$, $\mathcal{R}_\diamond
= 1/2$): $\mathcal{T} < 1$, yet `derivWithin z (Ici 0)` is not right-differentiable at $0$. -/
theorem gamma_subthreshold_not_c2_at_zero :
    let F := gammaKernel (1 / 2) (-1 / 2); let z := finalSizeCurve F
    gammaThreshold (1 / 2) (-1 / 2) < 1 ∧ Tendsto (slope (derivWithin z (Ici 0)) 0) (𝓝[>] 0) atTop ∧
      ¬ DifferentiableWithinAt ℝ (derivWithin z (Ici 0)) (Ici 0) 0 ∧
      ¬ ContDiffOn ℝ 2 z (Ici 0) := by
  intro F z; have ⟨hα, hR⟩ : (-1 : ℝ) < -1 / 2 ∧ (0 : ℝ) < 1 / 2 := by norm_num
  have hT : gammaThreshold (1 / 2) (-1 / 2) < 1 := by
    rw [gammaThreshold_def, gammaScale_apply, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      Real.Gamma_one_half_eq]
    have h1 : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) < 1 := by
      rw [← Real.rpow_one_add' (by norm_num) (by norm_num)]
      exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    have h2 : (√Real.pi)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
    have h3 : Real.exp (-(1 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    calc (1 / 2 : ℝ) * (√Real.pi)⁻¹ * (1 / 2) ^ (-1 / 2 : ℝ) * Real.exp (-(1 / 2))
        = (1 / 2 * (1 / 2 : ℝ) ^ (-1 / 2 : ℝ)) * (√Real.pi)⁻¹ * Real.exp (-(1 / 2)) := by ring
      _ ≤ (1 / 2 * (1 / 2 : ℝ) ^ (-1 / 2 : ℝ)) * 1 * 1 := by gcongr
      _ < 1 := by linarith
  have hsub := gamma_subthreshold hα hR hT; set z' := derivWithin z (Ici 0)
  have hz'_eq : ∀ x ≥ 0, z' x = (1 - derivWithin F (Ici 0) (z x))⁻¹ := fun x hx ↦
    (hsub.2.2.2.2.2.2.2.2.2.2.2.2 x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)
  have hz0 : z 0 = 0 := hsub.2.2.2.2.2.2.2.2.2.2.2.1
  have hz'0 : z' 0 = 1 := by
    rw [hz'_eq 0 le_rfl, hz0, derivWithin_gammaKernel_eq _ hα le_rfl, gammaKernelDeriv]; norm_num
  have hlim : Tendsto z (𝓝[>] 0) (𝓝 (z 0)) :=
    (hsub.2.2.1.continuousOn 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  rw [hz0] at hlim; set c := gammaScale (-1 / 2) * Real.exp (-1)
  have hc_pos : 0 < c := mul_pos (gammaScale_pos hα) (Real.exp_pos (-1))
  have hsl_atTop : Tendsto (slope z' 0) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ (Filter.Tendsto.const_mul_atTop hc_pos
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-1 / 2 : ℝ) < 0)))
    filter_upwards [self_mem_nhdsWithin, hlim.eventually (Iic_mem_nhds zero_lt_one)] with x hx hzx1
    have hxz := le_finalSizeCurve (monotoneOn_gammaKernel hR.le hα)
      (bddAbove_image_gammaKernel hR.le hα) (gammaKernel_zero (1 / 2) (-1 / 2)) hx.le
    have hzx_pos : 0 < z x := hx.trans_le hxz
    set u := derivWithin F (Ici 0) (z x)
    have hg_ge : c * x ^ (1 / 2 : ℝ) ≤ u := by
      rw [show u = _ from derivWithin_gammaKernel_eq _ hα hzx_pos.le, gammaKernelDeriv,
        show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        show gammaScale (-1 / 2) * (1 / 2) * (1 / 2)⁻¹ = gammaScale (-1 / 2) by ring,
        show c * x ^ (1 / 2 : ℝ) = gammaScale (-1 / 2) * x ^ (1 / 2 : ℝ) * Real.exp (-1) by
          dsimp only [c]; ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxz (by norm_num))
        (gammaScale_pos hα).le) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
        (mul_nonneg (gammaScale_pos hα).le (Real.rpow_nonneg hzx_pos.le _))
    have h1g_pos : 0 < 1 - u := sub_pos.mpr
      (((gammaKernel_convex_concave hR hα).2.2.2.2.1.2 ⟨z x, hzx_pos.le, rfl⟩).trans_lt hT)
    have hdiv : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1g_pos.ne']; ring
    have hnum : u ≤ (1 - u)⁻¹ - 1 := by
      rw [hdiv, le_div_iff₀ h1g_pos]
      nlinarith [(mul_nonneg hc_pos.le (Real.rpow_nonneg hx.le _)).trans hg_ge]
    rw [slope_def_field, hz'0, sub_zero, hz'_eq x hx.le,
      show (-1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub_one hx.ne', mul_div_assoc']
    exact div_le_div_of_nonneg_right (hg_ge.trans hnum) hx.le
  have hnot_diff : ¬ DifferentiableWithinAt ℝ z' (Ici 0) 0 := fun hd ↦
    not_tendsto_nhds_of_tendsto_atTop hsl_atTop _
      (Ici_sdiff_left (a := (0 : ℝ)) ▸ hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt)
  refine ⟨hT, hsl_atTop, hnot_diff, fun hc2 ↦ ?_⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0),
    show ((1 : ℕ) : WithTop ℕ∞) = 1 by rfl] at hc2
  exact hnot_diff ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hc2.2.2 |>.1 0 le_rfl)

/-! ### Subsection 7.2: Superthreshold case -/

/-- Superthreshold theorem for Gamma-distributed resistance ($\alpha > -1$, $\mathcal{R}_\diamond >
0$, $\mathcal{T} > 1$): unique critical points $z_1 < \alpha + 1 < z_2$, three-branch monotonicity
and domain bijection of $E$, jump of $z$ at $x_1 = E(z_1) < \alpha + 1$ from $z_1$ to $z_3 > z_2$,
pre-jump ODE, blow-up of $z'$, and strict convexity/concavity on $[0, x_1]$ and $[x_1, \infty)$. -/
theorem gamma_superthreshold {R_d α : ℝ} (hα : -1 < α) (hR : 0 < R_d)
    (hT : 1 < gammaThreshold R_d α) :
    let F := gammaKernel R_d α; let E := excessMap F; let z := finalSizeCurve F
    let g := fun y ↦ gammaScale α * R_d * (α + 1)⁻¹ * y ^ (α + 1) * Real.exp (-y)
    (∃! z₁ : ℝ, z₁ ∈ Ioo 0 (α + 1) ∧ g z₁ = 1) ∧ (∃! z₂ : ℝ, α + 1 < z₂ ∧ g z₂ = 1) ∧
      ∃ z₁ z₂ z₃ : ℝ, let x₁ := E z₁
        z₁ ∈ Ioo 0 (α + 1) ∧ g z₁ = 1 ∧ α + 1 < z₂ ∧ g z₂ = 1 ∧ 0 < x₁ ∧ x₁ < z₁ ∧ z₁ < α + 1 ∧
        x₁ < α + 1 ∧ StrictMonoOn E (Icc 0 z₁) ∧ StrictMonoOn E (Ioo 0 z₁) ∧
        StrictAntiOn E (Icc z₁ z₂) ∧ StrictAntiOn E (Ioo z₁ z₂) ∧ StrictMonoOn E (Ici z₂) ∧
        StrictMonoOn E (Ioi z₂) ∧ z₂ < z₃ ∧ E z₃ = x₁ ∧ (∀ w, z₂ < w ∧ E w = x₁ → w = z₃) ∧
        InjOn E (Icc 0 z₁ ∪ Ioi z₃) ∧ E '' (Icc 0 z₁ ∪ Ioi z₃) = Ici 0 ∧
        (∀ x ∈ Icc 0 x₁, z x ∈ Icc 0 z₁ ∧ E (z x) = x) ∧ (∀ x > x₁, z₃ < z x ∧ E (z x) = x) ∧
        z 0 = 0 ∧ z x₁ = z₁ ∧ Tendsto z (𝓝[>] x₁) (𝓝 z₃) ∧ DifferentiableOn ℝ z (Ico 0 x₁) ∧
        (∀ x ∈ Ico 0 x₁, HasDerivWithinAt z ((1 - derivWithin F (Ici 0) (z x))⁻¹) (Ici 0) x) ∧
        Tendsto (deriv z) (𝓝[<] x₁) atTop ∧
        StrictConvexOn ℝ (Icc 0 x₁) z ∧ StrictConcaveOn ℝ (Ici x₁) z := by
  intro F E z g; have hα_pos : 0 < α + 1 := by linarith
  have hF_cont := continuousOn_gammaKernel R_d hα; have hF_mono := monotoneOn_gammaKernel hR.le hα
  have hF_bdd := bddAbove_image_gammaKernel hR.le hα; have hF0 := gammaKernel_zero R_d α
  have hF_diff : DifferentiableOn ℝ F (Ici 0) :=
    fun _ hy ↦ (hasDerivWithinAt_gammaKernel R_d hα hy).differentiableWithinAt
  have hcc := gammaKernel_convex_concave hR hα; have hg_cont : Continuous g :=
    continuous_gammaKernelDeriv R_d hα
  have hg_eq : EqOn (derivWithin F (Ici 0)) g (Ici 0) := fun _ ↦ derivWithin_gammaKernel_eq R_d hα
  have hg0 : g 0 = 0 := by dsimp only [g]; rw [Real.zero_rpow hα_pos.ne']; ring
  have hg_mean : g (α + 1) = gammaThreshold R_d α := (hg_eq hα_pos.le).symm.trans hcc.2.2.2.2.2.1
  have hg_sm : StrictMonoOn g (Icc 0 (α + 1)) := hcc.1.congr fun _ hy ↦ hg_eq hy.1
  have hg_sa : StrictAntiOn g (Ici (α + 1)) := hcc.2.1.congr fun _ hy ↦ hg_eq (hα_pos.le.trans hy)
  obtain ⟨z₁, hz₁_Icc, hz₁_eq⟩ := intermediate_value_Icc hα_pos.le hg_cont.continuousOn
    (⟨by rw [hg0]; norm_num, by rw [hg_mean]; exact hT.le⟩ : (1 : ℝ) ∈ Icc _ _)
  have hz₁_Ioo : z₁ ∈ Ioo 0 (α + 1) :=
    ⟨lt_of_le_of_ne hz₁_Icc.1 fun h ↦ by rw [← h, hg0] at hz₁_eq; norm_num at hz₁_eq,
     lt_of_le_of_ne hz₁_Icc.2 fun h ↦ hT.ne (by rw [← hg_mean, ← h, hz₁_eq])⟩
  have hz₁_uniq : ∀ y, y ∈ Ioo 0 (α + 1) ∧ g y = 1 → y = z₁ := fun y ⟨hy, hgy⟩ ↦
    hg_sm.injOn ⟨hy.1.le, hy.2.le⟩ hz₁_Icc (hgy.trans hz₁_eq.symm)
  have hg_atTop : Tendsto g atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α + 1) 1 zero_lt_one).const_mul
      (gammaScale α * R_d * (α + 1)⁻¹)).congr fun y ↦ by dsimp only [g]; rw [neg_one_mul]; ring
  obtain ⟨M, hgM_lt, hM_gt⟩ := ((hg_atTop.eventually (Iio_mem_nhds zero_lt_one)).and
    (Ioi_mem_atTop (α + 1))).exists
  obtain ⟨z₂, hz₂_Icc, hz₂_eq⟩ := intermediate_value_Icc' hM_gt.le hg_cont.continuousOn
    (⟨hgM_lt.le, by rw [hg_mean]; exact hT.le⟩ : (1 : ℝ) ∈ Icc _ _)
  have hz₂_gt : α + 1 < z₂ := lt_of_le_of_ne hz₂_Icc.1 fun h ↦ hT.ne (by rw [← hg_mean, h, hz₂_eq])
  have hz₂_uniq : ∀ y, α + 1 < y ∧ g y = 1 → y = z₂ := fun y ⟨hy, hgy⟩ ↦
    hg_sa.injOn hy.le hz₂_gt.le (hgy.trans hz₂_eq.symm)
  set x₁ := E z₁; have hE_props := excessMap_gammaKernel_properties hR hα
  have hE_cont : ContinuousOn E (Ici 0) := by
    dsimp only [E]; rw [excessMap_def]; exact continuousOn_id.sub hF_cont
  have hE_deriv : ∀ y > 0, HasDerivAt E (1 - g y) y := fun y hy ↦ by
    dsimp only [E]; rw [excessMap_def]
    exact (hasDerivAt_id y).sub (hasDerivAt_gammaKernel R_d hα hy)
  have hE_sm1 : StrictMonoOn E (Icc 0 z₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 z₁) (hE_cont.mono Icc_subset_Ici_self) fun y hy ↦ by
      rw [interior_Icc] at hy; rw [(hE_deriv y hy.1).deriv, sub_pos]
      exact hz₁_eq ▸ hg_sm ⟨hy.1.le, (hy.2.trans hz₁_Ioo.2).le⟩ hz₁_Icc hy.2
  have hE_sa : StrictAntiOn E (Icc z₁ z₂) :=
    strictAntiOn_of_deriv_neg (convex_Icc z₁ z₂)
      (hE_cont.mono fun _ hy ↦ hz₁_Icc.1.trans hy.1) fun y hy ↦ by
        rw [interior_Icc] at hy; have hy0 := hz₁_Ioo.1.trans hy.1
        rw [(hE_deriv y hy0).deriv, sub_neg]
        exact (le_or_gt y (α + 1)).elim (fun hle ↦ hz₁_eq ▸ hg_sm hz₁_Icc ⟨hy0.le, hle⟩ hy.1)
          fun hgt ↦ hz₂_eq ▸ hg_sa hgt.le hz₂_gt.le hy.2
  have hE_sm2 : StrictMonoOn E (Ici z₂) :=
    strictMonoOn_of_deriv_pos (convex_Ici z₂)
      (hE_cont.mono (Ici_subset_Ici.mpr (hα_pos.trans hz₂_gt).le)) fun y hy ↦ by
        rw [interior_Ici, mem_Ioi] at hy; rw [(hE_deriv y (by linarith)).deriv, sub_pos]
        exact hz₂_eq ▸ hg_sa hz₂_gt.le (hz₂_gt.trans hy).le hy
  have hE0 : E 0 = 0 := by dsimp only [E, F]; rw [excessMap_apply, gammaKernel_zero, sub_zero]
  have hx₁_pos : 0 < x₁ := hE0 ▸ hE_sm1 ⟨le_rfl, hz₁_Icc.1⟩ ⟨hz₁_Icc.1, le_rfl⟩ hz₁_Ioo.1
  have hx₁_lt_z₁ : x₁ < z₁ := hE_props.1 z₁ hz₁_Ioo.1; have hz₁_lt_z₂ := hz₁_Ioo.2.trans hz₂_gt
  have hEz₂_lt : E z₂ < x₁ := hE_sa ⟨le_rfl, hz₁_lt_z₂.le⟩ ⟨hz₁_lt_z₂.le, le_rfl⟩ hz₁_lt_z₂
  obtain ⟨z₃, hz₃_ge, hz₃_eq⟩ := intermediate_value_Ici
    (hE_cont.mono (Ici_subset_Ici.mpr (hα_pos.trans hz₂_gt).le))
    (tendsto_excessMap_atTop hF_bdd) hEz₂_lt.le
  have hz₂_lt_z₃ : z₂ < z₃ := lt_of_le_of_ne hz₃_ge fun h ↦ hEz₂_lt.ne (h ▸ hz₃_eq)
  have himg1 : E '' Icc 0 z₁ = Icc 0 x₁ := by
    simpa [hE0] using
      (hE_cont.mono Icc_subset_Ici_self).image_Icc_of_monotoneOn hz₁_Icc.1 hE_sm1.monotoneOn
  have hE_le_x₁ : ∀ y ∈ Icc 0 z₃, E y ≤ x₁ := fun y hy ↦
    (le_or_gt y z₁).elim (fun hy1 ↦ hE_sm1.monotoneOn ⟨hy.1, hy1⟩ ⟨hz₁_Icc.1, le_rfl⟩ hy1) fun hy1 ↦
      (le_or_gt y z₂).elim (fun hy2 ↦ hE_sa.antitoneOn ⟨le_rfl, hz₁_lt_z₂.le⟩ ⟨hy1.le, hy2⟩ hy1.le)
        fun hy2 ↦ by rw [← hz₃_eq]; exact hE_sm2.monotoneOn hy2.le hz₂_lt_z₃.le hy.2
  have hE_gt_x₁ : ∀ y > z₃, x₁ < E y := fun y hy ↦ by
    rw [← hz₃_eq]; exact hE_sm2 hz₂_lt_z₃.le (hz₂_lt_z₃.trans hy).le hy
  have hinj_union : InjOn E (Icc 0 z₁ ∪ Ioi z₃) := fun u hu v hv huv ↦ by
    rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
    · exact hE_sm1.injOn hu1 hv1 huv
    · linarith [hE_le_x₁ u ⟨hu1.1, hu1.2.trans (hz₁_lt_z₂.trans hz₂_lt_z₃).le⟩, hE_gt_x₁ v hv2]
    · linarith [hE_gt_x₁ u hu2, hE_le_x₁ v ⟨hv1.1, hv1.2.trans (hz₁_lt_z₂.trans hz₂_lt_z₃).le⟩]
    · exact hE_sm2.injOn (hz₂_lt_z₃.trans hu2).le (hz₂_lt_z₃.trans hv2).le huv
  have himg_union : E '' (Icc 0 z₁ ∪ Ioi z₃) = Ici 0 := Subset.antisymm
    (by rintro _ ⟨y, hy1 | hy2, rfl⟩
        · exact (mem_Icc.mp (himg1 ▸ mem_image_of_mem E hy1)).1
        · exact (hx₁_pos.trans (hE_gt_x₁ y hy2)).le)
    fun x hx ↦ (le_or_gt x x₁).elim
      (fun hle ↦ image_mono subset_union_left (himg1 ▸ ⟨hx, hle⟩)) fun hgt ↦ by
        obtain ⟨y, hy0, rfl⟩ := hE_props.2.1 hx
        exact ⟨y, Or.inr (lt_of_not_ge fun hle ↦ hgt.not_ge (hE_le_x₁ y ⟨hy0, hle⟩)), rfl⟩
  have hz_branch1 : ∀ x ∈ Icc 0 x₁, z x ∈ Icc 0 z₁ ∧ E (z x) = x := fun x hx ↦ by
    obtain ⟨y, hy_mem, rfl⟩ := himg1 ▸ hx
    have hleast := isLeast_preimage_excessMap hF_cont hF_mono hF_bdd hF0 hx.1
    exact ⟨⟨hleast.1.1, (hleast.2 ⟨hy_mem.1, rfl⟩).trans hy_mem.2⟩, hleast.1.2⟩
  have hz_branch2 : ∀ x > x₁, z₃ < z x ∧ E (z x) = x := fun x hx ↦ by
    have hx0 := (hx₁_pos.trans hx).le
    have hEz := excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx0
    exact ⟨lt_of_not_ge fun hle ↦ hx.not_ge
      (hEz ▸ hE_le_x₁ (z x) ⟨finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx0, hle⟩), hEz⟩
  have hzx₁ : z x₁ = z₁ := hE_sm1.injOn (hz_branch1 x₁ ⟨hx₁_pos.le, le_rfl⟩).1 ⟨hz₁_Icc.1, le_rfl⟩
    ((hz_branch1 x₁ ⟨hx₁_pos.le, le_rfl⟩).2)
  have hz_lim_right : Tendsto z (𝓝[>] x₁) (𝓝 z₃) := by
    rw [Metric.tendsto_nhds]; intro ε hε; have hz₃ε : z₂ ≤ z₃ + ε := by linarith
    filter_upwards [Ioo_mem_nhdsGT (hE_gt_x₁ (z₃ + ε) (by linarith))] with x hx
    obtain ⟨hz₃_lt, hEzx⟩ := hz_branch2 x hx.1
    have hzx_lt : z x < z₃ + ε := lt_of_not_ge fun hge ↦
      hx.2.not_ge (hEzx ▸ hE_sm2.monotoneOn hz₃ε (hz₃ε.trans hge) hge)
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz₃_lt)]; linarith
  obtain ⟨z₁', hz₁'_mem, hg_z₁', _, _, hz_diff, _, _, _, hz_blowup, _, _, _, hz0, hz_hdw⟩ :=
    sol_jumps_convex_app1 hF_cont hF_mono hF_bdd hF0 hF_diff hα_pos hcc.2.2.1.convexOn
      (by rw [hg_eq le_rfl, hg0]; exact zero_lt_one) (by rw [hcc.2.2.2.2.2.1]; exact hT)
  cases hz₁_uniq z₁' ⟨hz₁'_mem, (hg_eq hz₁'_mem.1.le).symm.trans hg_z₁'⟩
  have hz_sconv : StrictConvexOn ℝ (Icc 0 x₁) z :=
    strictConvexOn_of_strictConcaveOn_rightInv (convex_Icc 0 x₁) (convex_Icc 0 z₁)
      hE_sm1.monotoneOn (hE_props.2.2.2.2.1.subset (Icc_subset_Icc_right hz₁_Icc.2)
        (convex_Icc 0 z₁)) (fun x hx ↦ (hz_branch1 x hx).1) fun x hx ↦ (hz_branch1 x hx).2
  set z_inv : ℝ → ℝ := fun x ↦ if x = x₁ then z₃ else z x
  have hinv3 : ∀ w ≥ x₁, z₃ ≤ z_inv w ∧ E (z_inv w) = w ∧ z w ≤ z_inv w := fun w hw ↦
    hw.eq_or_lt.elim
      (fun h ↦ by simp only [z_inv, ← h, ↓reduceIte, hzx₁]; exact ⟨le_rfl, hz₃_eq, by linarith⟩)
      fun h ↦ by
        simp only [z_inv, h.ne', ↓reduceIte]
        exact ⟨(hz_branch2 w h).1.le, (hz_branch2 w h).2, le_rfl⟩
  have hz_inv_sconc : StrictConcaveOn ℝ (Ici x₁) z_inv :=
    strictConcaveOn_of_strictConvexOn_rightInv (convex_Ici x₁) (convex_Ici z₃)
      (hE_sm2.monotoneOn.mono (Ici_subset_Ici.mpr hz₂_lt_z₃.le))
      (hE_props.2.2.2.2.2.2.1.subset (Ici_subset_Ici.mpr (hz₂_gt.trans hz₂_lt_z₃).le)
        (convex_Ici z₃)) (fun w hw ↦ (hinv3 w hw).1) fun w hw ↦ (hinv3 w hw).2.1
  have hz_sconc : StrictConcaveOn ℝ (Ici x₁) z :=
    ⟨convex_Ici x₁, fun u hu v hv huv a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have hgt : x₁ < a * u + b * v := (lt_or_gt_of_ne huv).elim
        (fun h ↦ by nlinarith [mem_Ici.mp hu]) fun h ↦ by nlinarith [mem_Ici.mp hv]
      have hst := hz_inv_sconc.2 hu hv huv ha hb hab
      simp only [smul_eq_mul, z_inv, hgt.ne', ↓reduceIte] at hst
      exact (add_le_add (mul_le_mul_of_nonneg_left (hinv3 u hu).2.2 ha.le)
        (mul_le_mul_of_nonneg_left (hinv3 v hv).2.2 hb.le)).trans_lt hst⟩
  exact ⟨⟨z₁, ⟨hz₁_Ioo, hz₁_eq⟩, hz₁_uniq⟩, ⟨z₂, ⟨hz₂_gt, hz₂_eq⟩, hz₂_uniq⟩,
    z₁, z₂, z₃, hz₁_Ioo, hz₁_eq, hz₂_gt, hz₂_eq, hx₁_pos, hx₁_lt_z₁, hz₁_Ioo.2,
    hx₁_lt_z₁.trans hz₁_Ioo.2, hE_sm1, hE_sm1.mono Ioo_subset_Icc_self, hE_sa,
    hE_sa.mono Ioo_subset_Icc_self, hE_sm2, hE_sm2.mono Ioi_subset_Ici_self, hz₂_lt_z₃, hz₃_eq,
    fun w ⟨hw, hEw⟩ ↦ hE_sm2.injOn hw.le hz₂_lt_z₃.le (hEw.trans hz₃_eq.symm), hinj_union,
    himg_union, hz_branch1, hz_branch2, hz0, hzx₁, hz_lim_right, hz_diff, hz_hdw, hz_blowup,
    hz_sconv, hz_sconc⟩

/-! ### Subsection 7.3: Explicit $\alpha = 2$ kernel, numerical threshold, and concrete witness -/

/-- Closed-form polynomial-exponential formula for `gammaScale 2` and `gammaKernel R_d 2 y`. -/
theorem gammaKernel_two_eq (R_d : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    gammaScale 2 = 1 / 2 ∧ gammaKernel R_d 2 y =
      gammaScale 2 * R_d * (2 - Real.exp (-y) * ((1 / 3 : ℝ) * y ^ 3 + y ^ 2 + 2 * y + 2)) := by
  have hs2 : gammaScale 2 = 1 / 2 := by
    rw [gammaScale_apply, show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]; norm_num
  refine ⟨hs2, ?_⟩; rw [gammaKernel_eq_regularizedGamma R_d (by norm_num : (-1 : ℝ) < 2) hy,
    show (2 : ℝ) + 2 = ((4 : ℕ) : ℝ) by norm_num,
    TauCeti.regularizedGamma_natCast (by decide : (4 : ℕ) ≠ 0) hy, hs2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  norm_num; ring
/-- For $\alpha = 2$, `1 < gammaThreshold R_d 2` holds iff $2 e^3 / 9 < \mathcal{R}_\diamond$. -/
theorem gammaThreshold_two_gt_one_iff (R_d : ℝ) :
    1 < gammaThreshold R_d 2 ↔ 2 * Real.exp 3 / 9 < R_d := by
  have hval : gammaThreshold R_d 2 = R_d * 9 / (2 * Real.exp 3) := by
    rw [gammaThreshold_def, (gammaKernel_two_eq 0 le_rfl).1, show (2 : ℝ) + 1 = 3 by norm_num,
      show -(3 : ℝ) = -3 by rfl, Real.exp_neg]; norm_num; ring
  rw [hval, lt_div_iff₀ (mul_pos (by norm_num) (Real.exp_pos 3)),
    div_lt_iff₀ (by norm_num : (0 : ℝ) < 9)]
  constructor <;> intro h <;> linarith
/-- Numerical enclosure of the $\alpha = 2$ threshold boundary: $2 e^3 / 9 \in (4.46, 4.47)$. -/
theorem two_mul_exp_three_div_nine_mem_Ioo : 2 * Real.exp 3 / 9 ∈ Ioo (4.46 : ℝ) 4.47 := by
  have hexp3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  rw [hexp3, mem_Ioo]
  have hlo := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide : 3 ≠ 0)
  have hhi := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by decide : 3 ≠ 0)
  constructor <;> linarith
/-- Logarithmic relation between $z(x)$ and $S_\infty = S_0 e^{-z(x)}$ for $S_0 > 0$. -/
theorem finalSizeCurve_eq_log_div_finalSusceptibles {S₀ : ℝ} (hS₀ : 0 < S₀) (F : ℝ → ℝ) (x : ℝ) :
    let S_inf := finalSusceptibles S₀ (finalSizeCurve F x)
    finalSizeCurve F x = Real.log (S₀ / S_inf) ∧ Real.log (S_inf / S₀) = -finalSizeCurve F x := by
  intro S_inf; dsimp only [S_inf]; rw [finalSusceptibles_apply]
  exact ⟨by rw [div_mul_eq_div_div, div_self hS₀.ne', one_div, Real.exp_neg, inv_inv, Real.log_exp],
    by rw [mul_div_cancel_left₀ _ hS₀.ne', Real.log_exp]⟩
/-- Concrete non-vacuity witness for the superthreshold Gamma-distributed epidemic system
($\alpha = 2$, $S_0 = 5$, $P(a) = e^{-a}$, $\kappa(a) = 1$, $u_0(s) = c_0 e^{-s}$): Volterra
convergence to the final-size limit and jump of `finalSizeCurve (gammaKernel 5 2)` below $3$. -/
theorem gamma_superthreshold_witness :
    let P : ℝ → ℝ := fun a ↦ Real.exp (-a); let κ : ℝ → ℝ := fun _ ↦ 1
    let ξ := infectivityKernel 5 P κ; let σ := gammaDensity 2
    basicReproductionNumber 5 P κ = 5 ∧ 1 < gammaThreshold 5 2 ∧
      (∀ c₀ ≥ 0, let u₀ := fun s ↦ c₀ * Real.exp (-s); let J₀ := initialCumForce u₀ P κ
        let J_inf := finalSizeCurve (gammaKernel 5 2) c₀
        initialCumForceFinal u₀ P κ = c₀ ∧ Tendsto (distributedCumForce ξ σ J₀) atTop (𝓝 J_inf) ∧
          Tendsto (fun t ↦ ∫ m in Ici (0 : ℝ), (5 * σ m) * Real.exp (-distributedCumForce ξ σ J₀ t))
            atTop (𝓝 (finalSusceptibles 5 J_inf))) ∧
      ∃ x₁ z₁ z₃ : ℝ, 0 < x₁ ∧ x₁ < z₁ ∧ z₁ < 3 ∧ 3 < z₃ ∧
        finalSizeCurve (gammaKernel 5 2) x₁ = z₁ ∧
        Tendsto (finalSizeCurve (gammaKernel 5 2)) (𝓝[>] x₁) (𝓝 z₃) ∧
        StrictConvexOn ℝ (Icc 0 x₁) (finalSizeCurve (gammaKernel 5 2)) ∧
        StrictConcaveOn ℝ (Ici x₁) (finalSizeCurve (gammaKernel 5 2)) := by
  intro P κ ξ σ; have h_exp : IntegrableOn P (Ici 0) volume ∧ (∫ a in Ici (0 : ℝ), P a) = 1 :=
    (show gammaDensity 0 = P by ext a; simp [P, gammaDensity_apply, gammaScale_apply,
      Real.Gamma_one]) ▸ integral_gammaDensity (α := 0) (by norm_num)
  have hR5 : basicReproductionNumber 5 P κ = 5 := by simp [basicReproductionNumber_def, κ, h_exp.2]
  have hT_gt : 1 < gammaThreshold 5 2 :=
    (gammaThreshold_two_gt_one_iff 5).mpr (by linarith [two_mul_exp_three_div_nine_mem_Ioo.2])
  have hσ := integral_gammaDensity (α := 2) (by norm_num)
  have hξ_eq : ξ = fun a ↦ 5 * P a := by ext a; simp [ξ, κ, infectivityKernel_apply]
  refine ⟨hR5, hT_gt, fun c₀ hc₀ ↦ ?_, ?_⟩
  · intro u₀ J₀ J_inf
    have hrate : initialForceRate u₀ P κ = fun r ↦ c₀ * Real.exp (-r) := funext fun r ↦ by
      have hfn : (fun s ↦ u₀ s * (P (s + r) / P s) * κ (s + r)) =
          fun s ↦ c₀ * Real.exp (-r) * P s := funext fun s ↦ by
        dsimp only [u₀, P, κ]
        rw [neg_add, Real.exp_add, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']; ring
      rw [initialForceRate_apply, hfn, integral_const_mul, h_exp.2, mul_one]
    have hJ₀_eq : J₀ = fun t ↦ c₀ * skellam t := funext fun t ↦ by
      dsimp only [J₀]; rw [initialCumForce_apply, hrate,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ ↦ (hasDerivAt_skellam r).const_mul c₀)
          ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 t),
        skellam_zero, mul_zero, sub_zero]
    have hconv := tendsto_distributedCumForce_atTop (ξ := ξ) (σ := σ) (J₀ := J₀) (J₀_inf := c₀)
      (fun _ hm ↦ gammaDensity_nonneg (by norm_num) hm) hσ.1 hσ.2
      (fun a _ ↦ hξ_eq ▸ mul_nonneg (by norm_num) (Real.exp_pos (-a)).le)
      (hξ_eq ▸ h_exp.1.const_mul 5)
      (hJ₀_eq ▸ (continuous_const.mul continuous_skellam).continuousOn)
      (hJ₀_eq ▸ fun _ _ _ _ hle ↦ mul_le_mul_of_nonneg_left (skellam_mono hle) hc₀)
      (hJ₀_eq ▸ fun _ ht ↦ mul_nonneg hc₀ (skellam_nonneg ht))
      (hJ₀_eq ▸ by simpa using tendsto_skellam_atTop.const_mul c₀)
    have hJ_lim : Tendsto (distributedCumForce ξ σ J₀) atTop (𝓝 J_inf) := by
      have h1 := hconv.1; rwa [integral_infectivityKernel, hR5, ← gammaKernel_def] at h1
    have hS_lim := tendsto_distributedSusceptibles_atTop (S₀_dens := fun m ↦ 5 * σ m) hJ_lim
    rw [integral_const_mul, hσ.2, mul_one] at hS_lim
    exact ⟨by rw [initialCumForceFinal_def, hrate]; change (∫ r in Ici (0 : ℝ), c₀ * P r) = c₀
              rw [integral_const_mul, h_exp.2, mul_one], hJ_lim, hS_lim⟩
  · obtain ⟨_, _, z₁, z₂, z₃, hz₁_Ioo, _, hz₂_gt, _, hx₁_pos, hx₁_lt_z₁, _, _, _, _, _, _, _, _,
        hz₂_lt_z₃, _, _, _, _, _, _, _, hzx₁, hz_lim, _, _, _, hz_sconv, hz_sconc⟩ :=
      gamma_superthreshold (α := 2) (R_d := 5) (by norm_num) (by norm_num) hT_gt
    exact ⟨excessMap (gammaKernel 5 2) z₁, z₁, z₃, hx₁_pos, hx₁_lt_z₁,
      by linarith [hz₁_Ioo.2], by linarith, hzx₁, hz_lim, hz_sconv, hz_sconc⟩

end Papers.arxiv_2409_17278
