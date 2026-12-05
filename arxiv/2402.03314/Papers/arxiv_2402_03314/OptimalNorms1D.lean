module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Results on a Mixed Finite Element Approach for a Model Convection-Diffusion
   Problem", arXiv:2402.03314 (v1), https://arxiv.org/abs/2402.03314. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03314.InterpWirtinger1D

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Optimal Continuous and Discrete Trial Norms

Formalization of Section 5.1 of Constantin Bacuta, Daniel Hayes, and Tyler O'Grady,
*Results on a Mixed Finite Element Approach for a Model Convection-Diffusion Problem*
(`arXiv:2402.03314v1`): the antisymmetric convection operator `T`, continuous optimal norm `‖·‖_*`,
elliptic projection `P_h`, discrete optimal norm `‖·‖_{*,h}`, and `H¹₀(0, 1)`-Dirichlet-norm error
wrappers for Section 3 abstract estimates.

## Main declarations

* `Papers.«arxiv-2402.03314».meanVal`, `Papers.«arxiv-2402.03314».convectionOpT`,
  `Papers.«arxiv-2402.03314».optBilin`, `Papers.«arxiv-2402.03314».optNorm`,
  `Papers.«arxiv-2402.03314».iSup_cdBilin_div_eq_optNorm`: mean `ū`, operator `T`, and continuous
  optimal trial norm `‖u‖_*² = ε² |u|² + |T u|²` with `M = m = 1`.
* `Papers.«arxiv-2402.03314».ellipticProj`, `Papers.«arxiv-2402.03314».discOptBilin`,
  `Papers.«arxiv-2402.03314».discOptSeminorm`, `Papers.«arxiv-2402.03314».discOptNorm`,
  `Papers.«arxiv-2402.03314».discOptSupNorm`: elliptic projection `P_h` and discrete optimal norm.
* `Papers.«arxiv-2402.03314».cdBilin_spls_error_estimate`,
  `Papers.«arxiv-2402.03314».cdBilin_petrovGalerkin_error_estimate`, and
  `Papers.«arxiv-2402.03314».existsUnique_cdBilin_spls_of_finiteDim`: `|·|`-normed SPLS /
  Petrov–Galerkin quasi-optimality theorems and finite-dimensional SPLS solvability for `cdBilin ε`.

## Source correspondence (`arXiv:2402.03314v1`, `AA-ResultsOnFE4CR.tex`)

* Section 5.1 (`\label{ssec:ON}`, `\label{eq:T-Action}`, `\label{eq:T-NormSq}`,
  `\label{eq:COptNorm}`, `\label{eq:dotn}`, `\label{eq:COptNorm-h}`, `L1044–1092`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2402_03314

/-! ### Section 5.1: Mean Value, Antisymmetric Operator `T`, and Continuous Optimal Norm -/

/-- Mean value `ū = ∫₀¹ u(x) dx` of `u ∈ H¹₀(0, 1)` (`L1057`). -/
def meanVal (u : H10Unit) : ℝ := ∫ x in (0 : ℝ)..1, TauCeti.W1p.value (u : H1Unit) x

theorem meanVal_def (u : H10Unit) :
    meanVal u = ∫ x in (0 : ℝ)..1, TauCeti.W1p.value (u : H1Unit) x := by rfl

private lemma intervalIntegrable_value (u : H10Unit) :
    IntervalIntegrable (fun x ↦ TauCeti.W1p.value (u : H1Unit) x) volume 0 1 := by
  have : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) := ⟨by simp⟩
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact (Lp.memLp (TauCeti.W1p.value (u : H1Unit))).integrable (by norm_num : (1 : ENNReal) ≤ 2)

private lemma intervalIntegrable_value_sq (u : H10Unit) :
    IntervalIntegrable (fun x ↦ (TauCeti.W1p.value (u : H1Unit) x) ^ 2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have h1 := (Lp.memLp (TauCeti.W1p.value (u : H1Unit))).integrable_norm_rpow
    two_ne_zero ENNReal.ofNat_ne_top
  have h2 : Integrable (fun x ↦ (TauCeti.W1p.value (u : H1Unit) x) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by simpa [Real.norm_eq_abs, sq_abs] using h1
  exact h2

private lemma intervalIntegrable_gradient (u : H10Unit) :
    IntervalIntegrable (fun x ↦ TauCeti.W1p.gradient (u : H1Unit) x) volume 0 1 := by
  have : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) := ⟨by simp⟩
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact (Lp.memLp (TauCeti.W1p.gradient (u : H1Unit))).integrable (by norm_num : (1 : ENNReal) ≤ 2)

private lemma intervalIntegrable_gradient_sq (u : H10Unit) :
    IntervalIntegrable (fun x ↦ (TauCeti.W1p.gradient (u : H1Unit) x) ^ 2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have h2 : Integrable (fun x ↦ (TauCeti.W1p.gradient (u : H1Unit) x) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (TauCeti.W1p.gradient (u : H1Unit))).integrable_norm_rpow
        two_ne_zero ENNReal.ofNat_ne_top
  exact h2

/-- Integral of `contRep u` over `[0, 1]` agrees with `meanVal u`. -/
theorem meanVal_eq_integral_contRep (u : H10Unit) :
    meanVal u = ∫ x in (0 : ℝ)..1, contRep u (projIcc 0 1 zero_le_one x) := by
  rw [meanVal_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (value_ae_eq_contRep u)

@[simp] theorem meanVal_zero : meanVal 0 = 0 := by simp [meanVal_eq_integral_contRep]

theorem meanVal_add (u v : H10Unit) : meanVal (u + v) = meanVal u + meanVal v := by
  have hu : Continuous fun x : ℝ ↦ contRep u (projIcc 0 1 zero_le_one x) :=
    (contRep u).continuous.comp continuous_projIcc
  have hv : Continuous fun x : ℝ ↦ contRep v (projIcc 0 1 zero_le_one x) :=
    (contRep v).continuous.comp continuous_projIcc
  simp_rw [meanVal_eq_integral_contRep, contRep_add_apply]
  exact intervalIntegral.integral_add (hu.intervalIntegrable 0 1) (hv.intervalIntegrable 0 1)

@[simp] theorem meanVal_neg (u : H10Unit) : meanVal (-u) = -meanVal u := by
  have h := meanVal_add u (-u); rw [add_neg_cancel, meanVal_zero] at h; linarith

theorem meanVal_sub (u v : H10Unit) : meanVal (u - v) = meanVal u - meanVal v := by
  rw [sub_eq_add_neg, meanVal_add, meanVal_neg, sub_eq_add_neg]

theorem meanVal_smul (c : ℝ) (u : H10Unit) : meanVal (c • u) = c * meanVal u := by
  simp_rw [meanVal_eq_integral_contRep, contRep_smul_apply]
  exact intervalIntegral.integral_const_mul c _

/-- Variance identity `∫₀¹ (u(x) - ū)² dx = ‖u‖_{L²(0, 1)}² - ū²` (`L1055`). -/
theorem integral_value_sub_meanVal_sq (u : H10Unit) :
    ∫ x in (0 : ℝ)..1, (TauCeti.W1p.value (u : H1Unit) x - meanVal u) ^ 2 =
      ‖TauCeti.W1p.value (u : H1Unit)‖ ^ 2 - meanVal u ^ 2 := by
  have hv := intervalIntegrable_value u
  have hv2 := intervalIntegrable_value_sq u
  have hid : ∀ x : ℝ, (TauCeti.W1p.value (u : H1Unit) x - meanVal u) ^ 2 =
      (TauCeti.W1p.value (u : H1Unit) x) ^ 2 -
        2 * meanVal u * TauCeti.W1p.value (u : H1Unit) x + meanVal u ^ 2 := fun _ ↦ by ring
  simp_rw [hid]
  rw [intervalIntegral.integral_add (hv2.sub (hv.const_mul (2 * meanVal u)))
        intervalIntegrable_const,
      intervalIntegral.integral_sub hv2 (hv.const_mul (2 * meanVal u)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      ← norm_l2Unit_sq_eq_integral, ← meanVal_def]
  simp only [sub_zero, smul_eq_mul]; ring

/-- Cauchy–Schwarz bound `|ū| ≤ ‖u‖_{L²(0, 1)}`. -/
theorem abs_meanVal_le_norm (u : H10Unit) : |meanVal u| ≤ ‖TauCeti.W1p.value (u : H1Unit)‖ := by
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..1, (TauCeti.W1p.value (u : H1Unit) x - meanVal u) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  rw [integral_value_sub_meanVal_sq] at hnonneg
  have hsq : |meanVal u| ^ 2 ≤ ‖TauCeti.W1p.value (u : H1Unit)‖ ^ 2 := by rw [sq_abs]; linarith
  nlinarith [abs_nonneg (meanVal u), norm_nonneg (TauCeti.W1p.value (u : H1Unit))]

@[simp] theorem dirichletSeminorm_eq_zero_iff (u : H10Unit) :
    dirichletSeminorm u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by
    subst h; simp [dirichletSeminorm_def, ← TauCeti.W1p.gradientL_apply]⟩
  have hg : TauCeti.W1p.gradient (u : H1Unit) = 0 :=
    norm_eq_zero.mp (by rwa [← dirichletSeminorm_def])
  have hv_le := friedrichs_poincare_unit u; rw [h0] at hv_le
  have hv : TauCeti.W1p.value (u : H1Unit) = 0 :=
    norm_eq_zero.mp (le_antisymm hv_le (norm_nonneg _))
  have hv0 : TauCeti.W1p.value ((0 : H10Unit) : H1Unit) = 0 := by
    rw [Submodule.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]
  have hg0 : TauCeti.W1p.gradient ((0 : H10Unit) : H1Unit) = 0 := by
    rw [Submodule.coe_zero, ← TauCeti.W1p.gradientL_apply, map_zero]
  exact Subtype.ext (TauCeti.W1p.ext (hv.trans hv0.symm) (hg.trans hg0.symm))

theorem dirichletSeminorm_pos_iff {u : H10Unit} : 0 < dirichletSeminorm u ↔ u ≠ 0 := by
  refine ⟨fun hp h0 ↦ ?_, fun hne ↦ lt_of_le_of_ne (dirichletSeminorm_nonneg u)
    (Ne.symm ((dirichletSeminorm_eq_zero_iff u).not.2 hne))⟩
  rw [h0, (dirichletSeminorm_eq_zero_iff 0).2 rfl] at hp; exact lt_irrefl 0 hp

theorem dirichletSeminorm_smul (c : ℝ) (u : H10Unit) :
    dirichletSeminorm (c • u) = |c| * dirichletSeminorm u := by
  rw [dirichletSeminorm_def, dirichletSeminorm_def, Submodule.coe_smul,
    ← TauCeti.W1p.gradientL_apply, map_smul, norm_smul, Real.norm_eq_abs,
    TauCeti.W1p.gradientL_apply]

private def tActionFun (u : H10Unit) (x : ℝ) : ℝ :=
  x * meanVal u - ∫ s in (0 : ℝ)..x, contRep u (projIcc 0 1 zero_le_one s)

private lemma hasDerivAt_tActionFun (u : H10Unit) (x : ℝ) :
    HasDerivAt (tActionFun u) (meanVal u - contRep u (projIcc 0 1 zero_le_one x)) x := by
  let g : ℝ → ℝ := fun s ↦ contRep u (projIcc 0 1 zero_le_one s)
  have hg : Continuous g := (contRep u).continuous.comp continuous_projIcc
  have hd1 : HasDerivAt (fun y : ℝ ↦ y * meanVal u) (meanVal u) x := by
    simpa using (hasDerivAt_id x).mul_const (meanVal u)
  exact hd1.sub (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
    (hg.stronglyMeasurableAtFilter volume (nhds x)) hg.continuousAt)

private lemma norm_tActionDeriv_le (u : H10Unit) (x : ℝ) :
    ‖meanVal u - contRep u (projIcc 0 1 zero_le_one x)‖ ≤ |meanVal u| + ‖contRep u‖ :=
  (norm_sub_le _ _).trans (by
    rw [Real.norm_eq_abs]; gcongr; exact ContinuousMap.norm_coe_le_norm (contRep u) _)

private lemma lipschitzWith_tActionFun (u : H10Unit) :
    LipschitzWith (⟨|meanVal u| + ‖contRep u‖, by positivity⟩ : NNReal) (tActionFun u) := by
  let K : NNReal := ⟨|meanVal u| + ‖contRep u‖, by positivity⟩
  change LipschitzWith K (tActionFun u)
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_tActionFun u x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, (hasDerivAt_tActionFun u x).deriv]
  exact norm_tActionDeriv_le u x

private def convectionOpTRaw (u : H10Unit) : H10Unit :=
  ofLipschitzBoundaryZero (lipschitzWith_tActionFun u) (by simp [tActionFun])
    (by simp [tActionFun, ← meanVal_eq_integral_contRep])
    ((continuous_const.sub ((contRep u).continuous.comp continuous_projIcc)).aestronglyMeasurable)
    (Filter.Eventually.of_forall (norm_tActionDeriv_le u))
    (Filter.Eventually.of_forall (hasDerivAt_tActionFun u))

private lemma dirichletInner_convectionOpTRaw (u q : H10Unit) :
    dirichletInner (convectionOpTRaw u) q = convectionInner u q := by
  let f' : ℝ → ℝ := fun x ↦ meanVal u - contRep u (projIcc 0 1 zero_le_one x)
  have hw_grad : TauCeti.W1p.gradient (convectionOpTRaw u : H1Unit)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f' :=
    gradient_ofLipschitzBoundaryZero_ae _ _ _ _ _ _
  have hcongr : dirichletInner (convectionOpTRaw u) q =
      ∫ x in (0 : ℝ)..1, f' x * TauCeti.W1p.gradient (q : H1Unit) x := by
    rw [dirichletInner_eq_integral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hw_grad] with x hx; rw [hx]
  have huq_int : IntervalIntegrable
      (fun x ↦ contRep u (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient (q : H1Unit) x)
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h2 : Integrable
        (fun x ↦ TauCeti.W1p.value (u : H1Unit) x * TauCeti.W1p.gradient (q : H1Unit) x)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      simpa [RCLike.inner_apply, mul_comm] using MeasureTheory.L2.integrable_inner (𝕜 := ℝ)
        (TauCeti.W1p.value (u : H1Unit)) (TauCeti.W1p.gradient (q : H1Unit))
    exact h2.congr (by filter_upwards [value_ae_eq_contRep u] with x hx; rw [hx])
  have hsplit : ∫ x in (0 : ℝ)..1, f' x * TauCeti.W1p.gradient (q : H1Unit) x =
      meanVal u * (∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient (q : H1Unit) x) -
        ∫ x in (0 : ℝ)..1,
          contRep u (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient (q : H1Unit) x := by
    have hid : ∀ x : ℝ, f' x * TauCeti.W1p.gradient (q : H1Unit) x =
        meanVal u * TauCeti.W1p.gradient (q : H1Unit) x -
          contRep u (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient (q : H1Unit) x :=
      fun _ ↦ by dsimp [f']; ring
    simp_rw [hid]
    rw [intervalIntegral.integral_sub ((intervalIntegrable_gradient q).const_mul (meanVal u))
      huq_int, intervalIntegral.integral_const_mul]
  have hconv_qu : ∫ x in (0 : ℝ)..1,
      contRep u (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient (q : H1Unit) x =
      convectionInner q u := by
    rw [convectionInner_eq_integral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (by filter_upwards [value_ae_eq_contRep u] with x hx; rw [hx, mul_comm])
  rw [hcongr, hsplit, integral_gradient_eq_zero, mul_zero, zero_sub, hconv_qu,
    convectionInner_skew u q]

private def convectionOpTLinear : H10Unit →ₗ[ℝ] H10Unit where
  toFun := convectionOpTRaw
  map_add' u v := by
    have hself : dirichletInner
        (convectionOpTRaw (u + v) - (convectionOpTRaw u + convectionOpTRaw v))
        (convectionOpTRaw (u + v) - (convectionOpTRaw u + convectionOpTRaw v)) = 0 := by
      rw [dirichletInner_sub_left, dirichletInner_add_left, dirichletInner_convectionOpTRaw,
        dirichletInner_convectionOpTRaw, dirichletInner_convectionOpTRaw, convectionInner_add_left,
        sub_self]
    rwa [dirichletInner_self_eq_sq, sq_eq_zero_iff, dirichletSeminorm_eq_zero_iff,
      sub_eq_zero] at hself
  map_smul' c u := by
    have hself : dirichletInner (convectionOpTRaw (c • u) - c • convectionOpTRaw u)
        (convectionOpTRaw (c • u) - c • convectionOpTRaw u) = 0 := by
      rw [dirichletInner_sub_left, dirichletInner_smul_left, dirichletInner_convectionOpTRaw,
        dirichletInner_convectionOpTRaw, convectionInner_smul_left, sub_self]
    rwa [dirichletInner_self_eq_sq, sq_eq_zero_iff, dirichletSeminorm_eq_zero_iff,
      sub_eq_zero] at hself

/-- The antisymmetric convection operator `T : H¹₀(0, 1) →L[ℝ] H¹₀(0, 1)` uniquely characterized by
`a₀(T u, q) = (u', q)` for all `q ∈ H¹₀(0, 1)` (`L1045–1048`). -/
def convectionOpT : H10Unit →L[ℝ] H10Unit :=
  convectionOpTLinear.mkContinuous (Real.sqrt 2) fun u ↦ by
    let w := convectionOpTRaw u
    have h1 : dirichletSeminorm w ^ 2 ≤ dirichletSeminorm w * dirichletSeminorm u := by
      rw [← dirichletInner_self_eq_sq, dirichletInner_convectionOpTRaw]
      exact (le_abs_self _).trans ((abs_convectionInner_le u w).trans_eq (mul_comm _ _))
    have hw_le : dirichletSeminorm w ≤ dirichletSeminorm u := by
      nlinarith [dirichletSeminorm_nonneg w, dirichletSeminorm_nonneg u]
    have hu_norm : dirichletSeminorm u ^ 2 ≤ ‖u‖ ^ 2 := by
      change dirichletSeminorm u ^ 2 ≤ ‖(u : H1Unit)‖ ^ 2
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, ← dirichletSeminorm_def]
      linarith [sq_nonneg ‖TauCeti.W1p.value (u : H1Unit)‖]
    have hw_sq : dirichletSeminorm w ^ 2 ≤ ‖u‖ ^ 2 :=
      (sq_le_sq.2 (by rwa [abs_of_nonneg (dirichletSeminorm_nonneg w),
        abs_of_nonneg (dirichletSeminorm_nonneg u)])).trans hu_norm
    have h2 : ‖w‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      linarith [norm_sq_le_two_mul_dirichletSeminorm_sq w]
    change ‖w‖ ≤ Real.sqrt 2 * ‖u‖
    nlinarith [norm_nonneg w, mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u)]

/-- Defining Riesz identity `a₀(T u, q) = (u', q)` (`L1047`). -/
theorem dirichletInner_convectionOpT (u q : H10Unit) :
    dirichletInner (convectionOpT u) q = convectionInner u q :=
  dirichletInner_convectionOpTRaw u q

/-- Uniqueness characterization of `convectionOpT u`. -/
theorem convectionOpT_eq_iff (u w : H10Unit) :
    convectionOpT u = w ↔ ∀ q : H10Unit, dirichletInner w q = convectionInner u q := by
  refine ⟨fun h q ↦ h ▸ dirichletInner_convectionOpT u q, fun hw ↦ ?_⟩
  have h0 : dirichletInner (convectionOpT u - w) (convectionOpT u - w) = 0 := by
    rw [dirichletInner_sub_left, dirichletInner_convectionOpT, hw, sub_self]
  rwa [dirichletInner_self_eq_sq, sq_eq_zero_iff, dirichletSeminorm_eq_zero_iff, sub_eq_zero] at h0

/-- Skew-symmetry `a₀(T u, q) = -a₀(T q, u)` (`L1045`). -/
theorem dirichletInner_convectionOpT_skew (u q : H10Unit) :
    dirichletInner (convectionOpT u) q = -dirichletInner (convectionOpT q) u := by
  rw [dirichletInner_convectionOpT, dirichletInner_convectionOpT, convectionInner_skew]

/-- Orthogonality `a₀(T u, u) = 0` (`L1062`). -/
@[simp] theorem dirichletInner_convectionOpT_self (u : H10Unit) :
    dirichletInner (convectionOpT u) u = 0 := by
  rw [dirichletInner_convectionOpT, convectionInner_self]

/-- **Explicit integral formula for `T u`** (`\label{eq:T-Action}`, `L1050–1052`):
`(T u)(x) = x ū - ∫₀ˣ u(s) ds` for every `x ∈ [0, 1]`. -/
theorem contRep_convectionOpT (u : H10Unit) (x : Icc (0 : ℝ) 1) :
    contRep (convectionOpT u) x =
      x.1 * meanVal u - ∫ s in (0 : ℝ)..x.1, TauCeti.W1p.value (u : H1Unit) s := by
  have hval : TauCeti.W1p.value (convectionOpT u : H1Unit)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] tActionFun u :=
    value_ofLipschitzBoundaryZero_ae _ _ _ _ _ _
  rw [contRep_eq_of_value_ae (lipschitzWith_tActionFun u).continuous.continuousOn hval x]
  dsimp [tActionFun]; congr 1
  rw [intervalIntegral.integral_of_le x.2.1, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le x.2.1, integral_Ioc_eq_integral_Ioo]
  have hae := ae_imp_of_ae_restrict (value_ae_eq_contRep u)
  refine integral_congr_ae ?_
  change ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) x.1), _
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae] with s hs hsx; exact (hs ⟨hsx.1, lt_of_lt_of_le hsx.2 x.2.2⟩).symm

/-- Almost-everywhere weak derivative `(T u)' = ū - u` on `(0, 1)` (`L1050–1055`). -/
theorem gradient_convectionOpT_ae (u : H10Unit) :
    TauCeti.W1p.gradient (convectionOpT u : H1Unit) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ meanVal u - TauCeti.W1p.value (u : H1Unit) x := by
  have hgrad : TauCeti.W1p.gradient (convectionOpT u : H1Unit)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ meanVal u - contRep u (projIcc 0 1 zero_le_one x) :=
    gradient_ofLipschitzBoundaryZero_ae _ _ _ _ _ _
  filter_upwards [hgrad, value_ae_eq_contRep u] with x hx hval; rw [hx, hval]

/-- **Dirichlet seminorm squared of `T u`** (`\label{eq:T-NormSq}`, `L1054–1056`):
`|T u|² = ∫₀¹ (u(x) - ū)² dx`. -/
theorem dirichletSeminorm_convectionOpT_sq (u : H10Unit) :
    dirichletSeminorm (convectionOpT u) ^ 2 =
      ∫ x in (0 : ℝ)..1, (TauCeti.W1p.value (u : H1Unit) x - meanVal u) ^ 2 := by
  rw [dirichletSeminorm_sq_eq_integral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (by filter_upwards [gradient_convectionOpT_ae u] with x hx; rw [hx]; ring)

/-- **Pythagorean expansion of `|T u|²`** (`\label{eq:T-NormSq}`, `L1055`):
`|T u|² = ‖u‖_{L²(0, 1)}² - ū²`. -/
theorem dirichletSeminorm_convectionOpT_sq_eq_sub (u : H10Unit) :
    dirichletSeminorm (convectionOpT u) ^ 2 =
      ‖TauCeti.W1p.value (u : H1Unit)‖ ^ 2 - meanVal u ^ 2 := by
  rw [dirichletSeminorm_convectionOpT_sq, integral_value_sub_meanVal_sq]

/-- Contraction bound `|T u| ≤ ‖u‖_{L²(0, 1)}`. -/
theorem dirichletSeminorm_convectionOpT_le_norm (u : H10Unit) :
    dirichletSeminorm (convectionOpT u) ≤ ‖TauCeti.W1p.value (u : H1Unit)‖ := by
  have hsq : dirichletSeminorm (convectionOpT u) ^ 2 ≤ ‖TauCeti.W1p.value (u : H1Unit)‖ ^ 2 := by
    rw [dirichletSeminorm_convectionOpT_sq_eq_sub]; linarith [sq_nonneg (meanVal u)]
  nlinarith [dirichletSeminorm_nonneg (convectionOpT u),
    norm_nonneg (TauCeti.W1p.value (u : H1Unit))]

/-- Riesz representation `b(v, u) = a₀(ε u + T u, v)` (`L1060–1062`). -/
theorem cdBilin_eq_dirichletInner_riesz (ε : ℝ) (v u : H10Unit) :
    cdBilin ε v u = dirichletInner (ε • u + convectionOpT u) v := by
  rw [cdBilin_apply, dirichletInner_add_left, dirichletInner_smul_left,
    dirichletInner_convectionOpT]

private def gradH10L : H10Unit →L[ℝ] L2Unit :=
  TauCeti.W1p.gradientL.comp (TauCeti.w1p0Submodule volume unitIntervalOpen 2).toSubmodule.subtypeL

private lemma gradH10L_apply (u : H10Unit) :
    gradH10L u = TauCeti.W1p.gradient (u : H1Unit) := by
  rw [gradH10L, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    TauCeti.W1p.gradientL_apply]

/-- Continuous optimal trial inner-product bilinear form `(u, q)_* = ε² a₀(u, q) + a₀(T u, T q)`
(`\label{eq:COptNorm}`, `L1064–1065`). -/
def optBilin (ε : ℝ) : H10Unit →L[ℝ] H10Unit →L[ℝ] ℝ :=
  let pairL : H10Unit →L[ℝ] WithLp 2 (L2Unit × L2Unit) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ L2Unit L2Unit).symm.toContinuousLinearMap.comp
      ((ε • gradH10L).prod (gradH10L.comp convectionOpT))
  (((innerSL ℝ).comp pairL).flip.comp pairL).flip

@[simp] theorem optBilin_apply (ε : ℝ) (u q : H10Unit) :
    optBilin ε u q =
      ε ^ 2 * dirichletInner u q + dirichletInner (convectionOpT u) (convectionOpT q) := by
  simp only [optBilin, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
    ContinuousLinearMap.prod_apply, innerSL_apply_apply, WithLp.prod_inner_apply, smul_apply,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, gradH10L_apply, dirichletInner_def]
  ring

theorem optBilin_symm (ε : ℝ) (u q : H10Unit) : optBilin ε u q = optBilin ε q u := by
  simp only [optBilin_apply]
  rw [dirichletInner_symm u q, dirichletInner_symm (convectionOpT u) (convectionOpT q)]

theorem optBilin_self_nonneg (ε : ℝ) (u : H10Unit) : 0 ≤ optBilin ε u u := by
  rw [optBilin_apply, dirichletInner_self_eq_sq, dirichletInner_self_eq_sq]; positivity

/-- Coercivity estimate `(ε² / 2) ‖u‖² ≤ (u, u)_*` on `H¹₀(0, 1)`. -/
theorem optBilin_coercive (ε : ℝ) (u : H10Unit) : (ε ^ 2 / 2) * ‖u‖ ^ 2 ≤ optBilin ε u u := by
  rw [optBilin_apply, dirichletInner_self_eq_sq, dirichletInner_self_eq_sq]
  nlinarith [norm_sq_le_two_mul_dirichletSeminorm_sq u, sq_nonneg ε,
    sq_nonneg (dirichletSeminorm (convectionOpT u))]

/-- Continuous optimal trial norm `‖u‖_* = √((u, u)_*)` (`L1060–1065`). -/
def optNorm (ε : ℝ) (u : H10Unit) : ℝ := Real.sqrt (optBilin ε u u)
theorem optNorm_def (ε : ℝ) (u : H10Unit) : optNorm ε u = Real.sqrt (optBilin ε u u) := by rfl
@[simp] theorem optNorm_nonneg (ε : ℝ) (u : H10Unit) : 0 ≤ optNorm ε u := Real.sqrt_nonneg _
@[simp] theorem optNorm_zero (ε : ℝ) : optNorm ε 0 = 0 := by simp [optNorm_def]

/-- **Continuous optimal trial norm squared** (`\label{eq:COptNorm}`, `L1064–1065`):
`‖u‖_*² = ε² |u|² + |T u|²`. -/
theorem optNorm_sq (ε : ℝ) (u : H10Unit) :
    optNorm ε u ^ 2 =
      ε ^ 2 * dirichletSeminorm u ^ 2 + dirichletSeminorm (convectionOpT u) ^ 2 := by
  rw [optNorm_def, Real.sq_sqrt (optBilin_self_nonneg ε u), optBilin_apply,
    dirichletInner_self_eq_sq, dirichletInner_self_eq_sq]

theorem optNorm_smul (ε c : ℝ) (u : H10Unit) : optNorm ε (c • u) = |c| * optNorm ε u := by
  have hsq : optNorm ε (c • u) ^ 2 = (|c| * optNorm ε u) ^ 2 := by
    rw [optNorm_sq, map_smul, dirichletSeminorm_smul, dirichletSeminorm_smul, mul_pow, mul_pow,
      mul_pow, sq_abs, optNorm_sq]
    ring
  nlinarith [optNorm_nonneg ε (c • u), mul_nonneg (abs_nonneg c) (optNorm_nonneg ε u)]

theorem optNorm_neg (ε : ℝ) (u : H10Unit) : optNorm ε (-u) = optNorm ε u := by
  rw [← neg_one_smul ℝ u, optNorm_smul]; simp

/-- **Expanded continuous optimal trial norm squared** (`\label{eq:COptNorm}`, `L1065`):
`‖u‖_*² = ε² |u|² + ‖u‖_{L²(0, 1)}² - ū²`. -/
theorem optNorm_sq_eq_sub (ε : ℝ) (u : H10Unit) :
    optNorm ε u ^ 2 =
      ε ^ 2 * dirichletSeminorm u ^ 2 + ‖TauCeti.W1p.value (u : H1Unit)‖ ^ 2 - meanVal u ^ 2 := by
  rw [optNorm_sq, dirichletSeminorm_convectionOpT_sq_eq_sub]; ring

/-- Norm of the Riesz test element `v = ε u + T u` equals `‖u‖_*` (`L1062–1065`). -/
theorem dirichletSeminorm_rieszTest (ε : ℝ) (u : H10Unit) :
    dirichletSeminorm (ε • u + convectionOpT u) = optNorm ε u := by
  have hsq : dirichletSeminorm (ε • u + convectionOpT u) ^ 2 = optNorm ε u ^ 2 := by
    rw [← dirichletInner_self_eq_sq, dirichletInner_add_left, dirichletInner_add_right,
      dirichletInner_add_right, dirichletInner_smul_left, dirichletInner_smul_right,
      dirichletInner_smul_left, dirichletInner_smul_right, dirichletInner_symm u (convectionOpT u),
      dirichletInner_convectionOpT_self, dirichletInner_self_eq_sq, dirichletInner_self_eq_sq,
      optNorm_sq]
    ring
  nlinarith [dirichletSeminorm_nonneg (ε • u + convectionOpT u), optNorm_nonneg ε u]

/-- Pairing identity `b(ε u + T u, u) = ‖u‖_*²` (`L1062–1065`). -/
theorem cdBilin_rieszTest_eq (ε : ℝ) (u : H10Unit) :
    cdBilin ε (ε • u + convectionOpT u) u = optNorm ε u ^ 2 := by
  rw [cdBilin_eq_dirichletInner_riesz, dirichletInner_self_eq_sq, dirichletSeminorm_rieszTest]

/-- **Sharp continuous boundedness (`M = 1`)** (`L1060–1067`): `|b(v, u)| ≤ |v| ‖u‖_*`. -/
theorem abs_cdBilin_le_optNorm (ε : ℝ) (v u : H10Unit) :
    |cdBilin ε v u| ≤ dirichletSeminorm v * optNorm ε u := by
  rw [cdBilin_eq_dirichletInner_riesz, mul_comm, ← dirichletSeminorm_rieszTest]
  exact abs_dirichletInner_le _ _

private lemma ciSup_div_eq_of_attained {α : Type*} [Zero α] {g : α → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hle : ∀ v : α, v ≠ 0 → g v ≤ M)
    (hatt : M = 0 ∨ ∃ v₀ : α, v₀ ≠ 0 ∧ g v₀ = M) : (⨆ (v : α) (_ : v ≠ 0), g v) = M := by
  let h : α → ℝ := fun v ↦ ⨆ (_ : v ≠ 0), g v
  have hh_zero : h 0 = 0 := by simp [h]
  have hh_ne : ∀ {v : α}, v ≠ 0 → h v = g v := fun hv ↦ by
    have : Unique (_ ≠ (0 : α)) := ⟨⟨hv⟩, fun _ ↦ Subsingleton.elim _ _⟩
    exact ciSup_unique
  have hh_le : ∀ v : α, h v ≤ M := fun v ↦ by
    by_cases hv : v = 0
    · simpa [hv, hh_zero] using hM
    · exact hh_ne hv ▸ hle v hv
  have hbdd : BddAbove (Set.range h) := ⟨M, Set.forall_mem_range.2 hh_le⟩
  refine le_antisymm (ciSup_le hh_le) ?_
  rcases hatt with rfl | ⟨v₀, hv₀, hgv₀⟩
  · simpa [hh_zero] using le_ciSup hbdd (0 : α)
  · rw [← hgv₀, ← hh_ne hv₀]; exact le_ciSup hbdd v₀

/-- **Supremum characterization of the continuous optimal trial norm** (`L1060`, `M = m = 1`). -/
theorem iSup_cdBilin_div_eq_optNorm (ε : ℝ) (u : H10Unit) :
    (⨆ (v : H10Unit) (_ : v ≠ 0), |cdBilin ε v u| / dirichletSeminorm v) = optNorm ε u := by
  refine ciSup_div_eq_of_attained (optNorm_nonneg ε u) (fun v hv ↦ ?_) ?_
  · rw [div_le_iff₀ (dirichletSeminorm_pos_iff.2 hv), mul_comm]; exact abs_cdBilin_le_optNorm ε v u
  · by_cases h0 : optNorm ε u = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < optNorm ε u := lt_of_le_of_ne (optNorm_nonneg ε u) (Ne.symm h0)
      let v₀ : H10Unit := ε • u + convectionOpT u
      have hv₀_norm : dirichletSeminorm v₀ = optNorm ε u := dirichletSeminorm_rieszTest ε u
      refine ⟨v₀, dirichletSeminorm_pos_iff.1 (hv₀_norm ▸ hpos), ?_⟩
      rw [cdBilin_rieszTest_eq, abs_of_nonneg (sq_nonneg _), hv₀_norm, sq,
        mul_div_cancel_right₀ _ hpos.ne']

/-! ### Section 5.1: Elliptic Projection `P_h` and Discrete Optimal Trial Norm -/

private lemma norm_le_sqrt_two_mul_norm_gradH10L (u : H10Unit) :
    ‖u‖ ≤ Real.sqrt 2 * ‖gradH10L u‖ := by
  have h1 := norm_sq_le_two_mul_dirichletSeminorm_sq u
  rw [dirichletSeminorm_def, ← gradH10L_apply] at h1
  have h2 : ‖u‖ ^ 2 ≤ (Real.sqrt 2 * ‖gradH10L u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact h1
  nlinarith [norm_nonneg u, mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (gradH10L u))]

private lemma gradH10L_injective : Function.Injective gradH10L := fun u v huv ↦ by
  have hd : dirichletSeminorm (u - v) = 0 := by
    rw [dirichletSeminorm_def, ← gradH10L_apply, map_sub, huv, sub_self, norm_zero]
  exact sub_eq_zero.mp ((dirichletSeminorm_eq_zero_iff (u - v)).1 hd)

private def gradSubspaceEquiv (V_h : Submodule ℝ H10Unit) :
    V_h ≃ₗ[ℝ] V_h.map gradH10L.toLinearMap :=
  (LinearEquiv.ofInjective (gradH10L.toLinearMap.comp V_h.subtype)
    (gradH10L_injective.comp Subtype.val_injective)).trans
    (LinearEquiv.ofEq _ _ (by ext y; simp [Submodule.mem_map]))

private def gradSubspaceInv (V_h : Submodule ℝ H10Unit) :
    (V_h.map gradH10L.toLinearMap) →L[ℝ] H10Unit :=
  let e := gradSubspaceEquiv V_h
  (V_h.subtype.comp e.symm.toLinearMap).mkContinuous (Real.sqrt 2) fun y ↦ by
    have hy : gradH10L (e.symm y).1 = y.1 :=
      (rfl : (e (e.symm y)).1 = gradH10L (e.symm y).1).symm.trans
        (congrArg Subtype.val (e.apply_symm_apply y))
    simpa [hy] using norm_le_sqrt_two_mul_norm_gradH10L (e.symm y).1

private lemma gradSubspaceInv_mem (V_h : Submodule ℝ H10Unit)
    (y : V_h.map gradH10L.toLinearMap) : gradSubspaceInv V_h y ∈ V_h := Subtype.prop _

private lemma gradH10L_gradSubspaceInv (V_h : Submodule ℝ H10Unit)
    (y : V_h.map gradH10L.toLinearMap) : gradH10L (gradSubspaceInv V_h y) = y.1 :=
  let e := gradSubspaceEquiv V_h
  (rfl : (e (e.symm y)).1 = gradH10L (gradSubspaceInv V_h y)).symm.trans
    (congrArg Subtype.val (e.apply_symm_apply y))

private lemma completeSpace_map_gradH10L (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) : CompleteSpace (V_h.map gradH10L.toLinearMap) := by
  refine UniformSpace.complete_of_cauchySeq_tendsto fun y hy ↦ ?_
  let inv := gradSubspaceInv V_h
  obtain ⟨x, hx_tend⟩ := cauchySeq_tendsto_of_complete (inv.uniformContinuous.comp_cauchySeq hy)
  have hx_mem : x ∈ V_h :=
    hVh.mem_of_tendsto hx_tend (Filter.Eventually.of_forall fun k ↦ gradSubspaceInv_mem V_h (y k))
  refine ⟨⟨gradH10L x, Submodule.mem_map_of_mem hx_mem⟩, ?_⟩
  rw [tendsto_subtype_rng]
  have hy_eq : (fun k ↦ (y k : L2Unit)) = fun k ↦ gradH10L (inv (y k)) :=
    funext fun k ↦ (gradH10L_gradSubspaceInv V_h (y k)).symm
  rw [hy_eq]; exact gradH10L.continuous.tendsto x |>.comp hx_tend

/-- Standard `a₀`-elliptic projection `P_h : H¹₀(0, 1) →L[ℝ] H¹₀(0, 1)` onto a closed test
subspace `V_h ⊆ H¹₀(0, 1)` characterized by `a₀(P_h u, v_h) = a₀(u, v_h)` for `v_h ∈ V_h`
(`L1069–1072`). -/
def ellipticProj (V_h : Submodule ℝ H10Unit) (hVh : IsClosed (V_h : Set H10Unit)) :
    H10Unit →L[ℝ] H10Unit :=
  have : CompleteSpace (V_h.map gradH10L.toLinearMap) := completeSpace_map_gradH10L V_h hVh
  (gradSubspaceInv V_h).comp ((V_h.map gradH10L.toLinearMap).orthogonalProjectionOnto.comp gradH10L)

/-- Range membership `P_h u ∈ V_h` (`L1069`). -/
theorem ellipticProj_mem (V_h : Submodule ℝ H10Unit) (hVh : IsClosed (V_h : Set H10Unit))
    (u : H10Unit) : ellipticProj V_h hVh u ∈ V_h := gradSubspaceInv_mem V_h _

/-- Defining Galerkin orthogonality `a₀(P_h u, v_h) = a₀(u, v_h)` for all `v_h ∈ V_h` (`L1071`). -/
theorem dirichletInner_ellipticProj_left (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) (u : H10Unit) {v_h : H10Unit} (hv_h : v_h ∈ V_h) :
    dirichletInner (ellipticProj V_h hVh u) v_h = dirichletInner u v_h := by
  let W_h := V_h.map gradH10L.toLinearMap
  have : CompleteSpace W_h := completeSpace_map_gradH10L V_h hVh
  have hg : gradH10L (ellipticProj V_h hVh u) = W_h.starProjection (gradH10L u) := by
    rw [W_h.starProjection_apply]; exact gradH10L_gradSubspaceInv V_h _
  have horth := W_h.starProjection_inner_eq_zero (gradH10L u) (gradH10L v_h)
    (Submodule.mem_map_of_mem hv_h)
  rw [inner_sub_left, sub_eq_zero] at horth
  rw [dirichletInner_def, dirichletInner_def, ← gradH10L_apply, ← gradH10L_apply,
    ← gradH10L_apply, hg, horth.symm]

theorem dirichletInner_ellipticProj_right (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) {v_h : H10Unit} (hv_h : v_h ∈ V_h) (u : H10Unit) :
    dirichletInner v_h (ellipticProj V_h hVh u) = dirichletInner v_h u := by
  rw [dirichletInner_symm, dirichletInner_ellipticProj_left V_h hVh u hv_h, dirichletInner_symm]

theorem dirichletInner_sub_ellipticProj_eq_zero (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) (u : H10Unit) {v_h : H10Unit} (hv_h : v_h ∈ V_h) :
    dirichletInner (u - ellipticProj V_h hVh u) v_h = 0 := by
  rw [dirichletInner_sub_left, dirichletInner_ellipticProj_left V_h hVh u hv_h, sub_self]

/-- Uniqueness characterization of `ellipticProj V_h hVh u` (`L1070–1072`). -/
theorem ellipticProj_eq_iff (V_h : Submodule ℝ H10Unit) (hVh : IsClosed (V_h : Set H10Unit))
    (u w : H10Unit) :
    ellipticProj V_h hVh u = w ↔
      w ∈ V_h ∧ ∀ v_h ∈ V_h, dirichletInner w v_h = dirichletInner u v_h := by
  refine ⟨fun h ↦ h ▸ ⟨ellipticProj_mem V_h hVh u,
    fun _ hv_h ↦ dirichletInner_ellipticProj_left V_h hVh u hv_h⟩, fun ⟨hw_mem, hw_orth⟩ ↦ ?_⟩
  have hdiff_mem : ellipticProj V_h hVh u - w ∈ V_h :=
    Submodule.sub_mem V_h (ellipticProj_mem V_h hVh u) hw_mem
  have h0 : dirichletInner (ellipticProj V_h hVh u - w) (ellipticProj V_h hVh u - w) = 0 := by
    rw [dirichletInner_sub_left, dirichletInner_ellipticProj_left V_h hVh u hdiff_mem,
      hw_orth _ hdiff_mem, sub_self]
  rwa [dirichletInner_self_eq_sq, sq_eq_zero_iff, dirichletSeminorm_eq_zero_iff, sub_eq_zero] at h0

/-- `P_h u = u` whenever `u ∈ V_h`. -/
theorem ellipticProj_eq_self (V_h : Submodule ℝ H10Unit) (hVh : IsClosed (V_h : Set H10Unit))
    {u : H10Unit} (hu : u ∈ V_h) : ellipticProj V_h hVh u = u :=
  (ellipticProj_eq_iff V_h hVh u u).2 ⟨hu, fun _ _ ↦ rfl⟩

@[simp] theorem ellipticProj_idem (V_h : Submodule ℝ H10Unit) (hVh : IsClosed (V_h : Set H10Unit))
    (u : H10Unit) : ellipticProj V_h hVh (ellipticProj V_h hVh u) = ellipticProj V_h hVh u :=
  ellipticProj_eq_self V_h hVh (ellipticProj_mem V_h hVh u)

/-- `a₀`-self-adjointness `a₀(P_h u, w) = a₀(u, P_h w)`. -/
theorem dirichletInner_ellipticProj_symm (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) (u w : H10Unit) :
    dirichletInner (ellipticProj V_h hVh u) w = dirichletInner u (ellipticProj V_h hVh w) := by
  rw [← dirichletInner_ellipticProj_right V_h hVh (ellipticProj_mem V_h hVh u) w,
    dirichletInner_ellipticProj_left V_h hVh u (ellipticProj_mem V_h hVh w)]

/-- Pythagorean identity `|u|² = |P_h u|² + |u - P_h u|²`. -/
theorem dirichletSeminorm_sq_eq_ellipticProj_add_sub (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) (u : H10Unit) :
    dirichletSeminorm u ^ 2 =
      dirichletSeminorm (ellipticProj V_h hVh u) ^ 2 +
        dirichletSeminorm (u - ellipticProj V_h hVh u) ^ 2 := by
  let p := ellipticProj V_h hVh u
  conv_lhs => rw [(add_sub_cancel p u).symm, ← dirichletInner_self_eq_sq]
  rw [dirichletInner_add_left, dirichletInner_add_right, dirichletInner_add_right,
    dirichletInner_symm p (u - p),
    dirichletInner_sub_ellipticProj_eq_zero V_h hVh u (ellipticProj_mem V_h hVh u),
    dirichletInner_self_eq_sq, dirichletInner_self_eq_sq]; ring

/-- `a₀`-contraction `|P_h u| ≤ |u|` (`L1124`). -/
theorem dirichletSeminorm_ellipticProj_le (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) (u : H10Unit) :
    dirichletSeminorm (ellipticProj V_h hVh u) ≤ dirichletSeminorm u := by
  nlinarith [dirichletSeminorm_sq_eq_ellipticProj_add_sub V_h hVh u,
    sq_nonneg (dirichletSeminorm (u - ellipticProj V_h hVh u)),
    dirichletSeminorm_nonneg (ellipticProj V_h hVh u), dirichletSeminorm_nonneg u]

/-- Supremum definition of the discrete optimal trial norm
`‖u_h‖_{*,h} = sup_{0 ≠ v_h ∈ V_h} |b(v_h, u_h)| / |v_h|` (`\label{eq:dotn}`, `L1075–1077`). -/
def discOptSupNorm (ε : ℝ) (V_h : Submodule ℝ H10Unit) (u : H10Unit) : ℝ :=
  ⨆ (v_h : V_h) (_ : (v_h : H10Unit) ≠ 0), |cdBilin ε v_h.1 u| / dirichletSeminorm v_h.1
theorem discOptSupNorm_def (ε : ℝ) (V_h : Submodule ℝ H10Unit) (u : H10Unit) :
    discOptSupNorm ε V_h u =
      ⨆ (v_h : V_h) (_ : (v_h : H10Unit) ≠ 0), |cdBilin ε v_h.1 u| / dirichletSeminorm v_h.1 := by
  rfl

/-- Discrete Riesz representation `b(v_h, u) = ε a₀(u, v_h) + a₀(P_h T u, v_h)` (`L1080`). -/
theorem cdBilin_eq_dirichletInner_ellipticProj (ε : ℝ) (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) {v_h : H10Unit} (hv_h : v_h ∈ V_h) (u : H10Unit) :
    cdBilin ε v_h u =
      ε * dirichletInner u v_h + dirichletInner (ellipticProj V_h hVh (convectionOpT u)) v_h := by
  rw [cdBilin_apply, ← dirichletInner_convectionOpT,
    dirichletInner_ellipticProj_left V_h hVh (convectionOpT u) hv_h]

/-- Orthogonality `a₀(P_h T u_h, u_h) = 0` whenever `u_h ∈ V_h` (`L1084`). -/
theorem dirichletInner_ellipticProj_convectionOpT_self (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) {u_h : H10Unit} (hu_h : u_h ∈ V_h) :
    dirichletInner (ellipticProj V_h hVh (convectionOpT u_h)) u_h = 0 := by
  rw [dirichletInner_ellipticProj_left V_h hVh (convectionOpT u_h) hu_h,
    dirichletInner_convectionOpT_self]

/-- Discrete optimal trial inner-product bilinear form
`(u, q)_{*,h} = ε² a₀(u, q) + a₀(P_h T u, P_h T q)` (`\label{eq:COptNorm-h}`, `L1088–1091`). -/
def discOptBilin (ε : ℝ) (V_h : Submodule ℝ H10Unit) (hVh : IsClosed (V_h : Set H10Unit)) :
    H10Unit →L[ℝ] H10Unit →L[ℝ] ℝ :=
  let pairL : H10Unit →L[ℝ] WithLp 2 (L2Unit × L2Unit) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ L2Unit L2Unit).symm.toContinuousLinearMap.comp
      ((ε • gradH10L).prod (gradH10L.comp ((ellipticProj V_h hVh).comp convectionOpT)))
  (((innerSL ℝ).comp pairL).flip.comp pairL).flip

@[simp] theorem discOptBilin_apply (ε : ℝ) (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) (u q : H10Unit) :
    discOptBilin ε V_h hVh u q =
      ε ^ 2 * dirichletInner u q +
        dirichletInner (ellipticProj V_h hVh (convectionOpT u))
          (ellipticProj V_h hVh (convectionOpT q)) := by
  simp only [discOptBilin, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
    ContinuousLinearMap.prod_apply, innerSL_apply_apply, WithLp.prod_inner_apply, smul_apply,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, gradH10L_apply, dirichletInner_def]
  ring

theorem discOptBilin_symm (ε : ℝ) (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) (u q : H10Unit) :
    discOptBilin ε V_h hVh u q = discOptBilin ε V_h hVh q u := by
  simp only [discOptBilin_apply]
  rw [dirichletInner_symm u q,
    dirichletInner_symm (ellipticProj V_h hVh (convectionOpT u))
      (ellipticProj V_h hVh (convectionOpT q))]

theorem discOptBilin_self_nonneg (ε : ℝ) (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) (u : H10Unit) : 0 ≤ discOptBilin ε V_h hVh u u := by
  rw [discOptBilin_apply, dirichletInner_self_eq_sq, dirichletInner_self_eq_sq]; positivity

/-- Coercivity estimate `(ε² / 2) ‖u‖² ≤ (u, u)_{*,h}` on `H¹₀(0, 1)`. -/
theorem discOptBilin_coercive (ε : ℝ) (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) (u : H10Unit) :
    (ε ^ 2 / 2) * ‖u‖ ^ 2 ≤ discOptBilin ε V_h hVh u u := by
  rw [discOptBilin_apply, dirichletInner_self_eq_sq, dirichletInner_self_eq_sq]
  nlinarith [norm_sq_le_two_mul_dirichletSeminorm_sq u, sq_nonneg ε,
    sq_nonneg (dirichletSeminorm (ellipticProj V_h hVh (convectionOpT u)))]

/-- Discrete optimal convection seminorm `|u|_{*,h} = |P_h T u|` (`\label{eq:COptNorm-h}`). -/
def discOptSeminorm (V_h : Submodule ℝ H10Unit) (hVh : IsClosed (V_h : Set H10Unit))
    (u : H10Unit) : ℝ := dirichletSeminorm (ellipticProj V_h hVh (convectionOpT u))
theorem discOptSeminorm_def (V_h : Submodule ℝ H10Unit) (hVh : IsClosed (V_h : Set H10Unit))
    (u : H10Unit) :
    discOptSeminorm V_h hVh u = dirichletSeminorm (ellipticProj V_h hVh (convectionOpT u)) := by rfl
@[simp] theorem discOptSeminorm_nonneg (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) (u : H10Unit) : 0 ≤ discOptSeminorm V_h hVh u :=
  dirichletSeminorm_nonneg _
@[simp] theorem discOptSeminorm_zero (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) : discOptSeminorm V_h hVh 0 = 0 := by
  simp [discOptSeminorm_def]
theorem discOptSeminorm_smul (V_h : Submodule ℝ H10Unit) (hVh : IsClosed (V_h : Set H10Unit))
    (c : ℝ) (u : H10Unit) :
    discOptSeminorm V_h hVh (c • u) = |c| * discOptSeminorm V_h hVh u := by
  rw [discOptSeminorm_def, discOptSeminorm_def, map_smul, map_smul, dirichletSeminorm_smul]

/-- Discrete optimal trial norm `‖u‖_{*,h} = √((u, u)_{*,h})` (`\label{eq:COptNorm-h}`). -/
def discOptNorm (ε : ℝ) (V_h : Submodule ℝ H10Unit) (hVh : IsClosed (V_h : Set H10Unit))
    (u : H10Unit) : ℝ := Real.sqrt (discOptBilin ε V_h hVh u u)
theorem discOptNorm_def (ε : ℝ) (V_h : Submodule ℝ H10Unit) (hVh : IsClosed (V_h : Set H10Unit))
    (u : H10Unit) : discOptNorm ε V_h hVh u = Real.sqrt (discOptBilin ε V_h hVh u u) := by rfl
@[simp] theorem discOptNorm_nonneg (ε : ℝ) (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) (u : H10Unit) : 0 ≤ discOptNorm ε V_h hVh u :=
  Real.sqrt_nonneg _
@[simp] theorem discOptNorm_zero (ε : ℝ) (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) : discOptNorm ε V_h hVh 0 = 0 := by simp [discOptNorm_def]

/-- **Discrete optimal norm squared identity** (`\label{eq:COptNorm-h}`, `L1088–1090`):
`‖u‖_{*,h}² = ε² |u|² + |u|_{*,h}²`. -/
theorem discOptNorm_sq (ε : ℝ) (V_h : Submodule ℝ H10Unit) (hVh : IsClosed (V_h : Set H10Unit))
    (u : H10Unit) :
    discOptNorm ε V_h hVh u ^ 2 =
      ε ^ 2 * dirichletSeminorm u ^ 2 + discOptSeminorm V_h hVh u ^ 2 := by
  rw [discOptNorm_def, Real.sq_sqrt (discOptBilin_self_nonneg ε V_h hVh u), discOptBilin_apply,
    dirichletInner_self_eq_sq, dirichletInner_self_eq_sq, discOptSeminorm_def]

theorem discOptNorm_smul (ε c : ℝ) (V_h : Submodule ℝ H10Unit) (hVh : IsClosed (V_h : Set H10Unit))
    (u : H10Unit) : discOptNorm ε V_h hVh (c • u) = |c| * discOptNorm ε V_h hVh u := by
  have hsq : discOptNorm ε V_h hVh (c • u) ^ 2 = (|c| * discOptNorm ε V_h hVh u) ^ 2 := by
    rw [discOptNorm_sq, dirichletSeminorm_smul, discOptSeminorm_smul, mul_pow, mul_pow, mul_pow,
      sq_abs, discOptNorm_sq]
    ring
  nlinarith [discOptNorm_nonneg ε V_h hVh (c • u),
    mul_nonneg (abs_nonneg c) (discOptNorm_nonneg ε V_h hVh u)]

theorem discOptNorm_neg (ε : ℝ) (V_h : Submodule ℝ H10Unit) (hVh : IsClosed (V_h : Set H10Unit))
    (u : H10Unit) : discOptNorm ε V_h hVh (-u) = discOptNorm ε V_h hVh u := by
  rw [← neg_one_smul ℝ u, discOptNorm_smul]; simp

/-- Monotonicity `‖u‖_{*,h}² ≤ ‖u‖_*²` on all of `H¹₀(0, 1)` (`L1091`, `L1124`). -/
theorem discOptNorm_sq_le_optNorm_sq (ε : ℝ) (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) (u : H10Unit) :
    discOptNorm ε V_h hVh u ^ 2 ≤ optNorm ε u ^ 2 := by
  rw [discOptNorm_sq, optNorm_sq, discOptSeminorm_def]
  have hle := dirichletSeminorm_ellipticProj_le V_h hVh (convectionOpT u)
  have hsq : dirichletSeminorm (ellipticProj V_h hVh (convectionOpT u)) ^ 2 ≤
      dirichletSeminorm (convectionOpT u) ^ 2 :=
    sq_le_sq.2 (by rwa [abs_of_nonneg (dirichletSeminorm_nonneg _),
      abs_of_nonneg (dirichletSeminorm_nonneg _)])
  linarith

theorem discOptNorm_le_optNorm (ε : ℝ) (V_h : Submodule ℝ H10Unit)
    (hVh : IsClosed (V_h : Set H10Unit)) (u : H10Unit) :
    discOptNorm ε V_h hVh u ≤ optNorm ε u := by
  nlinarith [discOptNorm_sq_le_optNorm_sq ε V_h hVh u,
    discOptNorm_nonneg ε V_h hVh u, optNorm_nonneg ε u]

/-- Norm of the discrete Riesz test element `ε u_h + P_h T u_h ∈ V_h` (`L1082–1090`). -/
theorem dirichletSeminorm_discRieszTest (ε : ℝ) {M_h V_h : Submodule ℝ H10Unit}
    (hMV : M_h ≤ V_h) (hVh : IsClosed (V_h : Set H10Unit)) {u_h : H10Unit} (hu_h : u_h ∈ M_h) :
    dirichletSeminorm (ε • u_h + ellipticProj V_h hVh (convectionOpT u_h)) =
      discOptNorm ε V_h hVh u_h := by
  have hsq : dirichletSeminorm (ε • u_h + ellipticProj V_h hVh (convectionOpT u_h)) ^ 2 =
      discOptNorm ε V_h hVh u_h ^ 2 := by
    rw [← dirichletInner_self_eq_sq, dirichletInner_add_left, dirichletInner_add_right,
      dirichletInner_add_right, dirichletInner_smul_left, dirichletInner_smul_right,
      dirichletInner_smul_left, dirichletInner_smul_right,
      dirichletInner_symm u_h (ellipticProj V_h hVh (convectionOpT u_h)),
      dirichletInner_ellipticProj_convectionOpT_self V_h hVh (hMV hu_h),
      dirichletInner_self_eq_sq, dirichletInner_self_eq_sq, discOptNorm_sq, discOptSeminorm_def]
    ring
  nlinarith [dirichletSeminorm_nonneg (ε • u_h + ellipticProj V_h hVh (convectionOpT u_h)),
    discOptNorm_nonneg ε V_h hVh u_h]

/-- Discrete Riesz test pairing `b(ε u_h + P_h T u_h, u_h) = ‖u_h‖_{*,h}²` (`L1082–1090`). -/
theorem cdBilin_discRieszTest_eq (ε : ℝ) {M_h V_h : Submodule ℝ H10Unit}
    (hMV : M_h ≤ V_h) (hVh : IsClosed (V_h : Set H10Unit)) {u_h : H10Unit} (hu_h : u_h ∈ M_h) :
    cdBilin ε (ε • u_h + ellipticProj V_h hVh (convectionOpT u_h)) u_h =
      discOptNorm ε V_h hVh u_h ^ 2 := by
  have hv_mem : ε • u_h + ellipticProj V_h hVh (convectionOpT u_h) ∈ V_h :=
    Submodule.add_mem V_h (Submodule.smul_mem V_h ε (hMV hu_h))
      (ellipticProj_mem V_h hVh (convectionOpT u_h))
  rw [cdBilin_eq_dirichletInner_ellipticProj ε V_h hVh hv_mem u_h, ← dirichletInner_smul_left,
    ← dirichletInner_add_left, dirichletInner_self_eq_sq,
    dirichletSeminorm_discRieszTest ε hMV hVh hu_h]

/-- Sharp discrete boundedness `|b(v_h, u_h)| ≤ |v_h| ‖u_h‖_{*,h}` (`M_h ≤ V_h`). -/
theorem abs_cdBilin_le_discOptNorm (ε : ℝ) {M_h V_h : Submodule ℝ H10Unit}
    (hMV : M_h ≤ V_h) (hVh : IsClosed (V_h : Set H10Unit))
    {v_h : H10Unit} (hv_h : v_h ∈ V_h) {u_h : H10Unit} (hu_h : u_h ∈ M_h) :
    |cdBilin ε v_h u_h| ≤ dirichletSeminorm v_h * discOptNorm ε V_h hVh u_h := by
  rw [cdBilin_eq_dirichletInner_ellipticProj ε V_h hVh hv_h u_h, ← dirichletInner_smul_left,
    ← dirichletInner_add_left, mul_comm, ← dirichletSeminorm_discRieszTest ε hMV hVh hu_h]
  exact abs_dirichletInner_le _ _

/-- **Discrete optimal inf–sup stability with constant `m_h = 1`** (`L1082–1090`). -/
theorem discOptNorm_infsup (ε : ℝ) {M_h V_h : Submodule ℝ H10Unit}
    (hMV : M_h ≤ V_h) (hVh : IsClosed (V_h : Set H10Unit))
    {u_h : H10Unit} (hu_h : u_h ∈ M_h) {C : ℝ} (hC : 0 ≤ C)
    (hbnd : ∀ v_h ∈ V_h, |cdBilin ε v_h u_h| ≤ C * dirichletSeminorm v_h) :
    discOptNorm ε V_h hVh u_h ≤ C := by
  by_cases h0 : discOptNorm ε V_h hVh u_h = 0
  · linarith
  · have hpos : 0 < discOptNorm ε V_h hVh u_h :=
      lt_of_le_of_ne (discOptNorm_nonneg ε V_h hVh u_h) (Ne.symm h0)
    have htest := hbnd (ε • u_h + ellipticProj V_h hVh (convectionOpT u_h))
      (Submodule.add_mem V_h (Submodule.smul_mem V_h ε (hMV hu_h))
        (ellipticProj_mem V_h hVh (convectionOpT u_h)))
    rw [cdBilin_discRieszTest_eq ε hMV hVh hu_h, abs_of_nonneg (sq_nonneg _),
      dirichletSeminorm_discRieszTest ε hMV hVh hu_h] at htest
    nlinarith

/-- **Equivalence of supremum and Riesz formulas for `‖u_h‖_{*,h}`** (`\label{eq:dotn}`,
`\label{eq:COptNorm-h}`, `L1075–1090`). -/
theorem discOptSupNorm_eq_discOptNorm (ε : ℝ) {M_h V_h : Submodule ℝ H10Unit}
    (hMV : M_h ≤ V_h) (hVh : IsClosed (V_h : Set H10Unit)) {u_h : H10Unit} (hu_h : u_h ∈ M_h) :
    discOptSupNorm ε V_h u_h = discOptNorm ε V_h hVh u_h := by
  rw [discOptSupNorm_def]
  have hsub : ∀ v_h : V_h, (v_h : H10Unit) ≠ 0 ↔ v_h ≠ 0 :=
    fun v_h ↦ ⟨fun h h0 ↦ h (by rw [h0]; rfl), fun h h0 ↦ h (Subtype.ext h0)⟩
  simp_rw [hsub]
  refine ciSup_div_eq_of_attained (discOptNorm_nonneg ε V_h hVh u_h) (fun v_h hv_h ↦ ?_) ?_
  · rw [div_le_iff₀ (dirichletSeminorm_pos_iff.2 ((hsub v_h).2 hv_h)), mul_comm]
    exact abs_cdBilin_le_discOptNorm ε hMV hVh v_h.2 hu_h
  · by_cases h0 : discOptNorm ε V_h hVh u_h = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < discOptNorm ε V_h hVh u_h :=
        lt_of_le_of_ne (discOptNorm_nonneg ε V_h hVh u_h) (Ne.symm h0)
      let w : H10Unit := ε • u_h + ellipticProj V_h hVh (convectionOpT u_h)
      have hw_mem : w ∈ V_h := Submodule.add_mem V_h (Submodule.smul_mem V_h ε (hMV hu_h))
        (ellipticProj_mem V_h hVh (convectionOpT u_h))
      have hw_norm : dirichletSeminorm w = discOptNorm ε V_h hVh u_h :=
        dirichletSeminorm_discRieszTest ε hMV hVh hu_h
      refine ⟨⟨w, hw_mem⟩, (hsub ⟨w, hw_mem⟩).1 (dirichletSeminorm_pos_iff.1 (hw_norm ▸ hpos)), ?_⟩
      change |cdBilin ε w u_h| / dirichletSeminorm w = discOptNorm ε V_h hVh u_h
      rw [cdBilin_discRieszTest_eq ε hMV hVh hu_h, abs_of_nonneg (sq_nonneg _), hw_norm, sq,
        mul_div_cancel_right₀ _ hpos.ne']

/-! ### Dirichlet-Norm Error Wrappers and Finite-Dimensional SPLS Solvability -/

private abbrev GradRangeW : Submodule ℝ L2Unit :=
  (⊤ : Submodule ℝ H10Unit).map gradH10L.toLinearMap

private def toGradRangeW : H10Unit →L[ℝ] GradRangeW :=
  gradH10L.codRestrict GradRangeW fun _ ↦ Submodule.mem_map_of_mem trivial

private def ofGradRangeW : GradRangeW →L[ℝ] H10Unit := gradSubspaceInv ⊤

private lemma toGradRangeW_ofGradRangeW (y : GradRangeW) :
    toGradRangeW (ofGradRangeW y) = y := Subtype.ext (gradH10L_gradSubspaceInv ⊤ y)

private lemma ofGradRangeW_toGradRangeW (w : H10Unit) :
    ofGradRangeW (toGradRangeW w) = w := gradH10L_injective (gradH10L_gradSubspaceInv ⊤ _)

private lemma dirichletSeminorm_ofGradRangeW (y : GradRangeW) :
    dirichletSeminorm (ofGradRangeW y) = ‖y‖ := by
  rw [dirichletSeminorm_def, ← gradH10L_apply, ofGradRangeW, gradH10L_gradSubspaceInv ⊤ y,
    Submodule.norm_coe]

private lemma inner_toGradRangeW_eq (w : H10Unit) (y : GradRangeW) :
    ⟪toGradRangeW w, y⟫_ℝ = dirichletInner w (ofGradRangeW y) := by
  change ⟪gradH10L w, y.1⟫_ℝ = _
  rw [ofGradRangeW, ← gradH10L_gradSubspaceInv ⊤ y, gradH10L_apply, gradH10L_apply,
    dirichletInner_def]

private lemma mem_map_toGradRangeW_iff (S : Submodule ℝ H10Unit) (y : GradRangeW) :
    y ∈ S.map toGradRangeW.toLinearMap ↔ ofGradRangeW y ∈ S := by
  refine ⟨?_, fun hy ↦ ⟨ofGradRangeW y, hy, toGradRangeW_ofGradRangeW y⟩⟩
  rintro ⟨w, hw, rfl⟩
  change ofGradRangeW (toGradRangeW w) ∈ S
  rwa [ofGradRangeW_toGradRangeW]

private lemma isClosed_map_toGradRangeW (S : Submodule ℝ H10Unit)
    (hS : IsClosed (S : Set H10Unit)) :
    IsClosed ((S.map toGradRangeW.toLinearMap) : Set GradRangeW) := by
  have heq : ((S.map toGradRangeW.toLinearMap) : Set GradRangeW) =
      ofGradRangeW ⁻¹' (S : Set H10Unit) := Set.ext (mem_map_toGradRangeW_iff S)
  rw [heq]; exact hS.preimage ofGradRangeW.continuous

private lemma nontrivial_map_toGradRangeW (S : Submodule ℝ H10Unit) [Nontrivial S] :
    Nontrivial (S.map toGradRangeW.toLinearMap) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  refine ⟨⟨⟨toGradRangeW x.1, Submodule.mem_map_of_mem x.2⟩, 0, fun h ↦ hx (Subtype.ext ?_)⟩⟩
  simpa [ofGradRangeW_toGradRangeW] using congrArg ofGradRangeW (congrArg Subtype.val h)

private lemma finiteDimensional_map_toGradRangeW (S : Submodule ℝ H10Unit)
    [FiniteDimensional ℝ S] : FiniteDimensional ℝ (S.map toGradRangeW.toLinearMap) :=
  FiniteDimensional.of_surjective (toGradRangeW.toLinearMap.submoduleMap S)
    (fun ⟨y, hy⟩ ↦ by rcases hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)

/-- **`|·|`-normed SPLS error estimate for `cdBilin ε`** (`\label{th:sharpEE}`, `ε > 0`, `M = 1`):
wraps `spls_error_estimate_of_bilin` for `V = H¹₀(0, 1)` under `|·|` and `Q = H¹₀(0, 1)` under
`‖·‖_*`. -/
theorem cdBilin_spls_error_estimate {ε m_h : ℝ} (hε : 0 < ε) (hm_h : 0 < m_h)
    {V_h M_h : Submodule ℝ H10Unit} [Nontrivial M_h]
    (hVh_closed : IsClosed (V_h : Set H10Unit)) (hMh_closed : IsClosed (M_h : Set H10Unit))
    (hinf_h : ∀ u_h ∈ M_h, ∀ C : ℝ, 0 ≤ C →
      (∀ v_h ∈ V_h, |cdBilin ε v_h u_h| ≤ C * dirichletSeminorm v_h) →
      m_h * optNorm ε u_h ≤ C)
    {f : L2Unit} {u : H10Unit} (hu : ∀ v : H10Unit, cdBilin ε v u = rhsFunctional f v)
    {w_h u_h : H10Unit} (hw_mem : w_h ∈ V_h) (hu_mem : u_h ∈ M_h)
    (hw_eq : ∀ v_h ∈ V_h, dirichletInner w_h v_h + cdBilin ε v_h u_h = rhsFunctional f v_h)
    (hu_eq : ∀ q_h ∈ M_h, cdBilin ε w_h q_h = 0) :
    dirichletSeminorm w_h ≤ optNorm ε (u - u_h) ∧
      ∀ q_h ∈ M_h, optNorm ε (u - u_h) ≤ (1 / m_h) * optNorm ε (u - q_h) := by
  have : CompleteSpace GradRangeW := completeSpace_map_gradH10L ⊤ isClosed_univ
  let aV : GradRangeW →L[ℝ] GradRangeW →L[ℝ] ℝ := innerSL ℝ (E := GradRangeW)
  let aQ : GradRangeW →L[ℝ] GradRangeW →L[ℝ] ℝ :=
    (optBilin ε).bilinearComp ofGradRangeW ofGradRangeW
  let bW : GradRangeW →L[ℝ] GradRangeW →L[ℝ] ℝ :=
    (cdBilin ε).bilinearComp ofGradRangeW ofGradRangeW
  let F_W : StrongDual ℝ GradRangeW := (rhsFunctional f).comp ofGradRangeW
  let V_hW : Submodule ℝ GradRangeW := V_h.map toGradRangeW.toLinearMap
  let M_hW : Submodule ℝ GradRangeW := M_h.map toGradRangeW.toLinearMap
  have : Nontrivial M_hW := nontrivial_map_toGradRangeW M_h
  have haV_self (y : GradRangeW) : Real.sqrt (aV y y) = ‖y‖ := by
    change Real.sqrt ⟪y, y⟫_ℝ = ‖y‖; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
  have haQ_self (y : GradRangeW) : Real.sqrt (aQ y y) = optNorm ε (ofGradRangeW y) := rfl
  have hspls := spls_error_estimate_of_bilin (aV := aV) (aQ := aQ) (αV := 1) (αQ := ε ^ 2)
    (M := 1) (m_h := m_h) zero_lt_one (sq_pos_of_pos hε) zero_lt_one hm_h
    (fun x y ↦ real_inner_comm y x)
    (fun x ↦ by change 1 * ‖x‖ ^ 2 ≤ ⟪x, x⟫_ℝ; rw [one_mul, real_inner_self_eq_norm_sq])
    (fun x y ↦ optBilin_symm ε (ofGradRangeW x) (ofGradRangeW y))
    (fun x ↦ by
      change ε ^ 2 * ‖x‖ ^ 2 ≤ optBilin ε (ofGradRangeW x) (ofGradRangeW x)
      rw [optBilin_apply, dirichletInner_self_eq_sq, dirichletInner_self_eq_sq,
        dirichletSeminorm_ofGradRangeW]
      linarith [sq_nonneg (dirichletSeminorm (convectionOpT (ofGradRangeW x)))])
    (b := bW) (fun v q ↦ by
      rw [one_mul, haV_self, haQ_self, ← dirichletSeminorm_ofGradRangeW]
      exact abs_cdBilin_le_optNorm ε _ _)
    (V_h := V_hW) (M_h := M_hW)
    (isClosed_map_toGradRangeW V_h hVh_closed) (isClosed_map_toGradRangeW M_h hMh_closed)
    (fun y_h hy_h C hC hbnd ↦ by
      rw [haQ_self]
      refine hinf_h (ofGradRangeW y_h) ((mem_map_toGradRangeW_iff M_h y_h).1 hy_h) C hC
        fun v_h hv_h ↦ ?_
      have h1 := hbnd (toGradRangeW v_h) (Submodule.mem_map_of_mem hv_h)
      rw [haV_self, ← dirichletSeminorm_ofGradRangeW, ofGradRangeW_toGradRangeW] at h1
      simpa [bW, ofGradRangeW_toGradRangeW] using h1)
    (F := F_W) (u := toGradRangeW u) (fun y ↦ by
      change cdBilin ε (ofGradRangeW y) (ofGradRangeW (toGradRangeW u)) =
        rhsFunctional f (ofGradRangeW y)
      rw [ofGradRangeW_toGradRangeW, hu])
    (w_h := toGradRangeW w_h) (u_h := toGradRangeW u_h)
    (Submodule.mem_map_of_mem hw_mem) (Submodule.mem_map_of_mem hu_mem)
    (fun y_h hy_h ↦ by
      change ⟪toGradRangeW w_h, y_h⟫_ℝ +
          cdBilin ε (ofGradRangeW y_h) (ofGradRangeW (toGradRangeW u_h)) =
        rhsFunctional f (ofGradRangeW y_h)
      rw [inner_toGradRangeW_eq, ofGradRangeW_toGradRangeW]
      exact hw_eq (ofGradRangeW y_h) ((mem_map_toGradRangeW_iff V_h y_h).1 hy_h))
    (fun y_h hy_h ↦ by
      change cdBilin ε (ofGradRangeW (toGradRangeW w_h)) (ofGradRangeW y_h) = 0
      rw [ofGradRangeW_toGradRangeW]
      exact hu_eq (ofGradRangeW y_h) ((mem_map_toGradRangeW_iff M_h y_h).1 hy_h))
  refine ⟨?_, fun q_h hq_h ↦ ?_⟩
  · have h1 := hspls.1
    rw [one_div, inv_one, one_mul, haV_self, ← dirichletSeminorm_ofGradRangeW,
      ofGradRangeW_toGradRangeW, ← map_sub toGradRangeW u u_h, haQ_self,
      ofGradRangeW_toGradRangeW] at h1
    exact h1
  · have h2 := hspls.2 (toGradRangeW q_h) (Submodule.mem_map_of_mem hq_h)
    change Real.sqrt (aQ (toGradRangeW u - toGradRangeW u_h)
        (toGradRangeW u - toGradRangeW u_h)) ≤ (1 / m_h) *
      Real.sqrt (aQ (toGradRangeW u - toGradRangeW q_h)
        (toGradRangeW u - toGradRangeW q_h)) at h2
    rw [← map_sub toGradRangeW u u_h, ← map_sub toGradRangeW u q_h, haQ_self, haQ_self,
      ofGradRangeW_toGradRangeW, ofGradRangeW_toGradRangeW] at h2
    exact h2

/-- **`|·|`-normed Petrov–Galerkin error estimate for `cdBilin ε`** (`\label{th:ap-PG}`,
`\label{eq:Approx-Disc}`): wraps `petrovGalerkin_error_estimate_of_bilin` for any symmetric
coercive discrete trial bilinear form `aQh` on `H¹₀(0, 1)` satisfying `‖q‖_* ≤ c₀ √(aQh q q)`. -/
theorem cdBilin_petrovGalerkin_error_estimate {ε αQh c₀ m_h : ℝ}
    (hαQh : 0 < αQh) (hc₀ : 0 < c₀) (hm_h : 0 < m_h)
    {aQh : H10Unit →L[ℝ] H10Unit →L[ℝ] ℝ}
    (haQh_symm : ∀ x y : H10Unit, aQh x y = aQh y x)
    (haQh_coer : ∀ x : H10Unit, αQh * dirichletSeminorm x ^ 2 ≤ aQh x x)
    (hcmp : ∀ q : H10Unit, optNorm ε q ≤ c₀ * Real.sqrt (aQh q q))
    {V_h M_h : Submodule ℝ H10Unit} [Nontrivial M_h]
    (hVh_closed : IsClosed (V_h : Set H10Unit)) (hMh_closed : IsClosed (M_h : Set H10Unit))
    (hinf_h : ∀ u_h ∈ M_h, ∀ C : ℝ, 0 ≤ C →
      (∀ v_h ∈ V_h, |cdBilin ε v_h u_h| ≤ C * dirichletSeminorm v_h) →
      m_h * Real.sqrt (aQh u_h u_h) ≤ C)
    (hnd_h : ∀ v_h ∈ V_h, (∀ u_h ∈ M_h, cdBilin ε v_h u_h = 0) → v_h = 0)
    {f : L2Unit} {u u_h : H10Unit}
    (hu : ∀ v : H10Unit, cdBilin ε v u = rhsFunctional f v)
    (hu_h : u_h ∈ M_h) (hgal : ∀ v_h ∈ V_h, cdBilin ε v_h u_h = rhsFunctional f v_h) :
    ∀ p_h ∈ M_h,
      Real.sqrt (aQh (u - u_h) (u - u_h)) ≤
        c₀ * (1 / m_h) * Real.sqrt (aQh (u - p_h) (u - p_h)) := by
  have : CompleteSpace GradRangeW := completeSpace_map_gradH10L ⊤ isClosed_univ
  let aV : GradRangeW →L[ℝ] GradRangeW →L[ℝ] ℝ := innerSL ℝ (E := GradRangeW)
  let aQhW : GradRangeW →L[ℝ] GradRangeW →L[ℝ] ℝ :=
    aQh.bilinearComp ofGradRangeW ofGradRangeW
  let bW : GradRangeW →L[ℝ] GradRangeW →L[ℝ] ℝ :=
    (cdBilin ε).bilinearComp ofGradRangeW ofGradRangeW
  let V_hW : Submodule ℝ GradRangeW := V_h.map toGradRangeW.toLinearMap
  let M_hW : Submodule ℝ GradRangeW := M_h.map toGradRangeW.toLinearMap
  have : Nontrivial M_hW := nontrivial_map_toGradRangeW M_h
  have haV_self (y : GradRangeW) : Real.sqrt (aV y y) = ‖y‖ := by
    change Real.sqrt ⟪y, y⟫_ℝ = ‖y‖; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
  have haQh_self (y : GradRangeW) : Real.sqrt (aQhW y y) =
      Real.sqrt (aQh (ofGradRangeW y) (ofGradRangeW y)) := rfl
  have hpg := petrovGalerkin_error_estimate_of_bilin (aV := aV) (aQ := aQhW) (aQh := aQhW)
    (αV := 1) (αQ := αQh) (αQh := αQh) (c₀ := 1) (M := c₀) (m_h := m_h)
    zero_lt_one hαQh hαQh zero_lt_one hc₀ hm_h
    (fun x y ↦ real_inner_comm y x)
    (fun x ↦ by change 1 * ‖x‖ ^ 2 ≤ ⟪x, x⟫_ℝ; rw [one_mul, real_inner_self_eq_norm_sq])
    (fun x y ↦ haQh_symm (ofGradRangeW x) (ofGradRangeW y))
    (fun x ↦ by rw [← dirichletSeminorm_ofGradRangeW]; exact haQh_coer (ofGradRangeW x))
    (fun x y ↦ haQh_symm (ofGradRangeW x) (ofGradRangeW y))
    (fun x ↦ by rw [← dirichletSeminorm_ofGradRangeW]; exact haQh_coer (ofGradRangeW x))
    (fun y ↦ by rw [one_mul])
    (b := bW) (fun v q ↦ by
      rw [haV_self, haQh_self, ← dirichletSeminorm_ofGradRangeW]
      calc |cdBilin ε (ofGradRangeW v) (ofGradRangeW q)|
          ≤ dirichletSeminorm (ofGradRangeW v) * optNorm ε (ofGradRangeW q) :=
            abs_cdBilin_le_optNorm ε _ _
        _ ≤ dirichletSeminorm (ofGradRangeW v) *
              (c₀ * Real.sqrt (aQh (ofGradRangeW q) (ofGradRangeW q))) :=
            mul_le_mul_of_nonneg_left (hcmp (ofGradRangeW q)) (dirichletSeminorm_nonneg _)
        _ = c₀ * dirichletSeminorm (ofGradRangeW v) *
              Real.sqrt (aQh (ofGradRangeW q) (ofGradRangeW q)) := by ring)
    (V_h := V_hW) (M_h := M_hW)
    (isClosed_map_toGradRangeW V_h hVh_closed) (isClosed_map_toGradRangeW M_h hMh_closed)
    (fun y_h hy_h C hC hbnd ↦ by
      rw [haQh_self]
      refine hinf_h (ofGradRangeW y_h) ((mem_map_toGradRangeW_iff M_h y_h).1 hy_h) C hC
        fun v_h hv_h ↦ ?_
      have h1 := hbnd (toGradRangeW v_h) (Submodule.mem_map_of_mem hv_h)
      rw [haV_self, ← dirichletSeminorm_ofGradRangeW, ofGradRangeW_toGradRangeW] at h1
      change |cdBilin ε (ofGradRangeW (toGradRangeW v_h)) (ofGradRangeW y_h)| ≤
        C * dirichletSeminorm v_h at h1
      rwa [ofGradRangeW_toGradRangeW] at h1)
    (fun y_h hy_h hzero ↦ by
      have hv0 : ofGradRangeW y_h = 0 :=
        hnd_h (ofGradRangeW y_h) ((mem_map_toGradRangeW_iff V_h y_h).1 hy_h)
          fun u_h0 hu_h0 ↦ by
            have h0 := hzero (toGradRangeW u_h0) (Submodule.mem_map_of_mem hu_h0)
            change cdBilin ε (ofGradRangeW y_h) (ofGradRangeW (toGradRangeW u_h0)) = 0 at h0
            rwa [ofGradRangeW_toGradRangeW] at h0
      have h1 := congrArg toGradRangeW hv0
      rwa [toGradRangeW_ofGradRangeW, map_zero] at h1)
    (u := toGradRangeW u) (u_h := toGradRangeW u_h) (Submodule.mem_map_of_mem hu_h)
    (fun y_h hy_h ↦ by
      change cdBilin ε (ofGradRangeW y_h) (ofGradRangeW (toGradRangeW u_h)) =
        cdBilin ε (ofGradRangeW y_h) (ofGradRangeW (toGradRangeW u))
      rw [ofGradRangeW_toGradRangeW, ofGradRangeW_toGradRangeW,
        hgal (ofGradRangeW y_h) ((mem_map_toGradRangeW_iff V_h y_h).1 hy_h), hu (ofGradRangeW y_h)])
  intro p_h hp_h
  have hp := hpg (toGradRangeW p_h) (Submodule.mem_map_of_mem hp_h)
  change Real.sqrt (aQhW (toGradRangeW u - toGradRangeW u_h)
      (toGradRangeW u - toGradRangeW u_h)) ≤ 1 * (c₀ / m_h) *
    Real.sqrt (aQhW (toGradRangeW u - toGradRangeW p_h)
      (toGradRangeW u - toGradRangeW p_h)) at hp
  rw [← map_sub toGradRangeW u u_h, ← map_sub toGradRangeW u p_h, haQh_self, haQh_self,
    ofGradRangeW_toGradRangeW, ofGradRangeW_toGradRangeW] at hp
  have hconst : (1 : ℝ) * (c₀ / m_h) = c₀ * (1 / m_h) := by ring
  simpa only [hconst] using hp

private lemma inner_gradRangeW_eq (w v : GradRangeW) :
    ⟪w, v⟫_ℝ = dirichletInner (ofGradRangeW w) (ofGradRangeW v) := by
  rw [Submodule.coe_inner, dirichletInner_def, ← gradH10L_apply, ← gradH10L_apply,
    ofGradRangeW, gradH10L_gradSubspaceInv ⊤ w, gradH10L_gradSubspaceInv ⊤ v]

private lemma existsUnique_cdBilin_gradRangeW (ε : ℝ) (V_h M_h : Submodule ℝ H10Unit)
    [FiniteDimensional ℝ V_h] [FiniteDimensional ℝ M_h]
    (hnondeg : ∀ u_h ∈ M_h, (∀ v_h ∈ V_h, cdBilin ε v_h u_h = 0) → u_h = 0)
    (f : L2Unit) :
    ∃! wu : (V_h.map toGradRangeW.toLinearMap) × (M_h.map toGradRangeW.toLinearMap),
      (∀ v_h : V_h.map toGradRangeW.toLinearMap,
        ⟪wu.1.1, v_h.1⟫_ℝ + cdBilin ε (ofGradRangeW v_h.1) (ofGradRangeW wu.2.1) =
          rhsFunctional f (ofGradRangeW v_h.1)) ∧
      (∀ q_h : M_h.map toGradRangeW.toLinearMap,
        cdBilin ε (ofGradRangeW wu.1.1) (ofGradRangeW q_h.1) = 0) := by
  have : CompleteSpace GradRangeW := completeSpace_map_gradH10L ⊤ isClosed_univ
  let bW : GradRangeW →L[ℝ] GradRangeW →L[ℝ] ℝ :=
    (cdBilin ε).bilinearComp ofGradRangeW ofGradRangeW
  let F_W : StrongDual ℝ GradRangeW := (rhsFunctional f).comp ofGradRangeW
  let V_hW : Submodule ℝ GradRangeW := V_h.map toGradRangeW.toLinearMap
  let M_hW : Submodule ℝ GradRangeW := M_h.map toGradRangeW.toLinearMap
  have : FiniteDimensional ℝ V_hW := finiteDimensional_map_toGradRangeW V_h
  have : FiniteDimensional ℝ M_hW := finiteDimensional_map_toGradRangeW M_h
  have : CompleteSpace V_hW := FiniteDimensional.completeSpace ℝ V_hW
  have : CompleteSpace M_hW := FiniteDimensional.completeSpace ℝ M_hW
  let b_h : V_hW →L[ℝ] M_hW →L[ℝ] ℝ := bW.bilinearComp V_hW.subtypeL M_hW.subtypeL
  have hker : LinearMap.ker (b_h.flip : M_hW →ₗ[ℝ] StrongDual ℝ V_hW) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u_h hu_h
    have hu0 : ofGradRangeW u_h.1 = 0 :=
      hnondeg (ofGradRangeW u_h.1) ((mem_map_toGradRangeW_iff M_h u_h.1).1 u_h.2)
        fun v_h hv_h ↦ by
          have hv_eq := congrArg (fun φ : StrongDual ℝ V_hW ↦
            φ ⟨toGradRangeW v_h, Submodule.mem_map_of_mem hv_h⟩) hu_h
          change cdBilin ε (ofGradRangeW (toGradRangeW v_h)) (ofGradRangeW u_h.1) = 0 at hv_eq
          rwa [ofGradRangeW_toGradRangeW] at hv_eq
    apply Subtype.ext
    simpa [toGradRangeW_ofGradRangeW] using congrArg toGradRangeW hu0
  obtain ⟨m_h, hm_h, hm_le⟩ := antilipschitzWith_iff_exists_mul_le_norm.1
    (let ⟨K, _, hK⟩ := (b_h.flip : M_hW →ₗ[ℝ] StrongDual ℝ V_hW).exists_antilipschitzWith hker
     ⟨K, hK⟩)
  have hbh : b_h.flip.SatisfiesInfSupWith m_h :=
    ContinuousLinearMap.satisfiesInfSupWith_iff.2 ⟨hm_h, hm_le⟩
  exact existsUnique_discreteSPLS hbh F_W

/-- Existence and uniqueness of the discrete SPLS saddle-point solution on finite-dimensional
subspaces `V_h, M_h ≤ H¹₀(0, 1)` whenever `(V_h, M_h)` is `M_h`-nondegenerate for `cdBilin ε`
(`∀ u_h ∈ M_h, (∀ v_h ∈ V_h, cdBilin ε v_h u_h = 0) → u_h = 0`). -/
theorem existsUnique_cdBilin_spls_of_finiteDim (ε : ℝ) (V_h M_h : Submodule ℝ H10Unit)
    [FiniteDimensional ℝ V_h] [FiniteDimensional ℝ M_h]
    (hnondeg : ∀ u_h ∈ M_h, (∀ v_h ∈ V_h, cdBilin ε v_h u_h = 0) → u_h = 0)
    (f : L2Unit) :
    ∃! p : V_h × M_h,
      (∀ v_h : V_h, dirichletInner p.1.1 v_h.1 + cdBilin ε v_h.1 p.2.1 = rhsFunctional f v_h.1) ∧
      (∀ q_h : M_h, cdBilin ε p.1.1 q_h.1 = 0) := by
  obtain ⟨wu, hwu, hwu_uniq⟩ := existsUnique_cdBilin_gradRangeW ε V_h M_h hnondeg f
  let w₀ : V_h := ⟨ofGradRangeW wu.1.1, (mem_map_toGradRangeW_iff V_h wu.1.1).1 wu.1.2⟩
  let u₀ : M_h := ⟨ofGradRangeW wu.2.1, (mem_map_toGradRangeW_iff M_h wu.2.1).1 wu.2.2⟩
  refine ⟨(w₀, u₀), ⟨fun v_h ↦ ?_, fun q_h ↦ ?_⟩, fun p' hp' ↦ ?_⟩
  · have h1 := hwu.1 ⟨toGradRangeW v_h.1, Submodule.mem_map_of_mem v_h.2⟩
    have hinner1 : dirichletInner w₀.1 v_h.1 = ⟪wu.1.1, toGradRangeW v_h.1⟫_ℝ :=
      ((inner_gradRangeW_eq wu.1.1 (toGradRangeW v_h.1)).trans
        (congrArg (dirichletInner w₀.1) (ofGradRangeW_toGradRangeW v_h.1))).symm
    have hbilin1 : cdBilin ε v_h.1 u₀.1 = cdBilin ε (ofGradRangeW (toGradRangeW v_h.1)) u₀.1 :=
      (congrArg (fun z ↦ cdBilin ε z u₀.1) (ofGradRangeW_toGradRangeW v_h.1)).symm
    have hrhs1 : rhsFunctional f (ofGradRangeW (toGradRangeW v_h.1)) = rhsFunctional f v_h.1 :=
      congrArg (rhsFunctional f) (ofGradRangeW_toGradRangeW v_h.1)
    exact ((congrArg₂ (· + ·) hinner1 hbilin1).trans h1).trans hrhs1
  · have h2 := hwu.2 ⟨toGradRangeW q_h.1, Submodule.mem_map_of_mem q_h.2⟩
    exact (congrArg (cdBilin ε w₀.1) (ofGradRangeW_toGradRangeW q_h.1)).symm.trans h2
  · let p1W : V_h.map toGradRangeW.toLinearMap :=
      ⟨toGradRangeW p'.1.1, Submodule.mem_map_of_mem p'.1.2⟩
    let p2W : M_h.map toGradRangeW.toLinearMap :=
      ⟨toGradRangeW p'.2.1, Submodule.mem_map_of_mem p'.2.2⟩
    have hp1 : ∀ v_hW : V_h.map toGradRangeW.toLinearMap,
        ⟪p1W.1, v_hW.1⟫_ℝ + cdBilin ε (ofGradRangeW v_hW.1) (ofGradRangeW p2W.1) =
          rhsFunctional f (ofGradRangeW v_hW.1) := fun v_hW ↦ by
      have hinner_sub : ⟪p1W.1, v_hW.1⟫_ℝ = dirichletInner p'.1.1 (ofGradRangeW v_hW.1) :=
        (inner_gradRangeW_eq p1W.1 v_hW.1).trans
          (congrArg (fun z ↦ dirichletInner z (ofGradRangeW v_hW.1))
            (ofGradRangeW_toGradRangeW p'.1.1))
      have hbilin_sub : cdBilin ε (ofGradRangeW v_hW.1) (ofGradRangeW p2W.1) =
          cdBilin ε (ofGradRangeW v_hW.1) p'.2.1 :=
        congrArg (cdBilin ε (ofGradRangeW v_hW.1)) (ofGradRangeW_toGradRangeW p'.2.1)
      have hv_mem : ofGradRangeW v_hW.1 ∈ V_h := (mem_map_toGradRangeW_iff V_h v_hW.1).1 v_hW.2
      exact (congrArg₂ (· + ·) hinner_sub hbilin_sub).trans
        (hp'.1 ⟨ofGradRangeW v_hW.1, hv_mem⟩)
    have hp2 : ∀ q_hW : M_h.map toGradRangeW.toLinearMap,
        cdBilin ε (ofGradRangeW p1W.1) (ofGradRangeW q_hW.1) = 0 := fun q_hW ↦ by
      have hq_mem : ofGradRangeW q_hW.1 ∈ M_h := (mem_map_toGradRangeW_iff M_h q_hW.1).1 q_hW.2
      exact (congrArg (fun z ↦ cdBilin ε z (ofGradRangeW q_hW.1))
        (ofGradRangeW_toGradRangeW p'.1.1)).trans (hp'.2 ⟨ofGradRangeW q_hW.1, hq_mem⟩)
    have hpeq := hwu_uniq (p1W, p2W) ⟨hp1, hp2⟩
    have h1 : toGradRangeW p'.1.1 = wu.1.1 := congrArg (fun x ↦ x.1.1) hpeq
    have h2 : toGradRangeW p'.2.1 = wu.2.1 := congrArg (fun x ↦ x.2.1) hpeq
    exact Prod.ext
      (Subtype.ext ((ofGradRangeW_toGradRangeW p'.1.1).symm.trans (congrArg ofGradRangeW h1)))
      (Subtype.ext ((ofGradRangeW_toGradRangeW p'.2.1).symm.trans (congrArg ofGradRangeW h2)))

end Papers.arxiv_2402_03314

end
