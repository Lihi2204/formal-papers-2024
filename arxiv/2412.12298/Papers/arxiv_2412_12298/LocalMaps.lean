module

/- Source paper attribution (adapted work):
Adapted from Kateryna Nechyporenko, Peter Ashwin, and Krasimira Tsaneva-Atanasova,
"A Novel Route to Oscillations via non-central SNICeroclinic Bifurcation: Unfolding the
Separatrix Loop Between a Saddle-Node and a Saddle", arXiv:2412.12298
(https://arxiv.org/abs/2412.12298; SIAM J. Appl. Dyn. Syst., DOI: 10.1137/24m1719438).
Copyright © 2024–2026 Kateryna Nechyporenko, Peter Ashwin, and Krasimira Tsaneva-Atanasova.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
This Lean 4 formalization is an AI-generated adapted work, provided without warranties
(see Section 5 of CC BY 4.0), and does not imply endorsement by the original authors. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2412_12298.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Local Normal Forms and Shil'nikov Transition Maps `T₁₂` and `T₃₄`

Exact ODE integration, boundary-value transition maps, analytic/Lipschitz estimates, and
central vs. non-central trajectory separation for the planar saddle-node normal form (Section 3.3)
and the linearized hyperbolic saddle normal form (Section 3.4) in Nechyporenko, Ashwin, and
Tsaneva-Atanasova, *A Novel Route to Oscillations via non-central SNICeroclinic Bifurcation:
Unfolding the Separatrix Loop Between a Saddle-Node and a Saddle* (arXiv:2412.12298).

## Main declarations

- **Section 3.3 (`T₁₂` around `pq₁`)**: `snNormalFormField`, `contDiff_snNormalFormField`,
  `u1Box`, `sigma1`, `sigma2`, `snNormalFormField_eq_zero_iff`,
  `snNormalFormField_zero_isPlanarSaddleNode`, `snNormalFormField_pos_isPlanarHyperbolicSaddle`,
  `tau12Neg`, `t12Neg`, `tau12Pos`, `t12Pos`, `tau12Zero`, `t12Zero`, `t12`,
  `snNormalForm_neg_hits_sigma2`, `snNormalForm_pos_hits_sigma2`,
  `snNormalForm_pos_stableManifold`, `snNormalForm_zero_hits_sigma2`,
  `snNormalForm_zero_nonCentral_orbit`, `snNormalForm_zero_not_nonCentral_left_orbit`,
  `t12_nonneg`, `t12_pos`, `t12_lt_delta`, `t12_strictMonoOn`, `t12_continuousOn`,
  `t12_zero_at_zero`, `t12_pos_at_sqrt`, `lipschitzOnWith_t12_zero`,
  `lipschitzOnWith_t12_neg`, `lipschitzOnWith_t12_pos`, `lipschitzOnWith_t12_pos_Icc_of_gt`,
  `t12Pos_unscaled_erratum_counterexample`.
- **Section 3.4 (`T₃₄` around `p₂`)**: `saddleNormalFormField`,
  `contDiff_saddleNormalFormField`, `u2Box`, `sigma3`, `sigma4`,
  `saddleNormalFormField_isPlanarHyperbolicSaddle`, `tau34`, `t34`,
  `saddleNormalForm_neg_hits_sigma4`, `saddleNormalForm_zero_stable`,
  `saddleNormalForm_pos_exits_right`, `t34_zero`, `t34_mem_Ioo`, `t34_strictMonoOn`,
  `t34_continuousOn`, `t34_hasDerivAt_of_neg`, `t34_hasDerivWithinAt_zero_of_typeI`,
  `exists_eta_lipschitzOnWith_t34`, `t34_eq_self_of_abs_eq`,
  `t34_slope_tendsto_atTop_of_abs_lt`, `not_lamS_gt_lamU_of_isPlanarHyperbolicSaddle`.

## Source correspondence

Corresponds to `main-rev.tex`:
- Section 3.3 (`\label{T4x}`–`\label{T4y13}`): `snNormalFormField`, `u1Box`, `sigma1`, `sigma2`,
  `tau12Neg`, `t12Neg`, `tau12Pos`, `t12Pos`, `tau12Zero`, `t12Zero`, `t12`, exact orbit
  integrations, and Lipschitz regularity.
- Section 3.4 (`\label{xT2}`–`\label{tauT2}`): `saddleNormalFormField`, `u2Box`, `sigma3`,
  `sigma4`, `tau34`, `t34`, exact orbit integrations, and Figure 5 slope regimes.

## Formalization notes

- Section 3.3, unnumbered equation for `T₁₂` when `μ₁ > 0`: the factor `ρ` is omitted in the
  exponent, giving `δ * exp (tau12Pos μ₁ δ x)` which can exceed `δ` when `ρ < 0`; formalized in
  `t12Pos_unscaled_erratum_counterexample` and repaired in `t12Pos`.
- Section 3.4, final sentence of Section 3.4: writes `λ_s > λ_u` instead of `|λ_s| > |λ_u|`,
  which contradicts `λ_s < 0 < λ_u`; formalized in `not_lamS_gt_lamU_of_isPlanarHyperbolicSaddle`.
-/

@[expose] public section

namespace Papers.arxiv_2412_12298

open Filter Function Metric Set Topology
open scoped Asymptotics InnerProductSpace NNReal Real

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

section Helpers

private noncomputable def coordCLM (i : Fin 2) : E₂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma coordCLM_apply (i : Fin 2) (v : E₂) : coordCLM i v = v i := rfl

private lemma hasDerivAt_vec2 {g₁ g₂ : ℝ → ℝ} {g₁' g₂' t : ℝ}
    (hg₁ : HasDerivAt g₁ g₁' t) (hg₂ : HasDerivAt g₂ g₂' t) :
    HasDerivAt (fun s ↦ vec2 (g₁ s) (g₂ s)) (vec2 g₁' g₂') t := by
  have hfn : (fun s ↦ vec2 (g₁ s) (g₂ s)) =
      (fun s ↦ g₁ s • vec2 1 0) + (fun s ↦ g₂ s • vec2 0 1) := by
    ext s i; fin_cases i <;> simp
  rw [hfn]; simpa using (hg₁.smul_const (vec2 1 0)).add (hg₂.smul_const (vec2 0 1))

private lemma hasDerivAt_const_mul_exp (c r t : ℝ) :
    HasDerivAt (fun s ↦ c * Real.exp (r * s)) (r * (c * Real.exp (r * t))) t :=
  ((((hasDerivAt_id' t).const_mul r).exp).const_mul c).congr_deriv (by ring)

private lemma hasDerivAt_recip_orbit {x₀ t : ℝ} (hden : 1 - x₀ * t ≠ 0) :
    HasDerivAt (fun s ↦ x₀ / (1 - x₀ * s)) ((x₀ / (1 - x₀ * t)) ^ 2) t := by
  have hlin : HasDerivAt (fun s ↦ 1 - x₀ * s) (-x₀) t :=
    (((hasDerivAt_id' t).const_mul x₀).const_sub (1 : ℝ)).congr_deriv (by ring)
  convert (hasDerivAt_const t x₀).fun_div hlin hden using 1
  field_simp [hden]; ring

private lemma abs_const_mul_exp_le {c r t : ℝ} (hc : 0 ≤ c) (hr : r ≤ 0) (ht : 0 ≤ t) :
    |c * Real.exp (r * t)| ≤ c := by
  rw [abs_mul, abs_of_nonneg hc, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hr ht))

private lemma abs_const_mul_exp_lt {c r t : ℝ} (hc : 0 < c) (hr : r < 0) (ht : 0 < t) :
    |c * Real.exp (r * t)| < c := by
  rw [abs_mul, abs_of_pos hc, abs_of_pos (Real.exp_pos _)]
  exact (mul_lt_iff_lt_one_right hc).mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hr ht))

private lemma tendsto_const_mul_exp_atTop (c : ℝ) {r : ℝ} (hr : r < 0) :
    Tendsto (fun t : ℝ ↦ c * Real.exp (r * t)) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr)).const_mul c

private lemma tendsto_vec2_const_fst_exp {x c r : ℝ} (hr : r < 0) :
    Tendsto (fun t : ℝ ↦ vec2 x (c * Real.exp (r * t))) atTop (𝓝 (vec2 x 0)) := by
  have hcont : Continuous (fun y : ℝ ↦ vec2 x y) := by
    have hfn : (fun y : ℝ ↦ vec2 x y) = fun y ↦ vec2 x 0 + y • vec2 0 1 := by
      ext y i; fin_cases i <;> simp
    rw [hfn]; exact continuous_const.add (continuous_id.smul continuous_const)
  simpa [Function.comp_def] using (hcont.tendsto 0).comp (tendsto_const_mul_exp_atTop c hr)

private lemma continuous_piecewise_zero_left {f : ℝ → ℝ} {a : ℝ}
    (hleft : ∀ x ≤ a, f x = 0) (hright_cont : ∀ x > a, ContinuousAt f x)
    (htend : Tendsto f (𝓝[>] a) (𝓝 0)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x a with hx | rfl | hx
  · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ (hleft y (le_of_lt hy)).symm)
  · have hl : ContinuousWithinAt f (Iic x) x :=
      (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (Iic x) x).congr
        (fun y hy ↦ hleft y hy) (hleft x le_rfl)
    have hr : ContinuousWithinAt f (Ioi x) x := by
      simpa [ContinuousWithinAt, hleft x le_rfl] using htend
    rw [← continuousWithinAt_univ, ← Iic_union_Ioi (a := x)]
    exact hl.union hr
  · exact hright_cont x hx

private lemma lipschitzOnWith_of_hasDerivAt_Icc {f f' : ℝ → ℝ} {a b : ℝ} {L : ℝ≥0}
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Ioo a b, |f' x| ≤ (L : ℝ)) : LipschitzOnWith L f (Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  have hle : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → x < y →
      dist (f x) (f y) ≤ (L : ℝ) * dist x y := by
    intro x y hx hy hxy
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy
      (hcont.mono (Icc_subset_Icc hx.1 hy.2))
      (fun z hz ↦ hderiv z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩)
    have hc_in : c ∈ Ioo a b := ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
    have hdiv : |f y - f x| = |f' c| * |y - x| := by
      rw [hslope, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hxy.ne'))]
    rw [dist_comm (f x) (f y), dist_comm x y, Real.dist_eq, Real.dist_eq, hdiv]
    exact mul_le_mul_of_nonneg_right (hbound c hc_in) (abs_nonneg _)
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hle hx hy hxy
  · simp
  · rw [dist_comm (f x) (f y), dist_comm x y]; exact hle hy hx hyx

private lemma norm_vec2_zero (y : ℝ) : ‖vec2 0 y‖ = |y| := by
  have h1 : ‖vec2 0 1‖ = (1 : ℝ) := by
    rw [vec2_def, PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_two]
  rw [show vec2 0 y = y • vec2 0 1 by simp, norm_smul, Real.norm_eq_abs, h1, mul_one]

end Helpers

/-! ### Section 3.3: Saddle-node normal form and local map `T₁₂` -/
section SaddleNodeNormalForm

/-- Planar saddle-node normal form vector field `(x, y) ↦ (x² - μ₁, ρ y)`. -/
noncomputable def snNormalFormField (μ₁ ρ : ℝ) (v : E₂) : E₂ :=
  vec2 ((v 0) ^ 2 - μ₁) (ρ * v 1)

lemma snNormalFormField_def (μ₁ ρ : ℝ) (v : E₂) :
    snNormalFormField μ₁ ρ v = vec2 ((v 0) ^ 2 - μ₁) (ρ * v 1) := rfl

@[simp] theorem snNormalFormField_apply_zero (μ₁ ρ : ℝ) (v : E₂) :
    snNormalFormField μ₁ ρ v 0 = (v 0) ^ 2 - μ₁ := by simp [snNormalFormField_def]

@[simp] theorem snNormalFormField_apply_one (μ₁ ρ : ℝ) (v : E₂) :
    snNormalFormField μ₁ ρ v 1 = ρ * v 1 := by simp [snNormalFormField_def]

/-- `snNormalFormField μ₁ ρ` is `ContDiff` of arbitrary order `n`. -/
theorem contDiff_snNormalFormField (μ₁ ρ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (snNormalFormField μ₁ ρ) := by
  have hfn : snNormalFormField μ₁ ρ =
      fun v ↦ vec2 ((coordCLM 0 v) ^ 2 - μ₁) (ρ * coordCLM 1 v) := by
    ext v i; fin_cases i <;> simp [snNormalFormField_def, coordCLM_apply]
  rw [hfn]
  exact contDiff_vec2 (((coordCLM 0).contDiff.pow 2).sub contDiff_const)
    (contDiff_const.mul (coordCLM 1).contDiff)

private lemma hasFDerivAt_snNormalFormField (μ₁ ρ : ℝ) (v : E₂) :
    HasFDerivAt (snNormalFormField μ₁ ρ) (mat2x2CLM (2 * v 0) 0 0 ρ) v := by
  have hc0 : HasFDerivAt (fun u : E₂ ↦ (u 0) ^ 2 - μ₁) ((2 * v 0) • coordCLM 0) v := by
    simpa [coordCLM_apply, pow_one, mul_comm] using
      (((coordCLM 0).hasFDerivAt (x := v)).pow 2).sub_const μ₁
  have hc1 : HasFDerivAt (fun u : E₂ ↦ ρ * u 1) (ρ • coordCLM 1) v := by
    simpa [coordCLM_apply] using ((coordCLM 1).hasFDerivAt (x := v)).const_mul ρ
  have hsum := (hc0.smul_const (vec2 1 0)).add (hc1.smul_const (vec2 0 1))
  have hfun : ((fun u : E₂ ↦ ((u 0) ^ 2 - μ₁) • vec2 1 0) +
      fun u : E₂ ↦ (ρ * u 1) • vec2 0 1) = snNormalFormField μ₁ ρ := by
    ext u i; fin_cases i <;> simp [snNormalFormField_def]
  have hclm : (((2 * v 0) • coordCLM 0).smulRight (vec2 1 0) +
      (ρ • coordCLM 1).smulRight (vec2 0 1)) = mat2x2CLM (2 * v 0) 0 0 ρ := by
    ext u i; fin_cases i <;> simp [coordCLM_apply, mat2x2CLM_apply]
  rwa [hfun, hclm] at hsum

/-- Local box neighborhood `U₁ := {(x, y) | |x| ≤ δ ∧ |y| ≤ δ}` around `pq₁`. -/
def u1Box (δ : ℝ) : Set E₂ := {v | |v 0| ≤ δ ∧ |v 1| ≤ δ}
lemma u1Box_def (δ : ℝ) : u1Box δ = {v : E₂ | |v 0| ≤ δ ∧ |v 1| ≤ δ} := rfl
@[simp] theorem mem_u1Box_iff {δ : ℝ} {v : E₂} : v ∈ u1Box δ ↔ |v 0| ≤ δ ∧ |v 1| ≤ δ := Iff.rfl

/-- Incoming cross-section `Σ₁ := {(x, y) | |x| < δ ∧ y = δ}` at the saddle-node box. -/
def sigma1 (δ : ℝ) : Set E₂ := {v | |v 0| < δ ∧ v 1 = δ}
lemma sigma1_def (δ : ℝ) : sigma1 δ = {v : E₂ | |v 0| < δ ∧ v 1 = δ} := rfl
@[simp] theorem mem_sigma1_iff {δ : ℝ} {v : E₂} : v ∈ sigma1 δ ↔ |v 0| < δ ∧ v 1 = δ := Iff.rfl

/-- Outgoing cross-section `Σ₂ := {(x, y) | |y| < δ ∧ x = δ}` at the saddle-node box. -/
def sigma2 (δ : ℝ) : Set E₂ := {v | |v 1| < δ ∧ v 0 = δ}
lemma sigma2_def (δ : ℝ) : sigma2 δ = {v : E₂ | |v 1| < δ ∧ v 0 = δ} := rfl
@[simp] theorem mem_sigma2_iff {δ : ℝ} {v : E₂} : v ∈ sigma2 δ ↔ |v 1| < δ ∧ v 0 = δ := Iff.rfl

/-- Classification of equilibria of `snNormalFormField μ₁ ρ` for `ρ ≠ 0`: empty when `μ₁ < 0`,
`{vec2 0 0}` when `μ₁ = 0`, and `{vec2 (√μ₁) 0, vec2 (-√μ₁) 0}` when `0 < μ₁`. -/
theorem snNormalFormField_eq_zero_iff {μ₁ ρ : ℝ} (hρ : ρ ≠ 0) (v : E₂) :
    snNormalFormField μ₁ ρ v = 0 ↔
      (μ₁ = 0 ∧ v = vec2 0 0) ∨
      (0 < μ₁ ∧ (v = vec2 (Real.sqrt μ₁) 0 ∨ v = vec2 (-Real.sqrt μ₁) 0)) := by
  constructor
  · intro hv
    have hv0 : (v 0) ^ 2 = μ₁ := sub_eq_zero.mp (by simpa using congrArg (fun w : E₂ ↦ w 0) hv)
    have hy : v 1 = 0 :=
      (mul_eq_zero.mp (by simpa using congrArg (fun w : E₂ ↦ w 1) hv)).resolve_left hρ
    rcases lt_trichotomy μ₁ 0 with hneg | rfl | hpos
    · exfalso; linarith [sq_nonneg (v 0)]
    · left; exact ⟨rfl, by rw [← vec2_eta v, sq_eq_zero_iff.mp hv0, hy]⟩
    · right; refine ⟨hpos, ?_⟩
      have hsq : (v 0) ^ 2 = (Real.sqrt μ₁) ^ 2 := by rw [hv0, Real.sq_sqrt hpos.le]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hx | hx
      · left; rw [← vec2_eta v, hx, hy]
      · right; rw [← vec2_eta v, hx, hy]
  · rintro (⟨rfl, rfl⟩ | ⟨hpos, rfl | rfl⟩)
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp [Real.sq_sqrt hpos.le]
    · ext i; fin_cases i <;> simp [Real.sq_sqrt hpos.le]

/-- When `μ₁ < 0`, `snNormalFormField μ₁ ρ` has no equilibria. -/
theorem snNormalFormField_zeroSet_of_neg {μ₁ ρ : ℝ} (hμ : μ₁ < 0) :
    {v : E₂ | snNormalFormField μ₁ ρ v = 0} = ∅ := by
  ext v; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hv; linarith [sq_nonneg (v 0), show (v 0) ^ 2 - μ₁ = 0 by
    simpa using congrArg (fun w : E₂ ↦ w 0) hv]

/-- At `μ₁ = 0` and `ρ ≠ 0`, `vec2 0 0` is a planar generic saddle-node (`H1`) with
non-central eigenvalue `ρ` (`v₀ = w₀ = vec2 1 0`, quadratic center pairing `= 2 ≠ 0`). -/
theorem snNormalFormField_zero_isPlanarSaddleNode {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsPlanarSaddleNode (snNormalFormField 0 ρ) (vec2 0 0) ρ := by
  have hderiv : HasFDerivAt (snNormalFormField 0 ρ) (mat2x2CLM 0 0 0 ρ) (vec2 0 0) := by
    simpa using hasFDerivAt_snNormalFormField 0 ρ (vec2 0 0)
  have h0 : snNormalFormField 0 ρ (vec2 0 0) = 0 := by ext i; fin_cases i <;> simp
  have hne : vec2 1 0 ≠ 0 := fun h ↦ by
    have := congrArg (fun v : E₂ ↦ v 0) h; simp at this
  have hquad : HasNonzeroQuadraticCenter (snNormalFormField 0 ρ) (vec2 0 0) := by
    rw [hasNonzeroQuadraticCenter_iff]
    refine ⟨vec2 1 0, vec2 1 0, hne, hne, ?_, ?_, ?_⟩
    · rw [hderiv.fderiv, mat2x2CLM_apply]; simp
    · rw [hderiv.fderiv]; apply ext_inner_right ℝ; intro u
      rw [ContinuousLinearMap.adjoint_inner_left, mat2x2CLM_apply, inner_zero_left,
        EuclideanSpace.inner_eq_star_dotProduct]; simp
    · have hfn : (fun x : E₂ ↦ fderiv ℝ (snNormalFormField 0 ρ) x (vec2 1 0)) =
          mat2x2CLM 2 0 0 0 := by
        ext x i; rw [(hasFDerivAt_snNormalFormField 0 ρ x).fderiv, mat2x2CLM_apply, mat2x2CLM_apply]
        fin_cases i <;> simp
      rw [hfn, (mat2x2CLM 2 0 0 0).hasFDerivAt.fderiv, mat2x2CLM_apply,
        EuclideanSpace.inner_eq_star_dotProduct]; simp
  simpa using isPlanarSaddleNode_of_mat2x2 h0 hderiv (by ring) (by simpa using hρ)
    (contDiff_snNormalFormField 0 ρ 2).contDiffAt hquad

/-- For `0 < μ₁`, `ρ < 0`, and `2 * √μ₁ ≠ -ρ`, `(√μ₁, 0)` is a planar hyperbolic saddle (`H2`)
of `snNormalFormField μ₁ ρ` with eigenvalues `ρ` and `2 * √μ₁`. -/
theorem snNormalFormField_pos_isPlanarHyperbolicSaddle {μ₁ ρ : ℝ}
    (hμ : 0 < μ₁) (hρ : ρ < 0) (hne : 2 * Real.sqrt μ₁ ≠ -ρ) :
    IsPlanarHyperbolicSaddle (snNormalFormField μ₁ ρ) (vec2 (Real.sqrt μ₁) 0) ρ
      (2 * Real.sqrt μ₁) := by
  have hp : snNormalFormField μ₁ ρ (vec2 (Real.sqrt μ₁) 0) = 0 := by
    ext i; fin_cases i <;> simp [Real.sq_sqrt hμ.le]
  have hderiv : HasFDerivAt (snNormalFormField μ₁ ρ)
      (mat2x2CLM (2 * Real.sqrt μ₁) 0 0 ρ) (vec2 (Real.sqrt μ₁) 0) := by
    simpa using hasFDerivAt_snNormalFormField μ₁ ρ (vec2 (Real.sqrt μ₁) 0)
  rw [isPlanarHyperbolicSaddle_iff]
  refine ⟨hp, (contDiff_snNormalFormField μ₁ ρ 1).contDiffAt, hρ,
    mul_pos two_pos (Real.sqrt_pos.mpr hμ), ?_, ?_⟩
  · rw [abs_of_neg hρ, abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr hμ))]; exact Ne.symm hne
  · rw [charpoly_eq_of_hasFDerivAt_mat2x2 hderiv]; simp only [map_add, map_mul, mul_zero, sub_zero]
    ring

/-- Transition time `τ₁₂` from `(x, δ) ∈ Σ₁` to `Σ₂` for `μ₁ < 0`. -/
noncomputable def tau12Neg (μ₁ δ x : ℝ) : ℝ :=
  (Real.sqrt (-μ₁))⁻¹ *
    (Real.arctan (δ / Real.sqrt (-μ₁)) - Real.arctan (x / Real.sqrt (-μ₁)))
lemma tau12Neg_def (μ₁ δ x : ℝ) : tau12Neg μ₁ δ x = (Real.sqrt (-μ₁))⁻¹ *
    (Real.arctan (δ / Real.sqrt (-μ₁)) - Real.arctan (x / Real.sqrt (-μ₁))) := rfl

/-- Local transition map `T₁₂` from `Σ₁` to `Σ₂` for `μ₁ < 0`. -/
noncomputable def t12Neg (μ₁ ρ δ x : ℝ) : ℝ := δ * Real.exp (ρ * tau12Neg μ₁ δ x)
lemma t12Neg_def (μ₁ ρ δ x : ℝ) : t12Neg μ₁ ρ δ x = δ * Real.exp (ρ * tau12Neg μ₁ δ x) := rfl

/-- Transition time `τ₁₂` from `(x, δ) ∈ Σ₁` to `Σ₂` for `μ₁ > 0`. -/
noncomputable def tau12Pos (μ₁ δ x : ℝ) : ℝ :=
  (2 * Real.sqrt μ₁)⁻¹ *
    (Real.log ((δ - Real.sqrt μ₁) / (δ + Real.sqrt μ₁)) -
      Real.log ((x - Real.sqrt μ₁) / (x + Real.sqrt μ₁)))
lemma tau12Pos_def (μ₁ δ x : ℝ) : tau12Pos μ₁ δ x = (2 * Real.sqrt μ₁)⁻¹ *
    (Real.log ((δ - Real.sqrt μ₁) / (δ + Real.sqrt μ₁)) -
      Real.log ((x - Real.sqrt μ₁) / (x + Real.sqrt μ₁))) := rfl

/-- Local transition map `T₁₂` from `Σ₁` to `Σ₂` for `μ₁ > 0` (including the factor `ρ`). -/
noncomputable def t12Pos (μ₁ ρ δ x : ℝ) : ℝ := δ * Real.exp (ρ * tau12Pos μ₁ δ x)
lemma t12Pos_def (μ₁ ρ δ x : ℝ) : t12Pos μ₁ ρ δ x = δ * Real.exp (ρ * tau12Pos μ₁ δ x) := rfl

/-- Transition time `τ₁₂` from `(x, δ) ∈ Σ₁` to `Σ₂` for `μ₁ = 0`. -/
noncomputable def tau12Zero (δ x : ℝ) : ℝ := x⁻¹ - δ⁻¹
lemma tau12Zero_def (δ x : ℝ) : tau12Zero δ x = x⁻¹ - δ⁻¹ := rfl

/-- Local transition map `T₁₂` from `Σ₁` to `Σ₂` for `μ₁ = 0`, extended by `0` on `x ≤ 0`. -/
noncomputable def t12Zero (ρ δ x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else δ * Real.exp (ρ * (x⁻¹ - δ⁻¹))
lemma t12Zero_def (ρ δ x : ℝ) :
    t12Zero ρ δ x = if x ≤ 0 then 0 else δ * Real.exp (ρ * (x⁻¹ - δ⁻¹)) := rfl

/-- Unified local map `T₁₂(μ₁, ρ, δ, x)` across `μ₁ < 0`, `μ₁ = 0`, and `μ₁ > 0`. -/
noncomputable def t12 (μ₁ ρ δ x : ℝ) : ℝ :=
  if μ₁ < 0 then t12Neg μ₁ ρ δ x
  else if μ₁ = 0 then t12Zero ρ δ x
  else if x ≤ Real.sqrt μ₁ then 0 else t12Pos μ₁ ρ δ x
lemma t12_def (μ₁ ρ δ x : ℝ) : t12 μ₁ ρ δ x =
    if μ₁ < 0 then t12Neg μ₁ ρ δ x
    else if μ₁ = 0 then t12Zero ρ δ x
    else if x ≤ Real.sqrt μ₁ then 0 else t12Pos μ₁ ρ δ x := rfl

@[simp] theorem t12_of_neg {μ₁ ρ δ x : ℝ} (hμ : μ₁ < 0) :
    t12 μ₁ ρ δ x = t12Neg μ₁ ρ δ x := by rw [t12_def]; simp only [hμ, ↓reduceIte]

@[simp] theorem t12_of_zero (ρ δ x : ℝ) : t12 0 ρ δ x = t12Zero ρ δ x := by
  rw [t12_def]; simp

@[simp] theorem t12_of_pos {μ₁ ρ δ x : ℝ} (hμ : 0 < μ₁) :
    t12 μ₁ ρ δ x = if x ≤ Real.sqrt μ₁ then 0 else t12Pos μ₁ ρ δ x := by
  rw [t12_def]; simp only [not_lt_of_gt hμ, ↓reduceIte, hμ.ne']

theorem t12_of_pos_of_le {μ₁ ρ δ x : ℝ} (hμ : 0 < μ₁) (hx : x ≤ Real.sqrt μ₁) :
    t12 μ₁ ρ δ x = 0 := by rw [t12_of_pos hμ]; simp only [hx, ↓reduceIte]

theorem t12_of_pos_of_gt {μ₁ ρ δ x : ℝ} (hμ : 0 < μ₁) (hx : Real.sqrt μ₁ < x) :
    t12 μ₁ ρ δ x = t12Pos μ₁ ρ δ x := by rw [t12_of_pos hμ]; simp only [not_le_of_gt hx, ↓reduceIte]

/-! #### Exact ODE trajectories for `snNormalFormField` -/

/-- Exact trajectory integration for `μ₁ < 0`: starting at `(x₀, δ) ∈ Σ₁` with `|x₀| < δ`, the
explicit `tan`/`exp` curve solves `snNormalFormField μ₁ ρ`, stays in `u1Box δ`, and hits
`(δ, t12Neg μ₁ ρ δ x₀) ∈ Σ₂` at `τ = tau12Neg μ₁ δ x₀ > 0`. -/
theorem snNormalForm_neg_hits_sigma2 {μ₁ ρ δ x₀ : ℝ}
    (hμ : μ₁ < 0) (hρ : ρ < 0) (hδ : 0 < δ) (hx₀ : |x₀| < δ) :
    let τ := tau12Neg μ₁ δ x₀
    let a := Real.sqrt (-μ₁)
    let γ : ℝ → E₂ := fun t ↦
      vec2 (a * Real.tan (Real.arctan (x₀ / a) + a * t)) (δ * Real.exp (ρ * t))
    0 < τ ∧ (∀ t ∈ Icc 0 τ, HasDerivAt γ (snNormalFormField μ₁ ρ (γ t)) t) ∧
    (∀ t ∈ Icc 0 τ, γ t ∈ u1Box δ) ∧ γ 0 = vec2 x₀ δ ∧ γ 0 ∈ sigma1 δ ∧
    γ τ = vec2 δ (t12Neg μ₁ ρ δ x₀) ∧ γ τ ∈ sigma2 δ := by
  intro τ a γ
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  have ha_sq : a ^ 2 = -μ₁ := Real.sq_sqrt (neg_pos.mpr hμ).le
  have hτ_pos : 0 < τ := mul_pos (inv_pos.mpr ha) (sub_pos.mpr (Real.arctan_strictMono
    ((div_lt_div_iff_of_pos_right ha).mpr (abs_lt.mp hx₀).2)))
  have hθ_end : Real.arctan (x₀ / a) + a * τ = Real.arctan (δ / a) := by
    change Real.arctan (x₀ / a) + a * (a⁻¹ * (Real.arctan (δ / a) - Real.arctan (x₀ / a))) =
      Real.arctan (δ / a)
    field_simp [ha.ne']; ring
  have hθ_bounds : ∀ t ∈ Icc 0 τ,
      Real.arctan (x₀ / a) ≤ Real.arctan (x₀ / a) + a * t ∧
      Real.arctan (x₀ / a) + a * t ≤ Real.arctan (δ / a) := fun t ht ↦
    ⟨le_add_of_nonneg_right (mul_nonneg ha.le ht.1),
      (add_le_add_right (mul_le_mul_of_nonneg_left ht.2 ha.le) _).trans hθ_end.le⟩
  have hθ_Ioo : ∀ t ∈ Icc 0 τ,
      Real.arctan (x₀ / a) + a * t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun t ht ↦
    ⟨lt_of_lt_of_le (Real.neg_pi_div_two_lt_arctan _) (hθ_bounds t ht).1,
      lt_of_le_of_lt (hθ_bounds t ht).2 (Real.arctan_lt_pi_div_two _)⟩
  have hx_end : a * Real.tan (Real.arctan (x₀ / a) + a * τ) = δ := by
    rw [hθ_end, Real.tan_arctan, mul_div_cancel₀ _ ha.ne']
  refine ⟨hτ_pos, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hθd : HasDerivAt (fun s ↦ Real.arctan (x₀ / a) + a * s) a t := by
      simpa using ((hasDerivAt_id' t).const_mul a).const_add (Real.arctan (x₀ / a))
    have hcos : Real.cos (Real.arctan (x₀ / a) + a * t) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo (hθ_Ioo t ht)).ne'
    have htan : HasDerivAt (fun s ↦ a * Real.tan (Real.arctan (x₀ / a) + a * s))
        ((a * Real.tan (Real.arctan (x₀ / a) + a * t)) ^ 2 - μ₁) t := by
      refine (((Real.hasDerivAt_tan hcos).comp t hθd).const_mul a).congr_deriv ?_
      rw [one_div, ← Real.inv_one_add_tan_sq hcos, inv_inv, sub_eq_add_neg, ← ha_sq]; ring
    simpa [γ, snNormalFormField_def] using hasDerivAt_vec2 htan (hasDerivAt_const_mul_exp δ ρ t)
  · rw [mem_u1Box_iff]
    have hlo : x₀ / a ≤ Real.tan (Real.arctan (x₀ / a) + a * t) := by
      conv_lhs => rw [← Real.tan_arctan (x₀ / a)]
      exact Real.strictMonoOn_tan.monotoneOn (Real.arctan_mem_Ioo _) (hθ_Ioo t ht)
        (hθ_bounds t ht).1
    have hhi : Real.tan (Real.arctan (x₀ / a) + a * t) ≤ δ / a := by
      conv_rhs => rw [← Real.tan_arctan (δ / a)]
      exact Real.strictMonoOn_tan.monotoneOn (hθ_Ioo t ht) (Real.arctan_mem_Ioo _)
        (hθ_bounds t ht).2
    have hx_le : γ t 0 ≤ δ := by simpa [γ] using (le_div_iff₀' ha).mp hhi
    have hx_ge : -δ ≤ γ t 0 := by
      have h1 : x₀ ≤ γ t 0 := by simpa [γ] using (div_le_iff₀' ha).mp hlo
      linarith [(abs_lt.mp hx₀).1]
    exact ⟨abs_le.mpr ⟨hx_ge, hx_le⟩, abs_const_mul_exp_le hδ.le hρ.le ht.1⟩
  · simp [γ, Real.tan_arctan, mul_div_cancel₀ _ ha.ne']
  · rw [mem_sigma1_iff]; simpa [γ, Real.tan_arctan, mul_div_cancel₀ _ ha.ne'] using hx₀
  · dsimp only [γ]; rw [vec2_ext_iff]; exact ⟨hx_end, rfl⟩
  · rw [mem_sigma2_iff]; dsimp only [γ, vec2_apply_zero, vec2_apply_one]
    exact ⟨abs_const_mul_exp_lt hδ hρ hτ_pos, hx_end⟩

/-- Exact trajectory integration for `μ₁ > 0`: starting at `(x₀, δ) ∈ Σ₁` with
`√μ₁ < x₀ < δ`, the explicit hyperbolic-ratio curve solves `snNormalFormField μ₁ ρ`, stays in
`u1Box δ`, and hits `(δ, t12Pos μ₁ ρ δ x₀) ∈ Σ₂` at `τ = tau12Pos μ₁ δ x₀ > 0`. -/
theorem snNormalForm_pos_hits_sigma2 {μ₁ ρ δ x₀ : ℝ}
    (hμ : 0 < μ₁) (hδ : Real.sqrt μ₁ < δ) (hρ : ρ < 0) (hx₀_gt : Real.sqrt μ₁ < x₀)
    (hx₀_lt : x₀ < δ) :
    let τ := tau12Pos μ₁ δ x₀
    let s := Real.sqrt μ₁
    let c := (x₀ - s) / (x₀ + s)
    let γ : ℝ → E₂ := fun t ↦
      vec2 (s * (1 + c * Real.exp (2 * s * t)) / (1 - c * Real.exp (2 * s * t)))
        (δ * Real.exp (ρ * t))
    0 < τ ∧ (∀ t ∈ Icc 0 τ, HasDerivAt γ (snNormalFormField μ₁ ρ (γ t)) t) ∧
    (∀ t ∈ Icc 0 τ, γ t ∈ u1Box δ) ∧ γ 0 = vec2 x₀ δ ∧ γ 0 ∈ sigma1 δ ∧
    γ τ = vec2 δ (t12Pos μ₁ ρ δ x₀) ∧ γ τ ∈ sigma2 δ := by
  intro τ s c γ
  have hs : 0 < s := Real.sqrt_pos.mpr hμ
  have hδ_pos : 0 < δ := hs.trans hδ
  have hs_sq : s ^ 2 = μ₁ := Real.sq_sqrt hμ.le
  have hx₀_add : 0 < x₀ + s := by linarith
  have hδ_add : 0 < δ + s := by linarith
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hx₀_gt) hx₀_add
  have hq_pos : 0 < (δ - s) / (δ + s) := div_pos (sub_pos.mpr hδ) hδ_add
  have hc_lt_q : c < (δ - s) / (δ + s) := by
    dsimp only [c]; rw [div_lt_div_iff₀ hx₀_add hδ_add]; nlinarith
  have hτ_pos : 0 < τ :=
    mul_pos (inv_pos.mpr (mul_pos two_pos hs)) (sub_pos.mpr (Real.log_lt_log hc_pos hc_lt_q))
  have hcexp_end : c * Real.exp (2 * s * τ) = (δ - s) / (δ + s) := by
    have h2s : 2 * s * τ = Real.log ((δ - s) / (δ + s)) - Real.log c := by
      dsimp only [τ, s, c]; rw [tau12Pos_def]; field_simp [hs.ne']
    rw [h2s, Real.exp_sub, Real.exp_log hq_pos, Real.exp_log hc_pos]; field_simp [hc_pos.ne']
  have hden_pos : ∀ t ∈ Icc 0 τ, 0 < 1 - c * Real.exp (2 * s * t) := fun t ht ↦ by
    have hle : c * Real.exp (2 * s * t) ≤ (δ - s) / (δ + s) := by
      rw [← hcexp_end]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (mul_pos two_pos hs).le)) hc_pos.le
    have hq_lt : (δ - s) / (δ + s) < 1 := (div_lt_one hδ_add).mpr (by linarith)
    linarith
  have hx_end_val : s * (1 + (δ - s) / (δ + s)) / (1 - (δ - s) / (δ + s)) = δ := by
    field_simp [hδ_add.ne', hs.ne']; ring
  have hx_zero_val : s * (1 + c) / (1 - c) = x₀ := by
    dsimp only [c]; field_simp [hx₀_add.ne', hs.ne']; ring
  have hx_end : s * (1 + c * Real.exp (2 * s * τ)) / (1 - c * Real.exp (2 * s * τ)) = δ := by
    rw [hcexp_end, hx_end_val]
  refine ⟨hτ_pos, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hden_ne : 1 - c * Real.exp (2 * s * t) ≠ 0 := (hden_pos t ht).ne'
    have hu := hasDerivAt_const_mul_exp c (2 * s) t
    have hxd : HasDerivAt
        (fun r ↦ s * (1 + c * Real.exp (2 * s * r)) / (1 - c * Real.exp (2 * s * r)))
        ((s * (1 + c * Real.exp (2 * s * t)) / (1 - c * Real.exp (2 * s * t))) ^ 2 - μ₁) t := by
      refine (((hu.const_add (1 : ℝ)).const_mul s).fun_div (hu.const_sub (1 : ℝ))
        hden_ne).congr_deriv ?_
      set u := c * Real.exp (2 * s * t)
      have hdn : 1 - u ≠ 0 := hden_ne
      rw [← hs_sq]; field_simp [hdn]; ring
    simpa [γ, snNormalFormField_def] using hasDerivAt_vec2 hxd (hasDerivAt_const_mul_exp δ ρ t)
  · rw [mem_u1Box_iff]
    have hden_t := hden_pos t ht
    have hden_zero : 0 < 1 - c := by dsimp only [c]; rw [sub_pos, div_lt_one hx₀_add]; linarith
    have hden_end : 0 < 1 - (δ - s) / (δ + s) := by
      rw [sub_pos, div_lt_one hδ_add]; linarith
    have hx_lo : x₀ ≤ γ t 0 := by
      rw [← hx_zero_val]; simp only [γ, vec2_apply_zero]
      rw [div_le_div_iff₀ hden_zero hden_t]
      have hu_lo : c ≤ c * Real.exp (2 * s * t) := le_mul_of_one_le_right hc_pos.le
        (Real.one_le_exp (mul_nonneg (mul_pos two_pos hs).le ht.1))
      nlinarith
    have hx_hi : γ t 0 ≤ δ := by
      rw [← hx_end_val]; simp only [γ, vec2_apply_zero]
      rw [div_le_div_iff₀ hden_t hden_end]
      have hu_hi : c * Real.exp (2 * s * t) ≤ (δ - s) / (δ + s) := by
        rw [← hcexp_end]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (mul_pos two_pos hs).le)) hc_pos.le
      nlinarith
    exact ⟨abs_le.mpr ⟨by linarith, hx_hi⟩, abs_const_mul_exp_le hδ_pos.le hρ.le ht.1⟩
  · simp [γ, hx_zero_val]
  · rw [mem_sigma1_iff]
    exact ⟨by simpa [γ, hx_zero_val] using abs_lt.mpr ⟨by linarith, hx₀_lt⟩, by simp [γ]⟩
  · dsimp only [γ]; rw [vec2_ext_iff]; exact ⟨hx_end, rfl⟩
  · rw [mem_sigma2_iff]; dsimp only [γ, vec2_apply_zero, vec2_apply_one]
    exact ⟨abs_const_mul_exp_lt hδ_pos hρ hτ_pos, hx_end⟩

/-- On `x = √μ₁` with `0 < μ₁` and `ρ < 0`, the vertical line `vec2 (√μ₁) (y₀ * exp (ρ t))` is
invariant under `snNormalFormField μ₁ ρ` and converges exponentially to `(√μ₁, 0)`. -/
theorem snNormalForm_pos_stableManifold {μ₁ ρ : ℝ} (hμ : 0 < μ₁) (hρ : ρ < 0) (y₀ : ℝ) :
    let γ : ℝ → E₂ := fun t ↦ vec2 (Real.sqrt μ₁) (y₀ * Real.exp (ρ * t))
    (∀ t : ℝ, HasDerivAt γ (snNormalFormField μ₁ ρ (γ t)) t) ∧
    γ 0 = vec2 (Real.sqrt μ₁) y₀ ∧ (∀ t : ℝ, γ t 0 = Real.sqrt μ₁) ∧
    (∀ t : ℝ, ‖γ t - vec2 (Real.sqrt μ₁) 0‖ = |y₀| * Real.exp (ρ * t)) ∧
    Tendsto γ atTop (𝓝 (vec2 (Real.sqrt μ₁) 0)) := by
  intro γ
  refine ⟨fun t ↦ ?_, by simp [γ], fun t ↦ by simp [γ], fun t ↦ ?_, ?_⟩
  · have hx : HasDerivAt (fun _ : ℝ ↦ Real.sqrt μ₁) ((Real.sqrt μ₁) ^ 2 - μ₁) t := by
      rw [Real.sq_sqrt hμ.le, sub_self]; exact hasDerivAt_const t _
    simpa [γ, snNormalFormField_def] using hasDerivAt_vec2 hx (hasDerivAt_const_mul_exp y₀ ρ t)
  · rw [show γ t - vec2 (Real.sqrt μ₁) 0 = vec2 0 (y₀ * Real.exp (ρ * t)) by simp [γ],
      norm_vec2_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
  · exact tendsto_vec2_const_fst_exp hρ

/-- Exact trajectory integration for `μ₁ = 0`: starting at `(x₀, δ) ∈ Σ₁` with `0 < x₀ < δ`,
`t ↦ vec2 (x₀ / (1 - x₀ * t)) (δ * exp (ρ * t))` solves `snNormalFormField 0 ρ`, stays in
`u1Box δ`, and hits `(δ, t12Zero ρ δ x₀) ∈ Σ₂` at `τ = tau12Zero δ x₀ > 0`. -/
theorem snNormalForm_zero_hits_sigma2 {ρ δ x₀ : ℝ}
    (hρ : ρ < 0) (hx₀_pos : 0 < x₀) (hx₀_lt : x₀ < δ) :
    let τ := tau12Zero δ x₀
    let γ : ℝ → E₂ := fun t ↦ vec2 (x₀ / (1 - x₀ * t)) (δ * Real.exp (ρ * t))
    0 < τ ∧ (∀ t ∈ Icc 0 τ, HasDerivAt γ (snNormalFormField 0 ρ (γ t)) t) ∧
    (∀ t ∈ Icc 0 τ, γ t ∈ u1Box δ) ∧ γ 0 = vec2 x₀ δ ∧ γ 0 ∈ sigma1 δ ∧
    γ τ = vec2 δ (t12Zero ρ δ x₀) ∧ γ τ ∈ sigma2 δ := by
  intro τ γ
  have hδ : 0 < δ := hx₀_pos.trans hx₀_lt
  have hτ_pos : 0 < τ := sub_pos.mpr ((inv_lt_inv₀ hδ hx₀_pos).mpr hx₀_lt)
  have hden_pos : ∀ t ∈ Icc 0 τ, x₀ / δ ≤ 1 - x₀ * t := fun t ht ↦ by
    have h1 : x₀ * t ≤ x₀ * τ := mul_le_mul_of_nonneg_left ht.2 hx₀_pos.le
    have h2 : x₀ * τ = 1 - x₀ / δ := by
      dsimp only [τ]; rw [tau12Zero_def]; field_simp [hx₀_pos.ne', hδ.ne']
    linarith
  have hx_end : x₀ / (1 - x₀ * τ) = δ := by
    dsimp only [τ]; rw [tau12Zero_def]; field_simp [hx₀_pos.ne', hδ.ne']; ring
  have ht12_eq : t12Zero ρ δ x₀ = δ * Real.exp (ρ * τ) := by
    rw [t12Zero_def, ite_eq_right (fun h ↦ absurd h (not_le_of_gt hx₀_pos))]; rfl
  refine ⟨hτ_pos, fun t ht ↦ ?_, fun t ht ↦ ?_, by simp [γ], ?_, ?_, ?_⟩
  · have hden_ne : 1 - x₀ * t ≠ 0 := (lt_of_lt_of_le (div_pos hx₀_pos hδ) (hden_pos t ht)).ne'
    have hxd : HasDerivAt (fun s ↦ x₀ / (1 - x₀ * s)) ((x₀ / (1 - x₀ * t)) ^ 2 - 0) t := by
      simpa using hasDerivAt_recip_orbit hden_ne
    simpa [γ, snNormalFormField_def] using hasDerivAt_vec2 hxd (hasDerivAt_const_mul_exp δ ρ t)
  · rw [mem_u1Box_iff]
    have hden_t : 0 < 1 - x₀ * t := lt_of_lt_of_le (div_pos hx₀_pos hδ) (hden_pos t ht)
    have hx_pos : 0 < γ t 0 := by simp only [γ, vec2_apply_zero]; exact div_pos hx₀_pos hden_t
    have hx_le : γ t 0 ≤ δ := by
      simp only [γ, vec2_apply_zero]
      exact (div_le_iff₀ hden_t).mpr (((div_le_iff₀ hδ).mp (hden_pos t ht)).trans_eq (by ring))
    exact ⟨abs_le.mpr ⟨by linarith, hx_le⟩, abs_const_mul_exp_le hδ.le hρ.le ht.1⟩
  · rw [mem_sigma1_iff]; simpa [γ, abs_of_pos hx₀_pos] using hx₀_lt
  · simp [γ, hx_end, ht12_eq]
  · rw [mem_sigma2_iff]; dsimp only [γ, vec2_apply_zero, vec2_apply_one]
    exact ⟨abs_const_mul_exp_lt hδ hρ hτ_pos, hx_end⟩

/-- Non-central arrival (`W^{ss}`) at `μ₁ = 0`: `t ↦ vec2 0 (δ * exp (ρ * t))` solves
`snNormalFormField 0 ρ` for all `t`, converges to `0`, and decays as `O(exp (ρ * t))`. -/
theorem snNormalForm_zero_nonCentral_orbit {ρ : ℝ} (hρ : ρ < 0) (δ : ℝ) :
    let γ : ℝ → E₂ := fun t ↦ vec2 0 (δ * Real.exp (ρ * t))
    (∀ t : ℝ, HasDerivAt γ (snNormalFormField 0 ρ (γ t)) t) ∧
    γ 0 = vec2 0 δ ∧ Tendsto γ atTop (𝓝 (0 : E₂)) ∧
    ∃ α > 0, (fun t : ℝ ↦ ‖γ t‖ * Real.exp (α * t)) =O[atTop] (1 : ℝ → ℝ) := by
  intro γ
  refine ⟨fun t ↦ ?_, by simp [γ], ?_, -ρ, neg_pos.mpr hρ, ?_⟩
  · have hx : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) ((0 : ℝ) ^ 2 - 0) t := by
      simpa using hasDerivAt_const t (0 : ℝ)
    simpa [γ, snNormalFormField_def] using hasDerivAt_vec2 hx (hasDerivAt_const_mul_exp δ ρ t)
  · simpa [γ, vec2_zero] using tendsto_vec2_const_fst_exp (x := 0) (c := δ) hρ
  · refine Asymptotics.isBigO_iff.mpr ⟨|δ|, Eventually.of_forall fun t ↦ ?_⟩
    have hnorm : ‖γ t‖ = |δ| * Real.exp (ρ * t) := by
      simp only [γ, norm_vec2_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [Real.norm_eq_abs, abs_mul, abs_norm, hnorm, abs_of_pos (Real.exp_pos _), mul_assoc,
      ← Real.exp_add]
    simp

/-- Central arrival separation at `μ₁ = 0`: starting at `(x₀, δ)` with `x₀ < 0`,
`t ↦ vec2 (x₀ / (1 - x₀ * t)) (δ * exp (ρ * t))` solves `snNormalFormField 0 ρ` for all `t ≥ 0`
and converges to `0`, yet for every `α > 0`, `‖γ t‖ * exp (α * t)` is NOT `O(1)` as `t → +∞`. -/
theorem snNormalForm_zero_not_nonCentral_left_orbit {ρ x₀ : ℝ}
    (hρ : ρ < 0) (hx₀ : x₀ < 0) (δ : ℝ) :
    let γ : ℝ → E₂ := fun t ↦ vec2 (x₀ / (1 - x₀ * t)) (δ * Real.exp (ρ * t))
    (∀ t ≥ 0, HasDerivAt γ (snNormalFormField 0 ρ (γ t)) t) ∧
    γ 0 = vec2 x₀ δ ∧ Tendsto γ atTop (𝓝 (0 : E₂)) ∧
    ∀ α > 0, ¬ ((fun t : ℝ ↦ ‖γ t‖ * Real.exp (α * t)) =O[atTop] (1 : ℝ → ℝ)) := by
  intro γ
  have hx₀_neg : 0 < -x₀ := neg_pos.mpr hx₀
  have hden_ge_one : ∀ t ≥ 0, 1 ≤ 1 - x₀ * t := fun t ht ↦ by nlinarith
  refine ⟨fun t ht ↦ ?_, by simp [γ], ?_, fun α hα hO ↦ ?_⟩
  · have hxd : HasDerivAt (fun s ↦ x₀ / (1 - x₀ * s)) ((x₀ / (1 - x₀ * t)) ^ 2 - 0) t := by
      simpa using hasDerivAt_recip_orbit (by linarith [hden_ge_one t ht])
    simpa [γ, snNormalFormField_def] using hasDerivAt_vec2 hxd (hasDerivAt_const_mul_exp δ ρ t)
  · have hx_tend : Tendsto (fun t ↦ x₀ / (1 - x₀ * t)) atTop (𝓝 0) := by
      have hden_atTop : Tendsto (fun t ↦ 1 - x₀ * t) atTop atTop := by
        simpa [sub_eq_add_neg, neg_mul] using
          tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hx₀_neg)
      exact tendsto_const_nhds.div_atTop hden_atTop
    have hfn : γ = fun t ↦ (x₀ / (1 - x₀ * t)) • vec2 1 0 + (δ * Real.exp (ρ * t)) • vec2 0 1 := by
      ext t i; fin_cases i <;> simp [γ]
    rw [hfn, ← vec2_zero]
    simpa using (hx_tend.smul_const (vec2 1 0)).add
      ((tendsto_const_mul_exp_atTop δ hρ).smul_const (vec2 0 1))
  · obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
    obtain ⟨T, hT⟩ := eventually_atTop.mp hC
    set K : ℝ := (-x₀) * α ^ 2 / (2 * (1 + (-x₀)))
    have hK : 0 < K := by positivity
    let t := max 1 (max T ((|C| + 1) / K))
    have ht1 : 1 ≤ t := le_max_left _ _
    have htT : T ≤ t := (le_max_left _ _).trans (le_max_right _ _)
    have htC : (|C| + 1) / K ≤ t := (le_max_right _ _).trans (le_max_right _ _)
    have hbound := hT t htT
    simp only [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one, abs_mul, abs_norm,
      abs_of_pos (Real.exp_pos _)] at hbound
    have hden_pos : 0 < 1 - x₀ * t := by linarith [hden_ge_one t (by linarith)]
    have hden_le : 1 - x₀ * t ≤ (1 + (-x₀)) * t := by nlinarith
    have hx_le : (-x₀) / (1 - x₀ * t) ≤ ‖γ t‖ := by
      have h0 : (-x₀) / (1 - x₀ * t) = |γ t 0| := by
        simp only [γ, vec2_apply_zero, abs_div, abs_of_neg hx₀, abs_of_pos hden_pos]
      rw [h0]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ t) 0
    have hexp_ge : (α * t) ^ 2 / 2 ≤ Real.exp (α * t) := by
      have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hα.le (by linarith : 0 ≤ t))
      nlinarith [mul_nonneg hα.le (by linarith : 0 ≤ t)]
    have hlower : K * t ≤ ‖γ t‖ * Real.exp (α * t) := by
      calc K * t = ((-x₀) / ((1 + (-x₀)) * t)) * ((α * t) ^ 2 / 2) := by
            dsimp only [K]; field_simp [(by linarith : (0 : ℝ) < t), (by linarith : 0 < 1 + (-x₀))]
        _ ≤ ((-x₀) / (1 - x₀ * t)) * Real.exp (α * t) :=
            mul_le_mul (div_le_div_of_nonneg_left hx₀_neg.le hden_pos hden_le)
              hexp_ge (by positivity) (div_nonneg hx₀_neg.le hden_pos.le)
        _ ≤ ‖γ t‖ * Real.exp (α * t) := mul_le_mul_of_nonneg_right hx_le (Real.exp_pos _).le
    have hgoal : |C| + 1 ≤ ‖γ t‖ * Real.exp (α * t) := by
      calc |C| + 1 = K * ((|C| + 1) / K) := (mul_div_cancel₀ _ hK.ne').symm
        _ ≤ K * t := mul_le_mul_of_nonneg_left htC hK.le
        _ ≤ ‖γ t‖ * Real.exp (α * t) := hlower
    linarith [le_abs_self C]

/-! #### Analytic and Lipschitz properties of `t12` -/

/-- At `μ₁ = 0`, `t12 0 ρ δ` vanishes at the central boundary `x = 0`. -/
theorem t12_zero_at_zero (ρ δ : ℝ) : t12 0 ρ δ 0 = 0 := by
  rw [t12_of_zero, t12Zero_def]; simp

/-- For `0 ≤ μ₁`, `t12 μ₁ ρ δ` vanishes at the saddle equilibrium abscissa `x = √μ₁`. -/
theorem t12_pos_at_sqrt {μ₁ ρ δ : ℝ} (hμ : 0 ≤ μ₁) :
    t12 μ₁ ρ δ (Real.sqrt μ₁) = 0 := by
  rcases eq_or_lt_of_le hμ with rfl | hpos
  · simpa using t12_zero_at_zero ρ δ
  · exact t12_of_pos_of_le hpos le_rfl

/-- Nonnegativity of `t12 μ₁ ρ δ x` whenever `0 ≤ δ`. -/
theorem t12_nonneg {μ₁ ρ δ x : ℝ} (hδ : 0 ≤ δ) : 0 ≤ t12 μ₁ ρ δ x := by
  rw [t12_def]; split_ifs
  · exact mul_nonneg hδ (Real.exp_pos _).le
  · rw [t12Zero_def]; split_ifs
    · exact le_rfl
    · exact mul_nonneg hδ (Real.exp_pos _).le
  · exact le_rfl
  · exact mul_nonneg hδ (Real.exp_pos _).le

/-- Strict positivity of `t12 μ₁ ρ δ x` when `μ₁ < 0` and `0 < δ`. -/
theorem t12_pos_of_neg {μ₁ ρ δ x : ℝ} (hμ : μ₁ < 0) (hδ : 0 < δ) : 0 < t12 μ₁ ρ δ x := by
  rw [t12_of_neg hμ, t12Neg_def]; exact mul_pos hδ (Real.exp_pos _)

/-- Strict positivity of `t12 0 ρ δ x` for `0 < δ` and `0 < x`. -/
theorem t12_pos_of_zero {ρ δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) : 0 < t12 0 ρ δ x := by
  rw [t12_of_zero, t12Zero_def, ite_eq_right (fun h ↦ absurd h (not_le_of_gt hx))]
  exact mul_pos hδ (Real.exp_pos _)

/-- Strict positivity of `t12 μ₁ ρ δ x` for `0 < μ₁`, `0 < δ`, and `√μ₁ < x`. -/
theorem t12_pos_of_pos {μ₁ ρ δ x : ℝ} (hμ : 0 < μ₁) (hδ : 0 < δ) (hx : Real.sqrt μ₁ < x) :
    0 < t12 μ₁ ρ δ x := by
  rw [t12_of_pos_of_gt hμ hx, t12Pos_def]; exact mul_pos hδ (Real.exp_pos _)

/-- Positivity of `t12 μ₁ ρ δ x` on `(-δ, δ)` (`μ₁ < 0`), `(0, δ)` (`μ₁ = 0`), and `(√μ₁, δ)`
(`0 < μ₁`). -/
theorem t12_pos {μ₁ ρ δ x : ℝ} (hδ : 0 < δ)
    (hx : (μ₁ < 0 ∧ x ∈ Ioo (-δ) δ) ∨ (μ₁ = 0 ∧ x ∈ Ioo 0 δ) ∨
      (0 < μ₁ ∧ x ∈ Ioo (Real.sqrt μ₁) δ)) : 0 < t12 μ₁ ρ δ x := by
  rcases hx with ⟨hμ, _⟩ | ⟨rfl, hx0⟩ | ⟨hμ, hxpos⟩
  · exact t12_pos_of_neg hμ hδ
  · exact t12_pos_of_zero hδ hx0.1
  · exact t12_pos_of_pos hμ hδ hxpos.1

private lemma tau12Neg_pos {μ₁ δ x : ℝ} (hμ : μ₁ < 0) (hx : x < δ) : 0 < tau12Neg μ₁ δ x := by
  have ha : 0 < Real.sqrt (-μ₁) := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  rw [tau12Neg_def]
  exact mul_pos (inv_pos.mpr ha)
    (sub_pos.mpr (Real.arctan_strictMono ((div_lt_div_iff_of_pos_right ha).mpr hx)))

private lemma tau12Neg_nonneg {μ₁ δ x : ℝ} (hμ : μ₁ < 0) (hx : x ≤ δ) : 0 ≤ tau12Neg μ₁ δ x := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp [tau12Neg_def]
  · exact (tau12Neg_pos hμ hlt).le

private lemma tau12Pos_pos {μ₁ δ x : ℝ} (hμ : 0 < μ₁) (hx_gt : Real.sqrt μ₁ < x) (hx_lt : x < δ) :
    0 < tau12Pos μ₁ δ x := by
  set s := Real.sqrt μ₁
  have hs : 0 < s := Real.sqrt_pos.mpr hμ
  have hq_pos : 0 < (x - s) / (x + s) := div_pos (sub_pos.mpr hx_gt) (by linarith)
  have hq_lt : (x - s) / (x + s) < (δ - s) / (δ + s) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  rw [tau12Pos_def]
  exact mul_pos (inv_pos.mpr (mul_pos two_pos hs)) (sub_pos.mpr (Real.log_lt_log hq_pos hq_lt))

private lemma tau12Pos_nonneg {μ₁ δ x : ℝ} (hμ : 0 < μ₁) (hx_gt : Real.sqrt μ₁ < x)
    (hx_le : x ≤ δ) : 0 ≤ tau12Pos μ₁ δ x := by
  rcases eq_or_lt_of_le hx_le with rfl | hlt
  · simp [tau12Pos_def]
  · exact (tau12Pos_pos hμ hx_gt hlt).le

/-- For `ρ < 0`, `0 < δ`, and `x < δ`, the local map output satisfies `t12 μ₁ ρ δ x < δ`. -/
theorem t12_lt_delta {μ₁ ρ δ x : ℝ} (hρ : ρ < 0) (hδ : 0 < δ) (hx : x < δ) :
    t12 μ₁ ρ δ x < δ := by
  rcases lt_trichotomy μ₁ 0 with hμ | rfl | hμ
  · rw [t12_of_neg hμ, t12Neg_def]
    exact (mul_lt_iff_lt_one_right hδ).mpr
      (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hρ (tau12Neg_pos hμ hx)))
  · rw [t12_of_zero, t12Zero_def]; split_ifs with hx0
    · exact hδ
    · exact (mul_lt_iff_lt_one_right hδ).mpr (Real.exp_lt_one_iff.mpr
        (mul_neg_of_neg_of_pos hρ (sub_pos.mpr ((inv_lt_inv₀ hδ (lt_of_not_ge hx0)).mpr hx))))
  · rw [t12_of_pos hμ]; split_ifs with hxs
    · exact hδ
    · rw [t12Pos_def]
      exact (mul_lt_iff_lt_one_right hδ).mpr (Real.exp_lt_one_iff.mpr
        (mul_neg_of_neg_of_pos hρ (tau12Pos_pos hμ (lt_of_not_ge hxs) hx)))

/-- Non-strict upper bound `t12 μ₁ ρ δ x ≤ δ` for `ρ ≤ 0`, `0 ≤ δ`, and `x ≤ δ`. -/
theorem t12_le_delta {μ₁ ρ δ x : ℝ} (hρ : ρ ≤ 0) (hδ : 0 ≤ δ) (hx : x ≤ δ) :
    t12 μ₁ ρ δ x ≤ δ := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rw [t12_def]; split_ifs <;> simp [t12Neg_def, t12Zero_def, t12Pos_def]
  · rcases lt_trichotomy μ₁ 0 with hμ | rfl | hμ
    · rw [t12_of_neg hμ, t12Neg_def]
      exact mul_le_of_le_one_right hδ
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hρ (tau12Neg_nonneg hμ hx)))
    · rw [t12_of_zero, t12Zero_def]; split_ifs with hx0
      · exact hδ
      · exact mul_le_of_le_one_right hδ (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          hρ (sub_nonneg.mpr ((inv_le_inv₀ hδ_pos (lt_of_not_ge hx0)).mpr hx))))
    · rw [t12_of_pos hμ]; split_ifs with hxs
      · exact hδ
      · rw [t12Pos_def]
        exact mul_le_of_le_one_right hδ (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg hρ (tau12Pos_nonneg hμ (lt_of_not_ge hxs) hx)))

/-- Global strict monotonicity of `t12 μ₁ ρ δ` when `μ₁ < 0`, `ρ < 0`, and `0 < δ`. -/
theorem t12_strictMono_of_neg {μ₁ ρ δ : ℝ} (hμ : μ₁ < 0) (hρ : ρ < 0) (hδ : 0 < δ) :
    StrictMono (t12 μ₁ ρ δ) := by
  intro x y hxy
  rw [t12_of_neg hμ, t12_of_neg hμ, t12Neg_def, t12Neg_def]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left ?_ hρ)) hδ
  have ha : 0 < Real.sqrt (-μ₁) := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  rw [tau12Neg_def, tau12Neg_def]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (Real.arctan_strictMono
    ((div_lt_div_iff_of_pos_right ha).mpr hxy)) _) (inv_pos.mpr ha)

/-- Strict monotonicity of `t12 0 ρ δ` on `[0, ∞)` when `ρ < 0` and `0 < δ`. -/
theorem t12_strictMonoOn_of_zero {ρ δ : ℝ} (hρ : ρ < 0) (hδ : 0 < δ) :
    StrictMonoOn (t12 0 ρ δ) (Ici 0) := by
  intro x hx y _ hxy
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [t12_zero_at_zero]; exact t12_pos_of_zero hδ hxy
  · rw [t12_of_zero, t12_of_zero, t12Zero_def, t12Zero_def,
      ite_eq_right (fun h ↦ absurd h (not_le_of_gt hx_pos)),
      ite_eq_right (fun h ↦ absurd h (not_le_of_gt (hx_pos.trans hxy)))]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left
      (sub_lt_sub_right ((inv_lt_inv₀ (hx_pos.trans hxy) hx_pos).mpr hxy) _) hρ)) hδ

/-- Strict monotonicity of `t12 μ₁ ρ δ` on `[√μ₁, ∞)` when `0 < μ₁`, `ρ < 0`, and `0 < δ`. -/
theorem t12_strictMonoOn_of_pos {μ₁ ρ δ : ℝ} (hμ : 0 < μ₁) (hρ : ρ < 0) (hδ : 0 < δ) :
    StrictMonoOn (t12 μ₁ ρ δ) (Ici (Real.sqrt μ₁)) := by
  intro x hx y _ hxy
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · rw [t12_pos_at_sqrt hμ.le]; exact t12_pos_of_pos hμ hδ hxy
  · rw [t12_of_pos_of_gt hμ hx_gt, t12_of_pos_of_gt hμ (hx_gt.trans hxy), t12Pos_def, t12Pos_def]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left ?_ hρ)) hδ
    set s := Real.sqrt μ₁
    have hs : 0 < s := Real.sqrt_pos.mpr hμ
    rw [tau12Pos_def, tau12Pos_def]
    refine mul_lt_mul_of_pos_left (sub_lt_sub_left ?_ _) (inv_pos.mpr (mul_pos two_pos hs))
    refine Real.log_lt_log (div_pos (sub_pos.mpr hx_gt) (by linarith)) ?_
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Strict monotonicity of `t12 μ₁ ρ δ` on `ℝ` (`μ₁ < 0`) or `[√μ₁, ∞)` (`0 ≤ μ₁`) when
`ρ < 0` and `0 < δ`. -/
theorem t12_strictMonoOn {μ₁ ρ δ : ℝ} (hρ : ρ < 0) (hδ : 0 < δ) :
    StrictMonoOn (t12 μ₁ ρ δ) (if μ₁ < 0 then univ else Ici (Real.sqrt μ₁)) := by
  rcases lt_trichotomy μ₁ 0 with hμ | rfl | hμ
  · simp only [hμ, ↓reduceIte]; exact (t12_strictMono_of_neg hμ hρ hδ).strictMonoOn _
  · simp only [lt_irrefl, ↓reduceIte, Real.sqrt_zero]; exact t12_strictMonoOn_of_zero hρ hδ
  · simp only [not_lt_of_gt hμ, ↓reduceIte]; exact t12_strictMonoOn_of_pos hμ hρ hδ

/-- Global continuity of `t12 μ₁ ρ δ` for `ρ < 0`. -/
theorem continuous_t12 {μ₁ ρ δ : ℝ} (hρ : ρ < 0) : Continuous (t12 μ₁ ρ δ) := by
  rcases lt_trichotomy μ₁ 0 with hμ | rfl | hμ
  · have heq : t12 μ₁ ρ δ = fun x ↦ δ * Real.exp (ρ * tau12Neg μ₁ δ x) := by
      ext x; rw [t12_of_neg hμ, t12Neg_def]
    rw [heq]
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.mul (continuous_const.sub
        (Real.continuous_arctan.comp (continuous_id.div_const _))))))
  · refine continuous_piecewise_zero_left (a := 0) (fun x hx ↦ ?_) (fun x hx ↦ ?_) ?_
    · rw [t12_of_zero, t12Zero_def]; simp only [hx, ↓reduceIte]
    · have hev : t12 0 ρ δ =ᶠ[𝓝 x] fun y ↦ δ * Real.exp (ρ * (y⁻¹ - δ⁻¹)) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
          rw [t12_of_zero, t12Zero_def]; simp only [not_le_of_gt hy, ↓reduceIte]
      have hc : ContinuousAt (fun y ↦ δ * Real.exp (ρ * (y⁻¹ - δ⁻¹))) x :=
        continuousAt_const.mul ((Real.continuous_exp.continuousAt).comp (continuousAt_const.mul
          ((continuousAt_inv₀ hx.ne').sub continuousAt_const)))
      exact hc.congr hev.symm
    · have hinv : Tendsto (fun y : ℝ ↦ y⁻¹ - δ⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.atTop_add tendsto_const_nhds
      have htend : Tendsto (fun y ↦ δ * Real.exp (ρ * (y⁻¹ - δ⁻¹))) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          ((tendsto_id.const_mul_atTop_of_neg hρ).comp hinv)).const_mul δ
      exact htend.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ by
        rw [t12_of_zero, t12Zero_def]; simp only [not_le_of_gt hy, ↓reduceIte])
  · set s := Real.sqrt μ₁
    have hs : 0 < s := Real.sqrt_pos.mpr hμ
    refine continuous_piecewise_zero_left (a := s) (fun x hx ↦ t12_of_pos_of_le hμ hx)
      (fun x (hx : s < x) ↦ ?_) ?_
    · have hev : t12 μ₁ ρ δ =ᶠ[𝓝 x] t12Pos μ₁ ρ δ :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ t12_of_pos_of_gt hμ hy
      have hq : (x - s) / (x + s) ≠ 0 := (div_pos (sub_pos.mpr hx) (by linarith)).ne'
      have hrat : ContinuousAt (fun y ↦ (y - s) / (y + s)) x :=
        (continuousAt_id.sub continuousAt_const).div
          (continuousAt_id.add continuousAt_const) (by linarith)
      have hlog : ContinuousAt (fun y ↦ Real.log ((y - s) / (y + s))) x := hrat.log hq
      have hc : ContinuousAt (t12Pos μ₁ ρ δ) x :=
        continuousAt_const.mul ((Real.continuous_exp.continuousAt).comp (continuousAt_const.mul
          (continuousAt_const.mul (continuousAt_const.sub hlog))))
      exact hc.congr hev.symm
    · have hquo : Tendsto (fun y ↦ (y - s) / (y + s)) (𝓝[>] s) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,
          eventually_nhdsWithin_of_forall fun y (hy : s < y) ↦
            div_pos (sub_pos.mpr hy) (by linarith)⟩
        have h0 : Tendsto (fun y ↦ (y - s) / (y + s)) (𝓝 s) (𝓝 ((s - s) / (s + s))) :=
          (continuousAt_id.sub continuousAt_const).div
            (continuousAt_id.add continuousAt_const) (by linarith)
        simpa using h0.mono_left nhdsWithin_le_nhds
      have hlog_neg : Tendsto (fun y ↦ -Real.log ((y - s) / (y + s))) (𝓝[>] s) atTop :=
        tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hquo)
      have htau : Tendsto (tau12Pos μ₁ δ) (𝓝[>] s) atTop := by
        have hfn : tau12Pos μ₁ δ = fun y ↦ (2 * s)⁻¹ *
            (Real.log ((δ - s) / (δ + s)) + (-Real.log ((y - s) / (y + s)))) := by
          ext y; rw [tau12Pos_def, sub_eq_add_neg]
        rw [hfn]
        exact (tendsto_const_nhds.add_atTop hlog_neg).const_mul_atTop
          (inv_pos.mpr (mul_pos two_pos hs))
      have htend : Tendsto (fun y ↦ δ * Real.exp (ρ * tau12Pos μ₁ δ y)) (𝓝[>] s) (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp (htau.const_mul_atTop_of_neg hρ)).const_mul δ
      exact htend.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ by
        rw [← t12Pos_def, t12_of_pos_of_gt hμ hy])

/-- Continuity of `t12 μ₁ ρ δ` on any subset `s ⊆ ℝ` when `ρ < 0`. -/
theorem t12_continuousOn {μ₁ ρ δ : ℝ} (hρ : ρ < 0) (s : Set ℝ) :
    ContinuousOn (t12 μ₁ ρ δ) s := (continuous_t12 hρ).continuousOn

/-! #### Explicit Lipschitz constants for `t12` -/

private lemma hasDerivAt_t12Zero {ρ δ x : ℝ} (hx : 0 < x) :
    HasDerivAt (t12 0 ρ δ) (δ * (-ρ) * x⁻¹ ^ 2 * Real.exp (ρ * (x⁻¹ - δ⁻¹))) x := by
  have hev : t12 0 ρ δ =ᶠ[𝓝 x] fun y ↦ δ * Real.exp (ρ * (y⁻¹ - δ⁻¹)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
      rw [t12_of_zero, t12Zero_def, ite_eq_right (fun h ↦ absurd h (not_le_of_gt hy))]
  have hd : HasDerivAt (fun y ↦ δ * Real.exp (ρ * (y⁻¹ - δ⁻¹)))
      (δ * (-ρ) * x⁻¹ ^ 2 * Real.exp (ρ * (x⁻¹ - δ⁻¹))) x := by
    convert (((hasDerivAt_inv hx.ne').sub_const δ⁻¹).const_mul ρ).exp.const_mul δ using 1; ring
  exact hd.congr_of_eventuallyEq hev

/-- Explicit Lipschitz constant `2 * δ * exp (-ρ / δ) / (-ρ)` for `t12 0 ρ δ` on `[0, δ]`
(`ρ < 0`, `0 < δ`) via `u² / 2 ≤ exp u`. -/
theorem lipschitzOnWith_t12_zero {ρ δ : ℝ} (hρ : ρ < 0) (hδ : 0 < δ) :
    LipschitzOnWith
      ⟨2 * δ * Real.exp (-ρ / δ) / (-ρ),
        div_nonneg (mul_nonneg (mul_nonneg zero_le_two hδ.le) (Real.exp_pos _).le)
          (neg_pos.mpr hρ).le⟩
      (t12 0 ρ δ) (Icc 0 δ) := by
  refine lipschitzOnWith_of_hasDerivAt_Icc (t12_continuousOn hρ _)
    (fun x hx ↦ hasDerivAt_t12Zero hx.1) fun x hx ↦ ?_
  have hx_pos : 0 < x := hx.1
  have hρ_pos : 0 < -ρ := neg_pos.mpr hρ
  rw [abs_of_nonneg (by positivity)]
  set u : ℝ := (-ρ) * x⁻¹
  have hu : 0 ≤ u := by positivity
  have hquad : u ^ 2 / 2 ≤ Real.exp u := by linarith [Real.quadratic_le_exp_of_nonneg hu]
  have hexp_split : Real.exp (ρ * (x⁻¹ - δ⁻¹)) = Real.exp (-u) * Real.exp (-ρ / δ) := by
    rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
  have hu_bound : u ^ 2 * Real.exp (-u) ≤ 2 := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u)]; linarith
  have hstep : (-ρ) * x⁻¹ ^ 2 * Real.exp (-u) ≤ 2 / (-ρ) := by
    rw [show (-ρ) * x⁻¹ ^ 2 * Real.exp (-u) = u ^ 2 * Real.exp (-u) / (-ρ) by
      dsimp only [u]; field_simp [hρ_pos.ne']]
    exact div_le_div_of_nonneg_right hu_bound hρ_pos.le
  calc δ * (-ρ) * x⁻¹ ^ 2 * Real.exp (ρ * (x⁻¹ - δ⁻¹))
      = δ * ((-ρ) * x⁻¹ ^ 2 * Real.exp (-u)) * Real.exp (-ρ / δ) := by rw [hexp_split]; ring
    _ ≤ δ * (2 / (-ρ)) * Real.exp (-ρ / δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hδ.le) (Real.exp_pos _).le
    _ = 2 * δ * Real.exp (-ρ / δ) / (-ρ) := by ring

private lemma hasDerivAt_t12Neg {μ₁ ρ δ x : ℝ} (hμ : μ₁ < 0) :
    HasDerivAt (t12 μ₁ ρ δ) (δ * (-ρ) / (x ^ 2 - μ₁) * Real.exp (ρ * tau12Neg μ₁ δ x)) x := by
  have heq : t12 μ₁ ρ δ = fun y ↦ δ * Real.exp (ρ * tau12Neg μ₁ δ y) := by
    ext y; rw [t12_of_neg hμ, t12Neg_def]
  rw [heq]
  set a := Real.sqrt (-μ₁)
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  have hmu : μ₁ = -(a ^ 2) := by rw [Real.sq_sqrt (neg_pos.mpr hμ).le]; ring
  have harc : HasDerivAt (fun y ↦ Real.arctan (y / a)) (1 / (1 + (x / a) ^ 2) * a⁻¹) x := by
    refine ((Real.hasDerivAt_arctan (x / a)).comp x ((hasDerivAt_id' x).div_const a)).congr_deriv ?_
    ring
  have htau : HasDerivAt (tau12Neg μ₁ δ) (-(x ^ 2 - μ₁)⁻¹) x := by
    change HasDerivAt (fun y ↦ a⁻¹ * (Real.arctan (δ / a) - Real.arctan (y / a)))
      (-(x ^ 2 - μ₁)⁻¹) x
    refine ((harc.const_sub (Real.arctan (δ / a))).const_mul a⁻¹).congr_deriv ?_
    have hden : a ^ 2 + x ^ 2 ≠ 0 := by positivity
    rw [hmu, show x ^ 2 - -(a ^ 2) = a ^ 2 + x ^ 2 by ring,
      show 1 + (x / a) ^ 2 = (a ^ 2 + x ^ 2) / a ^ 2 by field_simp [ha.ne']]
    field_simp [ha.ne', hden]
  exact (((htau.const_mul ρ).exp).const_mul δ).congr_deriv (by ring)

/-- Explicit Lipschitz constant `δ * (-ρ) / (-μ₁)` for `t12 μ₁ ρ δ` on `[-δ, δ]` (`μ₁ < 0`,
`ρ < 0`, `0 < δ`). -/
theorem lipschitzOnWith_t12_neg {μ₁ ρ δ : ℝ} (hμ : μ₁ < 0) (hρ : ρ < 0) (hδ : 0 < δ) :
    LipschitzOnWith
      ⟨δ * (-ρ) / (-μ₁),
        div_nonneg (mul_nonneg hδ.le (neg_pos.mpr hρ).le) (neg_pos.mpr hμ).le⟩
      (t12 μ₁ ρ δ) (Icc (-δ) δ) := by
  refine lipschitzOnWith_of_hasDerivAt_Icc (t12_continuousOn hρ _)
    (fun x _ ↦ hasDerivAt_t12Neg hμ) fun x hx ↦ ?_
  have hden : 0 < x ^ 2 - μ₁ := by linarith [sq_nonneg x]
  have hρ_pos : 0 < -ρ := neg_pos.mpr hρ
  rw [abs_of_nonneg (by positivity)]
  have hexp_le : Real.exp (ρ * tau12Neg μ₁ δ x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hρ.le (tau12Neg_nonneg hμ hx.2.le))
  calc δ * (-ρ) / (x ^ 2 - μ₁) * Real.exp (ρ * tau12Neg μ₁ δ x)
      ≤ δ * (-ρ) / (x ^ 2 - μ₁) * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ ≤ δ * (-ρ) / (-μ₁) := by
        rw [mul_one]
        exact div_le_div_of_nonneg_left (by positivity) (neg_pos.mpr hμ) (by linarith [sq_nonneg x])

private lemma hasDerivAt_t12Pos {μ₁ ρ δ x : ℝ} (hμ : 0 < μ₁) (hx : Real.sqrt μ₁ < x) :
    HasDerivAt (t12 μ₁ ρ δ)
      (δ * (-ρ) / ((x - Real.sqrt μ₁) * (x + Real.sqrt μ₁)) * Real.exp (ρ * tau12Pos μ₁ δ x))
      x := by
  set s := Real.sqrt μ₁
  have hs : 0 < s := Real.sqrt_pos.mpr hμ
  have hev : t12 μ₁ ρ δ =ᶠ[𝓝 x] t12Pos μ₁ ρ δ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ t12_of_pos_of_gt hμ hy
  have hx_add : x + s ≠ 0 := by linarith
  have hq_pos : 0 < (x - s) / (x + s) := div_pos (sub_pos.mpr hx) (by linarith)
  have hquo : HasDerivAt (fun y ↦ (y - s) / (y + s)) (2 * s / (x + s) ^ 2) x := by
    refine (((hasDerivAt_id' x).sub_const s).fun_div ((hasDerivAt_id' x).add_const s)
      hx_add).congr_deriv ?_
    field_simp [hx_add]; ring
  have hlog : HasDerivAt (fun y ↦ Real.log ((y - s) / (y + s)))
      (2 * s / ((x - s) * (x + s))) x := by
    refine (hquo.log hq_pos.ne').congr_deriv ?_
    field_simp [hx_add, (sub_pos.mpr hx).ne']
  have htau : HasDerivAt (tau12Pos μ₁ δ) (-((x - s) * (x + s))⁻¹) x := by
    change HasDerivAt (fun y ↦ (2 * s)⁻¹ *
        (Real.log ((δ - s) / (δ + s)) - Real.log ((y - s) / (y + s)))) (-((x - s) * (x + s))⁻¹) x
    refine ((hlog.const_sub (Real.log ((δ - s) / (δ + s)))).const_mul (2 * s)⁻¹).congr_deriv ?_
    field_simp [hs.ne', hx_add, (sub_pos.mpr hx).ne']
  exact ((((htau.const_mul ρ).exp).const_mul δ).congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- Explicit Lipschitz constant for `t12 μ₁ ρ δ` on `[√μ₁, δ]` when `0 < μ₁`, `√μ₁ < δ`, `ρ < 0`,
and `2 * √μ₁ ≤ -ρ`. -/
theorem lipschitzOnWith_t12_pos {μ₁ ρ δ : ℝ}
    (hμ : 0 < μ₁) (hδ : Real.sqrt μ₁ < δ) (hρ : ρ < 0) (hcond : 2 * Real.sqrt μ₁ ≤ -ρ) :
    LipschitzOnWith
      ⟨δ * (-ρ) * (δ + Real.sqrt μ₁) / ((δ - Real.sqrt μ₁) * (4 * μ₁)),
        div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_pos.mpr hμ |>.trans hδ).le
            (neg_pos.mpr hρ).le) (by linarith [Real.sqrt_pos.mpr hμ, hδ]))
          (mul_nonneg (sub_pos.mpr hδ).le (by positivity))⟩
      (t12 μ₁ ρ δ) (Icc (Real.sqrt μ₁) δ) := by
  set s := Real.sqrt μ₁
  have hs : 0 < s := Real.sqrt_pos.mpr hμ
  have hδ_pos : 0 < δ := hs.trans hδ
  have hρ_pos : 0 < -ρ := neg_pos.mpr hρ
  have hs_sq : s ^ 2 = μ₁ := Real.sq_sqrt hμ.le
  refine lipschitzOnWith_of_hasDerivAt_Icc (t12_continuousOn hρ _)
    (fun x hx ↦ hasDerivAt_t12Pos hμ hx.1) fun x hx ↦ ?_
  have hx_gt : s < x := hx.1
  have hx_lt : x < δ := hx.2
  have hden_pos : 0 < (x - s) * (x + s) := mul_pos (sub_pos.mpr hx_gt) (by linarith)
  rw [abs_of_nonneg (by positivity)]
  have hexp_le : Real.exp (ρ * tau12Pos μ₁ δ x) ≤ Real.exp ((-2 * s) * tau12Pos μ₁ δ x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith)
      (tau12Pos_pos hμ hx_gt hx_lt).le)
  have hexp_eval : Real.exp ((-2 * s) * tau12Pos μ₁ δ x) =
      ((x - s) * (δ + s)) / ((x + s) * (δ - s)) := by
    have hpow : (-2 * s) * tau12Pos μ₁ δ x =
        Real.log ((x - s) / (x + s)) - Real.log ((δ - s) / (δ + s)) := by
      rw [tau12Pos_def]; dsimp only [s]; field_simp [hs.ne']; ring
    rw [hpow, Real.exp_sub, Real.exp_log (div_pos (sub_pos.mpr hx_gt) (by linarith)),
      Real.exp_log (div_pos (sub_pos.mpr hδ) (by linarith))]
    field_simp [(by linarith : x + s ≠ 0), (by linarith : δ - s ≠ 0)]
  have hxs_ge : 4 * μ₁ ≤ (x + s) ^ 2 := by rw [← hs_sq]; nlinarith
  calc δ * (-ρ) / ((x - s) * (x + s)) * Real.exp (ρ * tau12Pos μ₁ δ x)
      ≤ δ * (-ρ) / ((x - s) * (x + s)) * (((x - s) * (δ + s)) / ((x + s) * (δ - s))) := by
        rw [← hexp_eval]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = δ * (-ρ) * (δ + s) / ((δ - s) * (x + s) ^ 2) := by
        field_simp [(sub_pos.mpr hx_gt).ne', (by linarith : x + s ≠ 0), (sub_pos.mpr hδ).ne']
    _ ≤ δ * (-ρ) * (δ + s) / ((δ - s) * (4 * μ₁)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hxs_ge (sub_pos.mpr hδ).le)

/-- Explicit Lipschitz constant `δ * (-ρ) / (c² - μ₁)` for `t12 μ₁ ρ δ` on `[c, δ]` for any
`√μ₁ < c < δ` and `ρ < 0`, without requiring `2 * √μ₁ ≤ -ρ`. -/
theorem lipschitzOnWith_t12_pos_Icc_of_gt {μ₁ ρ δ c : ℝ}
    (hμ : 0 < μ₁) (hc_gt : Real.sqrt μ₁ < c) (hc_lt : c < δ) (hρ : ρ < 0) :
    LipschitzOnWith
      ⟨δ * (-ρ) / (c ^ 2 - μ₁),
        div_nonneg (mul_nonneg ((Real.sqrt_pos.mpr hμ).trans hc_gt |>.trans hc_lt).le
            (neg_pos.mpr hρ).le)
          (sub_pos.mpr (by nlinarith [Real.sq_sqrt hμ.le, Real.sqrt_pos.mpr hμ])).le⟩
      (t12 μ₁ ρ δ) (Icc c δ) := by
  set s := Real.sqrt μ₁
  have hs : 0 < s := Real.sqrt_pos.mpr hμ
  have hδ_pos : 0 < δ := hs.trans (hc_gt.trans hc_lt)
  have hρ_pos : 0 < -ρ := neg_pos.mpr hρ
  have hs_sq : s ^ 2 = μ₁ := Real.sq_sqrt hμ.le
  have hc_sq : 0 < c ^ 2 - μ₁ := by rw [← hs_sq]; nlinarith
  refine lipschitzOnWith_of_hasDerivAt_Icc (t12_continuousOn hρ _)
    (fun x hx ↦ hasDerivAt_t12Pos hμ (hc_gt.trans hx.1)) fun x hx ↦ ?_
  have hx_gt : s < x := hc_gt.trans hx.1
  have hden_pos : 0 < (x - s) * (x + s) := mul_pos (sub_pos.mpr hx_gt) (by linarith)
  rw [abs_of_nonneg (by positivity)]
  have hexp_le : Real.exp (ρ * tau12Pos μ₁ δ x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hρ.le
      (tau12Pos_nonneg hμ hx_gt hx.2.le))
  calc δ * (-ρ) / ((x - s) * (x + s)) * Real.exp (ρ * tau12Pos μ₁ δ x)
      ≤ δ * (-ρ) / ((x - s) * (x + s)) * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ ≤ δ * (-ρ) / (c ^ 2 - μ₁) := by
        rw [mul_one]
        exact div_le_div_of_nonneg_left (by positivity) hc_sq (by rw [← hs_sq]; nlinarith [hx.1])

/-- Erratum counterexample (Section 3.3, unnumbered equation for `T₁₂` at `μ₁ > 0`): at
`(μ₁ = 1/4, ρ = -2, δ = 1, x₀ = 3/4)`, an ODE solution of `snNormalFormField (1/4) (-2)` starting
at `(3/4, 1) ∈ sigma1 1` reaches `(1, t12Pos (1/4) (-2) 1 (3/4)) ∈ sigma2 1` at time
`τ = tau12Pos (1/4) 1 (3/4) > 0`, and **every** ODE trajectory on `[0, τ]` starting at `(3/4, 1)`
has exit `y`-coordinate `t12Pos (1/4) (-2) 1 (3/4) = 9/25`, whereas omitting `ρ` gives
`1 * exp τ = 5/3 > 1` outside `sigma2 1`. -/
theorem t12Pos_unscaled_erratum_counterexample :
    let τ := tau12Pos (1 / 4) 1 (3 / 4)
    0 < τ ∧
    (∃ γ : ℝ → E₂,
      (∀ t ∈ Icc 0 τ, HasDerivAt γ (snNormalFormField (1 / 4) (-2) (γ t)) t) ∧
      (∀ t ∈ Icc 0 τ, γ t ∈ u1Box 1) ∧
      γ 0 = vec2 (3 / 4) 1 ∧ γ 0 ∈ sigma1 1 ∧
      γ τ = vec2 1 (t12Pos (1 / 4) (-2) 1 (3 / 4)) ∧ γ τ ∈ sigma2 1) ∧
    (∀ γ : ℝ → E₂,
      (∀ t ∈ Icc 0 τ, HasDerivAt γ (snNormalFormField (1 / 4) (-2) (γ t)) t) →
      γ 0 = vec2 (3 / 4) 1 →
      γ τ 1 = t12Pos (1 / 4) (-2) 1 (3 / 4) ∧ γ τ 1 ≠ 1 * Real.exp τ) ∧
    1 < 1 * Real.exp τ ∧
    vec2 1 (1 * Real.exp τ) ∉ sigma2 1 ∧
    1 * Real.exp τ ≠ t12Pos (1 / 4) (-2) 1 (3 / 4) := by
  intro τ
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have htau : τ = Real.log (5 / 3) := by
    dsimp only [τ]; rw [tau12Pos_def, hsqrt]; norm_num
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hunscaled : 1 * Real.exp τ = 5 / 3 := by
    rw [htau, Real.exp_log (by norm_num), one_mul]
  have hscaled : t12Pos (1 / 4) (-2) 1 (3 / 4) = 9 / 25 := by
    rw [t12Pos_def, show tau12Pos (1 / 4) 1 (3 / 4) = τ from rfl, htau, one_mul,
      show (-2 : ℝ) * Real.log (5 / 3) = Real.log ((5 / 3) ^ (-2 : ℝ))
        by rw [Real.log_rpow (by norm_num)], Real.exp_log (by positivity)]
    norm_num
  obtain ⟨hτ_pos, hode, hbox, h0, hs1, hend, hs2⟩ :=
    snNormalForm_pos_hits_sigma2 (μ₁ := 1 / 4) (ρ := -2) (δ := 1) (x₀ := 3 / 4)
      (by norm_num) (by rw [hsqrt]; norm_num) (by norm_num) (by rw [hsqrt]; norm_num)
      (by norm_num)
  have hneq : 1 * Real.exp τ ≠ t12Pos (1 / 4) (-2) 1 (3 / 4) := by
    rw [hunscaled, hscaled]; norm_num
  refine ⟨hτ_pos, ⟨_, hode, hbox, h0, hs1, hend, hs2⟩, fun γ hγ hγ0 ↦ ?_,
    by rw [hunscaled]; norm_num, ?_, hneq⟩
  · have hconst : ∀ t ∈ Icc 0 τ,
        HasDerivAt (fun s ↦ γ s 1 * Real.exp (2 * s)) 0 t := fun t ht ↦ by
      have hy : HasDerivAt (fun s ↦ γ s 1) (-2 * γ t 1) t := by
        simpa [Function.comp_def, coordCLM_apply, snNormalFormField_def] using
          (coordCLM 1).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
      have hexp : HasDerivAt (fun s ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
        simpa using hasDerivAt_const_mul_exp 1 2 t
      exact (hy.mul hexp).congr_deriv (by ring)
    have hcont : ContinuousOn (fun s ↦ γ s 1 * Real.exp (2 * s)) (Icc 0 τ) := fun t ht ↦
      (hconst t ht).continuousAt.continuousWithinAt
    have heq_end : γ τ 1 * Real.exp (2 * τ) = γ 0 1 * Real.exp (2 * 0) := by
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ γ s 1 * Real.exp (2 * s))
        (fun _ ↦ 0) hτ_pos hcont (fun t ht ↦ hconst t (Ioo_subset_Icc_self ht))
      have hsub : γ τ 1 * Real.exp (2 * τ) - γ 0 1 * Real.exp (2 * 0) = 0 :=
        (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hτ_pos.ne')
      linarith
    have hyτ : γ τ 1 = t12Pos (1 / 4) (-2) 1 (3 / 4) := by
      have h1 : γ 0 1 * Real.exp (2 * 0) = 1 := by simp [hγ0]
      rw [h1] at heq_end
      rw [t12Pos_def, show tau12Pos (1 / 4) 1 (3 / 4) = τ from rfl, one_mul,
        show (-2 : ℝ) * τ = -(2 * τ) by ring, Real.exp_neg]
      exact eq_inv_of_mul_eq_one_left heq_end
    exact ⟨hyτ, hyτ ▸ hneq.symm⟩
  · rw [mem_sigma2_iff, hunscaled]; norm_num

end SaddleNodeNormalForm

/-! ### Section 3.4: Hyperbolic saddle normal form and local map `T₃₄` -/
section HyperbolicSaddleNormalForm

/-- Linearized planar hyperbolic saddle normal form vector field `(x, y) ↦ (λ_u x, λ_s y)`. -/
noncomputable def saddleNormalFormField (lamU lamS : ℝ) (v : E₂) : E₂ :=
  vec2 (lamU * v 0) (lamS * v 1)
lemma saddleNormalFormField_def (lamU lamS : ℝ) (v : E₂) :
    saddleNormalFormField lamU lamS v = vec2 (lamU * v 0) (lamS * v 1) := rfl
@[simp] theorem saddleNormalFormField_apply_zero (lamU lamS : ℝ) (v : E₂) :
    saddleNormalFormField lamU lamS v 0 = lamU * v 0 := by simp [saddleNormalFormField_def]
@[simp] theorem saddleNormalFormField_apply_one (lamU lamS : ℝ) (v : E₂) :
    saddleNormalFormField lamU lamS v 1 = lamS * v 1 := by simp [saddleNormalFormField_def]

/-- `saddleNormalFormField lamU lamS` is `ContDiff` of arbitrary order `n`. -/
theorem contDiff_saddleNormalFormField (lamU lamS : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (saddleNormalFormField lamU lamS) := by
  have hfn : saddleNormalFormField lamU lamS = mat2x2CLM lamU 0 0 lamS := by
    ext v i; fin_cases i <;> simp [saddleNormalFormField_def, mat2x2CLM_apply]
  rw [hfn]; exact (mat2x2CLM lamU 0 0 lamS).contDiff

/-- Local box neighborhood `U₂ := {(x, y) | |x| ≤ ε ∧ |y| ≤ ε}` around `p₂`. -/
def u2Box (ε : ℝ) : Set E₂ := {v | |v 0| ≤ ε ∧ |v 1| ≤ ε}
lemma u2Box_def (ε : ℝ) : u2Box ε = {v : E₂ | |v 0| ≤ ε ∧ |v 1| ≤ ε} := rfl
@[simp] theorem mem_u2Box_iff {ε : ℝ} {v : E₂} : v ∈ u2Box ε ↔ |v 0| ≤ ε ∧ |v 1| ≤ ε := Iff.rfl

/-- Incoming cross-section `Σ₃ := {(x, y) | |x| < ε ∧ y = -ε}` at the hyperbolic saddle box. -/
def sigma3 (ε : ℝ) : Set E₂ := {v | |v 0| < ε ∧ v 1 = -ε}
lemma sigma3_def (ε : ℝ) : sigma3 ε = {v : E₂ | |v 0| < ε ∧ v 1 = -ε} := rfl
@[simp] theorem mem_sigma3_iff {ε : ℝ} {v : E₂} : v ∈ sigma3 ε ↔ |v 0| < ε ∧ v 1 = -ε := Iff.rfl

/-- Outgoing cross-section `Σ₄ := {(x, y) | |y| < ε ∧ x = -ε}` at the hyperbolic saddle box. -/
def sigma4 (ε : ℝ) : Set E₂ := {v | |v 1| < ε ∧ v 0 = -ε}
lemma sigma4_def (ε : ℝ) : sigma4 ε = {v : E₂ | |v 1| < ε ∧ v 0 = -ε} := rfl
@[simp] theorem mem_sigma4_iff {ε : ℝ} {v : E₂} : v ∈ sigma4 ε ↔ |v 1| < ε ∧ v 0 = -ε := Iff.rfl

/-- The origin `0` is a planar hyperbolic saddle (`H2`) of `saddleNormalFormField lamU lamS`
whenever `0 < lamU`, `lamS < 0`, and `|lamS| ≠ |lamU|`. -/
theorem saddleNormalFormField_isPlanarHyperbolicSaddle {lamU lamS : ℝ}
    (hU : 0 < lamU) (hS : lamS < 0) (hne : |lamS| ≠ |lamU|) :
    IsPlanarHyperbolicSaddle (saddleNormalFormField lamU lamS) 0 lamS lamU := by
  have hderiv : HasFDerivAt (saddleNormalFormField lamU lamS) (mat2x2CLM lamU 0 0 lamS) 0 := by
    have hfn : saddleNormalFormField lamU lamS = mat2x2CLM lamU 0 0 lamS := by
      ext v i; fin_cases i <;> simp [saddleNormalFormField_def, mat2x2CLM_apply]
    rw [hfn]; exact (mat2x2CLM lamU 0 0 lamS).hasFDerivAt
  have h0 : saddleNormalFormField lamU lamS 0 = 0 := by ext i; fin_cases i <;> simp
  rw [isPlanarHyperbolicSaddle_iff]
  refine ⟨h0, (contDiff_saddleNormalFormField lamU lamS 1).contDiffAt, hS, hU, hne, ?_⟩
  rw [charpoly_eq_of_hasFDerivAt_mat2x2 hderiv]; simp only [map_add, map_mul, mul_zero, sub_zero]
  ring

/-- Transition time `τ₃₄` from `(x, -ε) ∈ Σ₃` to `Σ₄` for the hyperbolic saddle normal form. -/
noncomputable def tau34 (ε lamU x : ℝ) : ℝ := lamU⁻¹ * Real.log (ε / |x|)
lemma tau34_def (ε lamU x : ℝ) : tau34 ε lamU x = lamU⁻¹ * Real.log (ε / |x|) := rfl

/-- Local transition map `T₃₄(x) = -ε^{1 + λ_s/λ_u} |x|^{-λ_s/λ_u}` from `Σ₃` to `Σ₄`. -/
noncomputable def t34 (ε lamU lamS x : ℝ) : ℝ :=
  -(ε ^ (1 + lamS / lamU)) * |x| ^ (-lamS / lamU)
lemma t34_def (ε lamU lamS x : ℝ) :
    t34 ε lamU lamS x = -(ε ^ (1 + lamS / lamU)) * |x| ^ (-lamS / lamU) := rfl

/-! #### Exact ODE trajectories for `saddleNormalFormField` -/

/-- Exact trajectory integration for `-ε < x₀ < 0`: starting at `(x₀, -ε) ∈ Σ₃`, the curve
`t ↦ vec2 (x₀ * exp (λ_u t)) (-ε * exp (λ_s t))` solves `saddleNormalFormField lamU lamS`, stays in
`u2Box ε`, and hits `(-ε, t34 ε lamU lamS x₀) ∈ Σ₄` at `τ = tau34 ε lamU x₀ > 0`. -/
theorem saddleNormalForm_neg_hits_sigma4 {ε lamU lamS x₀ : ℝ}
    (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0) (hx₀_gt : -ε < x₀) (hx₀_lt : x₀ < 0) :
    let τ := tau34 ε lamU x₀
    let γ : ℝ → E₂ := fun t ↦ vec2 (x₀ * Real.exp (lamU * t)) (-ε * Real.exp (lamS * t))
    0 < τ ∧ (∀ t ∈ Icc 0 τ, HasDerivAt γ (saddleNormalFormField lamU lamS (γ t)) t) ∧
    (∀ t ∈ Icc 0 τ, γ t ∈ u2Box ε) ∧ γ 0 = vec2 x₀ (-ε) ∧ γ 0 ∈ sigma3 ε ∧
    γ τ = vec2 (-ε) (t34 ε lamU lamS x₀) ∧ γ τ ∈ sigma4 ε := by
  intro τ γ
  have habs : |x₀| = -x₀ := abs_of_neg hx₀_lt
  have hτ_pos : 0 < τ :=
    mul_pos (inv_pos.mpr hU) (Real.log_pos ((one_lt_div (abs_pos.mpr hx₀_lt.ne)).mpr (by linarith)))
  have hexp_U : Real.exp (lamU * τ) = ε / (-x₀) := by
    dsimp only [τ]; rw [tau34_def, ← mul_assoc, mul_inv_cancel₀ hU.ne', one_mul,
      Real.exp_log (div_pos hε (abs_pos.mpr hx₀_lt.ne)), habs]
  have hx_end : x₀ * Real.exp (lamU * τ) = -ε := by rw [hexp_U]; field_simp [hx₀_lt.ne]
  have hy_end : -ε * Real.exp (lamS * τ) = t34 ε lamU lamS x₀ := by
    have hpow : lamS * τ = (lamS / lamU) * Real.log (ε / |x₀|) := by
      dsimp only [τ]; rw [tau34_def]; ring
    rw [hpow, mul_comm (lamS / lamU), Real.exp_mul,
      Real.exp_log (div_pos hε (abs_pos.mpr hx₀_lt.ne)),
      Real.div_rpow hε.le (abs_nonneg x₀), t34_def, Real.rpow_add hε, Real.rpow_one,
      show -lamS / lamU = -(lamS / lamU) by ring, Real.rpow_neg (abs_nonneg x₀)]
    ring
  refine ⟨hτ_pos, fun t _ ↦ ?_, fun t ht ↦ ?_, by simp [γ], ?_, ?_, ?_⟩
  · simpa [γ, saddleNormalFormField_def] using
      hasDerivAt_vec2 (hasDerivAt_const_mul_exp x₀ lamU t) (hasDerivAt_const_mul_exp (-ε) lamS t)
  · rw [mem_u2Box_iff]
    have h2 : Real.exp (lamU * t) ≤ ε / (-x₀) := by
      rw [← hexp_U]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hU.le)
    have hx_le : γ t 0 ≤ 0 := by
      simp only [γ, vec2_apply_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hx₀_lt.le (Real.exp_pos _).le
    have hx_ge : -ε ≤ γ t 0 := by
      simp only [γ, vec2_apply_zero]
      calc -ε = x₀ * (ε / (-x₀)) := by field_simp [hx₀_lt.ne]
        _ ≤ x₀ * Real.exp (lamU * t) := mul_le_mul_of_nonpos_left h2 hx₀_lt.le
    refine ⟨abs_le.mpr ⟨hx_ge, by linarith⟩, ?_⟩
    simpa [γ, abs_neg] using abs_const_mul_exp_le hε.le hS.le ht.1
  · rw [mem_sigma3_iff]; simpa [γ, habs] using show -x₀ < ε by linarith
  · dsimp only [γ]; rw [vec2_ext_iff]; exact ⟨hx_end, by simpa using hy_end⟩
  · rw [mem_sigma4_iff]; dsimp only [γ, vec2_apply_zero, vec2_apply_one]
    exact ⟨by simpa [abs_neg] using abs_const_mul_exp_lt hε hS hτ_pos, hx_end⟩

/-- Stable-manifold trajectory at `x₀ = 0`: `t ↦ vec2 0 (-ε * exp (λ_s t))` solves
`saddleNormalFormField lamU lamS` for all `t`, remains in `u2Box ε` for `t ≥ 0`, and converges
to `0` as `t → +∞`. -/
theorem saddleNormalForm_zero_stable {ε lamU lamS : ℝ} (hε : 0 < ε) (hS : lamS < 0) :
    let γ : ℝ → E₂ := fun t ↦ vec2 0 (-ε * Real.exp (lamS * t))
    (∀ t : ℝ, HasDerivAt γ (saddleNormalFormField lamU lamS (γ t)) t) ∧
    γ 0 = vec2 0 (-ε) ∧ γ 0 ∈ sigma3 ε ∧ (∀ t ≥ 0, γ t ∈ u2Box ε) ∧
    Tendsto γ atTop (𝓝 (0 : E₂)) := by
  intro γ
  refine ⟨fun t ↦ ?_, by simp [γ], by simp [γ, hε], fun t ht ↦ ?_, ?_⟩
  · have hx : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (lamU * 0) t := by
      rw [mul_zero]; exact hasDerivAt_const t _
    simpa [γ, saddleNormalFormField_def] using
      hasDerivAt_vec2 hx (hasDerivAt_const_mul_exp (-ε) lamS t)
  · rw [mem_u2Box_iff]
    exact ⟨by simp [γ, hε.le], by simpa [γ, abs_neg] using abs_const_mul_exp_le hε.le hS.le ht⟩
  · simpa [γ, vec2_zero] using tendsto_vec2_const_fst_exp (x := 0) (c := -ε) hS

/-- Escape trajectory for `0 < x₀ < ε`: starting at `(x₀, -ε) ∈ Σ₃`, `γ(t)` exits through
`x = ε` at `τ = lamU⁻¹ * log (ε / x₀) > 0` and stays in `{v | 0 < v 0}`, never hitting `Σ₄`. -/
theorem saddleNormalForm_pos_exits_right {ε lamU lamS x₀ : ℝ}
    (hU : 0 < lamU) (hS : lamS < 0) (hx₀_pos : 0 < x₀) (hx₀_lt : x₀ < ε) :
    let τ := lamU⁻¹ * Real.log (ε / x₀)
    let γ : ℝ → E₂ := fun t ↦ vec2 (x₀ * Real.exp (lamU * t)) (-ε * Real.exp (lamS * t))
    0 < τ ∧ (∀ t : ℝ, HasDerivAt γ (saddleNormalFormField lamU lamS (γ t)) t) ∧
    γ 0 = vec2 x₀ (-ε) ∧ γ 0 ∈ sigma3 ε ∧ (∀ t ∈ Icc 0 τ, γ t ∈ u2Box ε) ∧
    γ τ = vec2 ε (-ε * Real.exp (lamS * τ)) ∧ |γ τ 1| < ε ∧
    (∀ t : ℝ, 0 < γ t 0 ∧ γ t ∉ sigma4 ε) := by
  intro τ γ
  have hε : 0 < ε := hx₀_pos.trans hx₀_lt
  have hτ_pos : 0 < τ := mul_pos (inv_pos.mpr hU) (Real.log_pos ((one_lt_div hx₀_pos).mpr hx₀_lt))
  have hexp_U : Real.exp (lamU * τ) = ε / x₀ := by
    dsimp only [τ]
    rw [← mul_assoc, mul_inv_cancel₀ hU.ne', one_mul, Real.exp_log (div_pos hε hx₀_pos)]
  have hx_end : x₀ * Real.exp (lamU * τ) = ε := by rw [hexp_U, mul_div_cancel₀ _ hx₀_pos.ne']
  refine ⟨hτ_pos, fun t ↦ ?_, by simp [γ], ?_, fun t ht ↦ ?_, ?_, ?_, fun t ↦ ?_⟩
  · simpa [γ, saddleNormalFormField_def] using
      hasDerivAt_vec2 (hasDerivAt_const_mul_exp x₀ lamU t) (hasDerivAt_const_mul_exp (-ε) lamS t)
  · rw [mem_sigma3_iff]; simp [γ, abs_of_pos hx₀_pos, hx₀_lt]
  · rw [mem_u2Box_iff]
    have h2 : Real.exp (lamU * t) ≤ ε / x₀ := by
      rw [← hexp_U]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hU.le)
    have hx_nonneg : 0 ≤ γ t 0 := by
      simp only [γ, vec2_apply_zero]; exact mul_nonneg hx₀_pos.le (Real.exp_pos _).le
    have hx_le : γ t 0 ≤ ε := by
      simp only [γ, vec2_apply_zero]
      calc x₀ * Real.exp (lamU * t) ≤ x₀ * (ε / x₀) := mul_le_mul_of_nonneg_left h2 hx₀_pos.le
        _ = ε := mul_div_cancel₀ _ hx₀_pos.ne'
    exact ⟨abs_le.mpr ⟨by linarith, hx_le⟩,
      by simpa [γ, abs_neg] using abs_const_mul_exp_le hε.le hS.le ht.1⟩
  · dsimp only [γ]; rw [vec2_ext_iff]; exact ⟨hx_end, rfl⟩
  · simpa [γ, abs_neg] using abs_const_mul_exp_lt hε hS hτ_pos
  · have hgt : 0 < γ t 0 := by
      simp only [γ, vec2_apply_zero]; exact mul_pos hx₀_pos (Real.exp_pos _)
    exact ⟨hgt, fun hmem ↦ by rw [mem_sigma4_iff] at hmem; linarith [hmem.2]⟩

/-! #### Analytic, differentiability, and Lipschitz properties of `t34` (Figure 5) -/

/-- The local map `t34 ε lamU lamS` vanishes at `x = 0` when `0 < lamU` and `lamS < 0`. -/
theorem t34_zero {ε lamU lamS : ℝ} (hU : 0 < lamU) (hS : lamS < 0) :
    t34 ε lamU lamS 0 = 0 := by
  rw [t34_def, abs_zero, Real.zero_rpow (div_pos (neg_pos.mpr hS) hU).ne', mul_zero]

/-- On `(-ε, 0)`, `t34 ε lamU lamS` maps into `(-ε, 0)` when `0 < ε`, `0 < lamU`, and
`lamS < 0`. -/
theorem t34_mem_Ioo {ε lamU lamS x : ℝ}
    (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0) (hx : x ∈ Ioo (-ε) 0) :
    t34 ε lamU lamS x ∈ Ioo (-ε) 0 := by
  have hα : 0 < -lamS / lamU := div_pos (neg_pos.mpr hS) hU
  have habs_lt : |x| < ε := abs_lt.mpr ⟨hx.1, hx.2.trans hε⟩
  have hε_pow_pos : 0 < ε ^ (1 + lamS / lamU) := Real.rpow_pos_of_pos hε _
  have hprod_pos : 0 < ε ^ (1 + lamS / lamU) * |x| ^ (-lamS / lamU) :=
    mul_pos hε_pow_pos (Real.rpow_pos_of_pos (abs_pos.mpr hx.2.ne) _)
  have hprod_lt : ε ^ (1 + lamS / lamU) * |x| ^ (-lamS / lamU) < ε := by
    calc ε ^ (1 + lamS / lamU) * |x| ^ (-lamS / lamU)
        < ε ^ (1 + lamS / lamU) * ε ^ (-lamS / lamU) :=
          mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (abs_nonneg x) habs_lt hα) hε_pow_pos
      _ = ε := by
          rw [← Real.rpow_add hε, show (1 + lamS / lamU) + (-lamS / lamU) = 1 by ring,
            Real.rpow_one]
  rw [t34_def]; exact ⟨by linarith, by linarith⟩

/-- Strict monotonicity of `t34 ε lamU lamS` on `(-∞, 0]` when `0 < ε`, `0 < lamU`, and
`lamS < 0`. -/
theorem t34_strictMonoOn {ε lamU lamS : ℝ} (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0) :
    StrictMonoOn (t34 ε lamU lamS) (Iic 0) := by
  intro x hx y hy hxy
  have hα : 0 < -lamS / lamU := div_pos (neg_pos.mpr hS) hU
  have habs : |y| < |x| := by rw [abs_of_nonpos hx, abs_of_nonpos hy]; linarith
  have hrpow := Real.rpow_lt_rpow (abs_nonneg y) habs hα
  have hε_pow_pos : 0 < ε ^ (1 + lamS / lamU) := Real.rpow_pos_of_pos hε _
  rw [t34_def, t34_def]; nlinarith

/-- Global continuity of `t34 ε lamU lamS` when `0 < lamU` and `lamS < 0`. -/
theorem continuous_t34 {ε lamU lamS : ℝ} (hU : 0 < lamU) (hS : lamS < 0) :
    Continuous (t34 ε lamU lamS) := by
  have hfn : t34 ε lamU lamS = fun x ↦ -(ε ^ (1 + lamS / lamU)) * |x| ^ (-lamS / lamU) := by
    ext x; rw [t34_def]
  rw [hfn]
  exact continuous_const.mul
    ((Real.continuous_rpow_const (div_pos (neg_pos.mpr hS) hU).le).comp continuous_abs)

/-- Continuity of `t34 ε lamU lamS` on any subset `s ⊆ ℝ` when `0 < lamU` and `lamS < 0`. -/
theorem t34_continuousOn {ε lamU lamS : ℝ} (hU : 0 < lamU) (hS : lamS < 0) (s : Set ℝ) :
    ContinuousOn (t34 ε lamU lamS) s := (continuous_t34 hU hS).continuousOn

/-- Derivative of `t34 ε lamU lamS` on `(-∞, 0)`. -/
theorem t34_hasDerivAt_of_neg {ε lamU lamS x : ℝ} (hx : x < 0) :
    HasDerivAt (t34 ε lamU lamS)
      ((-lamS / lamU) * ε ^ (1 + lamS / lamU) * |x| ^ (-lamS / lamU - 1)) x := by
  have hev : t34 ε lamU lamS =ᶠ[𝓝 x]
      fun y ↦ -(ε ^ (1 + lamS / lamU)) * (-y) ^ (-lamS / lamU) :=
    Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ by rw [t34_def, abs_of_neg hy]
  have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id' x).neg
  have hrpow : HasDerivAt (fun y ↦ (-y) ^ (-lamS / lamU))
      ((-lamS / lamU) * (-x) ^ (-lamS / lamU - 1) * (-1)) x :=
    (hneg.rpow_const (Or.inl (neg_pos.mpr hx).ne')).congr_deriv (by ring)
  refine ((hrpow.const_mul (-(ε ^ (1 + lamS / lamU)))).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [abs_of_neg hx]; ring

/-- In the Type I regime (`|λ_u| < |λ_s|`), `T₃₄` has derivative `0` at `x = 0` on `(-∞, 0]`. -/
theorem t34_hasDerivWithinAt_zero_of_typeI {ε lamU lamS : ℝ}
    (hU : 0 < lamU) (hS : lamS < 0) (hdom : |lamU| < |lamS|) :
    HasDerivWithinAt (t34 ε lamU lamS) 0 (Iic 0) 0 := by
  have hβ : 0 < -lamS / lamU - 1 := by
    rw [abs_of_pos hU, abs_of_neg hS] at hdom
    exact sub_pos.mpr ((one_lt_div hU).mpr hdom)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have heq : EqOn (slope (t34 ε lamU lamS) 0)
      (fun x ↦ ε ^ (1 + lamS / lamU) * |x| ^ (-lamS / lamU - 1)) (Iic 0 \ {0}) := by
    intro x hx
    have hx_neg : x < 0 := lt_of_le_of_ne hx.1 hx.2
    have hrpow : (-x) ^ (-lamS / lamU) = (-x) ^ (-lamS / lamU - 1) * (-x) := by
      conv_lhs => rw [show (-lamS / lamU : ℝ) = (-lamS / lamU - 1) + 1 by ring]
      rw [Real.rpow_add (neg_pos.mpr hx_neg), Real.rpow_one]
    rw [slope_def_field, t34_zero hU hS, sub_zero, sub_zero, t34_def, abs_of_neg hx_neg, hrpow]
    dsimp only; rw [abs_of_neg hx_neg]
    calc -(ε ^ (1 + lamS / lamU)) * ((-x) ^ (-lamS / lamU - 1) * -x) / x
        = ε ^ (1 + lamS / lamU) * (-x) ^ (-lamS / lamU - 1) * (x / x) := by ring
      _ = ε ^ (1 + lamS / lamU) * (-x) ^ (-lamS / lamU - 1) := by rw [div_self hx_neg.ne, mul_one]
  have htend : Tendsto (fun x : ℝ ↦ ε ^ (1 + lamS / lamU) * |x| ^ (-lamS / lamU - 1))
      (𝓝[Iic 0 \ {0}] 0) (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ ε ^ (1 + lamS / lamU) * |x| ^ (-lamS / lamU - 1))
        (𝓝 0) (𝓝 (ε ^ (1 + lamS / lamU) * |(0 : ℝ)| ^ (-lamS / lamU - 1))) :=
      (continuous_const.mul ((Real.continuous_rpow_const hβ.le).comp continuous_abs)).continuousAt
    rw [abs_zero, Real.zero_rpow hβ.ne', mul_zero] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  simpa using htend.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (heq hy).symm)

/-- Arbitrarily small contraction rate near `0` (Figure 5A): when `0 < ε`, `0 < lamU`, `lamS < 0`,
and `|lamU| < |lamS|`, for any `M > 0` there exists `η ∈ (0, ε)` such that `T₃₄` is
`M`-Lipschitz on `[-η, 0]`. -/
theorem exists_eta_lipschitzOnWith_t34 {ε lamU lamS : ℝ}
    (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0) (hdom : |lamU| < |lamS|)
    (M : ℝ≥0) (hM : 0 < M) :
    ∃ η ∈ Ioo 0 ε, LipschitzOnWith M (t34 ε lamU lamS) (Icc (-η) 0) := by
  set α : ℝ := -lamS / lamU
  set β : ℝ := α - 1
  have hα : 0 < α := div_pos (neg_pos.mpr hS) hU
  have hβ : 0 < β := by
    rw [abs_of_pos hU, abs_of_neg hS] at hdom; exact sub_pos.mpr ((one_lt_div hU).mpr hdom)
  set C : ℝ := α * ε ^ (1 + lamS / lamU)
  have hC : 0 < C := mul_pos hα (Real.rpow_pos_of_pos hε _)
  set η : ℝ := min (ε / 2) (((M : ℝ) / C) ^ β⁻¹)
  have hM_div_C : 0 < (M : ℝ) / C := div_pos (NNReal.coe_pos.mpr hM) hC
  have hη_pos : 0 < η := lt_min (half_pos hε) (Real.rpow_pos_of_pos hM_div_C _)
  refine ⟨η, ⟨hη_pos, (min_le_left _ _).trans_lt (half_lt_self hε)⟩, ?_⟩
  refine lipschitzOnWith_of_hasDerivAt_Icc (t34_continuousOn hU hS _)
    (fun x hx ↦ t34_hasDerivAt_of_neg hx.2) fun x hx ↦ ?_
  rw [abs_of_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg x) _))]
  have habs_le : |x| ≤ η := abs_le.mpr ⟨hx.1.le, hx.2.le.trans hη_pos.le⟩
  have hη_pow : η ^ β ≤ (M : ℝ) / C := by
    have h1 := Real.rpow_le_rpow hη_pos.le (min_le_right (ε / 2) (((M : ℝ) / C) ^ β⁻¹)) hβ.le
    rwa [← Real.rpow_mul hM_div_C.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one] at h1
  calc C * |x| ^ β ≤ C * η ^ β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg x) habs_le hβ.le) hC.le
    _ ≤ C * ((M : ℝ) / C) := mul_le_mul_of_nonneg_left hη_pow hC.le
    _ = (M : ℝ) := mul_div_cancel₀ _ hC.ne'

/-- Equal-magnitude eigenvalues (`|λ_s| = |λ_u|`, Figure 5B): `T₃₄(x) = x` on `(-∞, 0]`. -/
theorem t34_eq_self_of_abs_eq {ε lamU lamS x : ℝ}
    (hU : 0 < lamU) (hS : lamS < 0) (heq : |lamS| = |lamU|) (hx : x ∈ Iic 0) :
    t34 ε lamU lamS x = x := by
  rw [abs_of_neg hS, abs_of_pos hU] at heq
  have h1 : 1 + lamS / lamU = 0 := by field_simp [hU.ne']; linarith
  have h2 : -lamS / lamU = 1 := by rw [heq, div_self hU.ne']
  rw [t34_def, h1, h2, Real.rpow_zero, Real.rpow_one, abs_of_nonpos hx]; ring

/-- Unstable-dominated slope blowup (`|λ_s| < |λ_u|`, Figure 5C): `T₃₄(x) / x → +∞` as
`x → 0⁻`. -/
theorem t34_slope_tendsto_atTop_of_abs_lt {ε lamU lamS : ℝ}
    (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0) (hdom : |lamS| < |lamU|) :
    Tendsto (fun x ↦ t34 ε lamU lamS x / x) (𝓝[<] 0) atTop := by
  have hp : 0 < 1 - (-lamS / lamU) := by
    rw [abs_of_neg hS, abs_of_pos hU] at hdom; exact sub_pos.mpr ((div_lt_one hU).mpr hdom)
  have hC : 0 < ε ^ (1 + lamS / lamU) := Real.rpow_pos_of_pos hε _
  have heq : EqOn (fun x ↦ t34 ε lamU lamS x / x)
      (fun x ↦ ε ^ (1 + lamS / lamU) * ((-x) ^ (1 - (-lamS / lamU)))⁻¹) (Iio 0) := by
    intro x hx
    have hpos : 0 < -x := neg_pos.mpr hx
    have hpow : (-x) ^ (1 - (-lamS / lamU)) * (-x) ^ (-lamS / lamU) = -x := by
      rw [← Real.rpow_add hpos]; norm_num
    dsimp only; rw [t34_def, abs_of_neg hx]
    calc -(ε ^ (1 + lamS / lamU)) * (-x) ^ (-lamS / lamU) / x
        = ε ^ (1 + lamS / lamU) * ((-x) ^ (-lamS / lamU) / (-x)) := by ring
      _ = ε ^ (1 + lamS / lamU) * ((-x) ^ (1 - (-lamS / lamU)))⁻¹ := by
          congr 1; nth_rw 2 [← hpow]
          rw [div_mul_cancel_right₀ (Real.rpow_pos_of_pos hpos _).ne']
  have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (continuous_neg.continuousAt : ContinuousAt (fun x : ℝ ↦ -x) 0).tendsto.mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ hx ↦ neg_pos.mpr hx⟩
  have hrpow : Tendsto (fun u : ℝ ↦ u ^ (1 - (-lamS / lamU))) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_nhdsWithin_of_forall fun _ hu ↦ Real.rpow_pos_of_pos hu _⟩
    have hc : Tendsto (fun u : ℝ ↦ u ^ (1 - (-lamS / lamU))) (𝓝 0)
        (𝓝 ((0 : ℝ) ^ (1 - (-lamS / lamU)))) :=
      (Real.continuous_rpow_const hp.le).continuousAt
    rw [Real.zero_rpow hp.ne'] at hc; exact hc.mono_left nhdsWithin_le_nhds
  have hinv := (tendsto_inv_nhdsGT_zero.comp (hrpow.comp hneg)).const_mul_atTop hC
  exact hinv.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (heq hy).symm)

/-- Erratum lemma (Section 3.4, final sentence): for any planar hyperbolic saddle **H2**, `λ_s < 0`
and `0 < λ_u` preclude `λ_s > λ_u` (the intended condition in Figure 5A is `|λ_s| > |λ_u|`). -/
theorem not_lamS_gt_lamU_of_isPlanarHyperbolicSaddle {f : E₂ → E₂} {p₂ : E₂} {lamS lamU : ℝ}
    (h : IsPlanarHyperbolicSaddle f p₂ lamS lamU) : ¬ (lamS > lamU) := by
  rcases isPlanarHyperbolicSaddle_iff.mp h with ⟨_, _, hS, hU, _⟩; linarith

end HyperbolicSaddleNormalForm

end Papers.arxiv_2412_12298
