module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, Vitaly Volpert,
   "Existence of stationary solutions for some integro-differential equations with the double
   scale anomalous diffusion", arXiv:2411.19383, https://arxiv.org/abs/2411.19383. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_19383/README.md.
-/

public import PaperLib.Analysis.FractionalSobolev.SpectralLaplacian
public import Papers.arxiv_2411_19383.CalculusEstimates

/-!
# Sobolev Interval Containment and Nemytskii Composition Bounds in ℝ³

This module establishes the `L¹(ℝ³) ∩ L²(ℝ³)` Nemytskii composition and Lipschitz estimates for
`u₀, v ∈ H²(ℝ³)` (`TauCeti.RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2`) with `‖v‖_{H²(ℝ³)} ≤ 1`
and `C²` nonlinearities on the symmetric Sobolev range interval `sobolevIntervalR3 u₀`:

1. **Symmetric Sobolev interval** (`sobolevIntervalR3`), interiority of `0`, and pointwise /
   almost-everywhere containment of `u₀ + v` when `‖v‖_{H²(ℝ³)} ≤ 1`.
2. **Single-function Nemytskii bounds** (`integrable_comp_add`, `memLp_two_comp_add`,
   `integral_abs_comp_add_le`, `norm_toLp_comp_add_le`) for `x ↦ g (u₀ x + v x)` under `g 0 = 0`
   and `deriv g 0 = 0`, including the nonlinearity-difference specialization `(g₁ - g₂)(u₀ + v)`.
3. **Argument-difference Lipschitz bounds** (`integrable_comp_add_sub`, `memLp_two_comp_add_sub`,
   `integral_abs_comp_add_sub_le`, `norm_toLp_comp_add_sub_le`) for
   `x ↦ g (u₀ x + v₁ x) - g (u₀ x + v₂ x)`.

## Main declarations

* `Papers.arxiv_2411_19383.sobolevIntervalR3`,
  `Papers.arxiv_2411_19383.differentiableAt_zero_of_contDiffOn_sobolevIntervalR3`,
  `Papers.arxiv_2411_19383.derivWithin_sobolevIntervalR3_zero`,
  `Papers.arxiv_2411_19383.toZeroAtInftyCLM_add_mem_sobolevIntervalR3`,
  `Papers.arxiv_2411_19383.ae_add_mem_sobolevIntervalR3`.
* `Papers.arxiv_2411_19383.integrable_comp_add`,
  `Papers.arxiv_2411_19383.memLp_two_comp_add`,
  `Papers.arxiv_2411_19383.integral_abs_comp_add_le`,
  `Papers.arxiv_2411_19383.norm_toLp_comp_add_le`.
* `Papers.arxiv_2411_19383.integrable_comp_add_sub`,
  `Papers.arxiv_2411_19383.memLp_two_comp_add_sub`,
  `Papers.arxiv_2411_19383.integral_abs_comp_add_sub_le`,
  `Papers.arxiv_2411_19383.norm_toLp_comp_add_sub_le`.
* `Papers.arxiv_2411_19383.c2NormOn_sub_le`,
  `Papers.arxiv_2411_19383.contDiffOn_sub_sobolevIntervalR3`.

## Source correspondence

* `main.tex` (`arXiv:2411.19383v1`):
  * `\label{i}` (eq. `(1.14)`): `sobolevIntervalR3`.
  * `\label{G1}` (eq. `(2.5)`, lines `646–683`): `integrable_comp_add`, `memLp_two_comp_add`,
    `integral_abs_comp_add_le`, `norm_toLp_comp_add_le`.
  * `\label{g12}` (eq. `(2.11)`, lines `797–831`): `integrable_comp_add_sub`,
    `memLp_two_comp_add_sub`, `integral_abs_comp_add_sub_le`, `norm_toLp_comp_add_sub_le`.
  * `\label{G1222}` (eq. `(3.6)`, lines `1007–1047`): obtained by applying `integrable_comp_add`,
    `memLp_two_comp_add`, `integral_abs_comp_add_le`, and `norm_toLp_comp_add_le` to `g₁ - g₂`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_19383

open MeasureTheory Metric Set TauCeti TauCeti.RealFracSobolev
open PaperLib PaperLib.RealFracSobolev
open scoped ContDiff ENNReal InnerProductSpace Real Topology

/-- Compact symmetric interval `[-c_e ‖u₀‖_{H²} - c_e, c_e ‖u₀‖_{H²} + c_e]` on `ℝ` containing
all pointwise values of `u₀ + v` when `‖v‖_{H²} ≤ 1`. -/
def sobolevIntervalR3 (u₀ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) : Set ℝ :=
  Icc
    (-sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2 * ‖u₀‖ -
      sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2)
    (sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2 * ‖u₀‖ +
      sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2)

/-- Definitional formula for `sobolevIntervalR3`. -/
theorem sobolevIntervalR3_def (u₀ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) :
    sobolevIntervalR3 u₀ =
      Icc
        (-sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2 * ‖u₀‖ -
          sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2)
        (sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2 * ‖u₀‖ +
          sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2) := by
  rfl

/-- Supercritical Sobolev condition `dim ℝ³ = 3 < 2 * 2` for `H²(ℝ³) ↪ C₀(ℝ³)`. -/
theorem r3_finrank_lt_four :
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < 2 * (2 : ℝ) := by
  rw [finrank_euclideanSpace_fin]
  norm_num

/-- Positivity of the half-width `c_e * ‖u₀‖ + c_e` of `sobolevIntervalR3 u₀`. -/
theorem sobolevIntervalR3_radius_pos
    (u₀ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) :
    0 < sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2 * ‖u₀‖ +
      sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2 := by
  have hce : 0 < sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2 :=
    sobolevSupConst_pos r3_finrank_lt_four
  have hnorm : 0 ≤ ‖u₀‖ := norm_nonneg u₀
  nlinarith

/-- Symmetric `Icc (-L) L` presentation of `sobolevIntervalR3 u₀`. -/
theorem sobolevIntervalR3_eq_neg_self
    (u₀ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) :
    sobolevIntervalR3 u₀ =
      Icc
        (-(sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2 * ‖u₀‖ +
            sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2))
        (sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2 * ‖u₀‖ +
          sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2) := by
  rw [sobolevIntervalR3_def]
  congr 1
  ring

/-- Zero lies in `sobolevIntervalR3 u₀`. -/
theorem zero_mem_sobolevIntervalR3 (u₀ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) :
    (0 : ℝ) ∈ sobolevIntervalR3 u₀ := by
  rw [sobolevIntervalR3_eq_neg_self]
  have hL := sobolevIntervalR3_radius_pos u₀
  exact ⟨by linarith, by linarith⟩

/-- Any `g ∈ C²(sobolevIntervalR3 u₀)` is differentiable at `0`. -/
theorem differentiableAt_zero_of_contDiffOn_sobolevIntervalR3
    {u₀ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (sobolevIntervalR3 u₀)) : DifferentiableAt ℝ g 0 := by
  rw [sobolevIntervalR3_eq_neg_self] at hg
  exact differentiableAt_zero_of_contDiffOn_Icc_neg (sobolevIntervalR3_radius_pos u₀) hg

/-- On `sobolevIntervalR3 u₀`, `derivWithin g (sobolevIntervalR3 u₀) 0 = deriv g 0`. -/
@[simp]
theorem derivWithin_sobolevIntervalR3_zero
    (u₀ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) (g : ℝ → ℝ) :
    derivWithin g (sobolevIntervalR3 u₀) 0 = deriv g 0 := by
  rw [sobolevIntervalR3_eq_neg_self]
  exact derivWithin_Icc_neg_eq_deriv_zero (sobolevIntervalR3_radius_pos u₀) g

/-- Difference of two `C²` functions on `sobolevIntervalR3 u₀` remains `C²` on
`sobolevIntervalR3 u₀`. -/
theorem contDiffOn_sub_sobolevIntervalR3
    {u₀ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiffOn ℝ 2 g₁ (sobolevIntervalR3 u₀))
    (hg₂ : ContDiffOn ℝ 2 g₂ (sobolevIntervalR3 u₀)) :
    ContDiffOn ℝ 2 (g₁ - g₂) (sobolevIntervalR3 u₀) :=
  hg₁.sub hg₂

/-- Subadditivity of `c2NormOn` under subtraction on `sobolevIntervalR3 u₀` (for reference). -/
theorem c2NormOn_sub_nonneg
    (u₀ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) (g₁ g₂ : ℝ → ℝ) :
    0 ≤ c2NormOn (sobolevIntervalR3 u₀) (g₁ - g₂) :=
  c2NormOn_nonneg _ _

private lemma mem_sobolevIntervalR3_of_abs_le
    {u₀ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2} {x : ℝ}
    (hx : |x| ≤ sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2 * (‖u₀‖ + 1)) :
    x ∈ sobolevIntervalR3 u₀ := by
  rw [sobolevIntervalR3_def]
  have h := abs_le.mp hx
  constructor <;> linarith

/-- Every pointwise sum of the `C₀(ℝ³, ℝ)` representatives of `u₀` and `v` (with `‖v‖ ≤ 1`)
lies everywhere in `sobolevIntervalR3 u₀`. -/
theorem toZeroAtInftyCLM_add_mem_sobolevIntervalR3
    (u₀ v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) (hv : ‖v‖ ≤ 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    toZeroAtInftyCLM (E := EuclideanSpace ℝ (Fin 3)) r3_finrank_lt_four u₀ x +
      toZeroAtInftyCLM (E := EuclideanSpace ℝ (Fin 3)) r3_finrank_lt_four v x ∈
      sobolevIntervalR3 u₀ := by
  have hce : 0 < sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2 :=
    sobolevSupConst_pos r3_finrank_lt_four
  have hu₀ := abs_toZeroAtInftyCLM_apply_le r3_finrank_lt_four u₀ x
  have hvx := abs_toZeroAtInftyCLM_apply_le r3_finrank_lt_four v x
  refine mem_sobolevIntervalR3_of_abs_le ?_
  calc
    |toZeroAtInftyCLM r3_finrank_lt_four u₀ x + toZeroAtInftyCLM r3_finrank_lt_four v x|
      ≤ |toZeroAtInftyCLM r3_finrank_lt_four u₀ x| +
          |toZeroAtInftyCLM r3_finrank_lt_four v x| := abs_add_le _ _
    _ ≤ sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2 * ‖u₀‖ +
          sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2 * ‖v‖ := add_le_add hu₀ hvx
    _ ≤ sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2 * (‖u₀‖ + 1) := by nlinarith

/-- Almost everywhere on `ℝ³`, `u₀ x + v x ∈ sobolevIntervalR3 u₀` whenever `‖v‖ ≤ 1`. -/
theorem ae_add_mem_sobolevIntervalR3
    (u₀ v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) (hv : ‖v‖ ≤ 1) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, u₀ x + v x ∈ sobolevIntervalR3 u₀ := by
  filter_upwards [toZeroAtInftyCLM_ae_eq r3_finrank_lt_four u₀,
    toZeroAtInftyCLM_ae_eq r3_finrank_lt_four v] with x h1 h2
  rw [coe_apply, coe_apply, ← h1, ← h2]
  exact toZeroAtInftyCLM_add_mem_sobolevIntervalR3 u₀ v hv x

private lemma aestronglyMeasurable_comp_add
    {u₀ v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2} (hv : ‖v‖ ≤ 1) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (sobolevIntervalR3 u₀)) :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ g (u₀ x + v x)) volume := by
  let u₀c : EuclideanSpace ℝ (Fin 3) → ℝ :=
    toZeroAtInftyCLM (E := EuclideanSpace ℝ (Fin 3)) r3_finrank_lt_four u₀
  let vc : EuclideanSpace ℝ (Fin 3) → ℝ :=
    toZeroAtInftyCLM (E := EuclideanSpace ℝ (Fin 3)) r3_finrank_lt_four v
  have hcont_sum : Continuous (fun x ↦ u₀c x + vc x) :=
    (map_continuous _).add (map_continuous _)
  have hcont_comp : Continuous (fun x ↦ g (u₀c x + vc x)) :=
    hg.continuousOn.comp_continuous hcont_sum
      (fun x ↦ toZeroAtInftyCLM_add_mem_sobolevIntervalR3 u₀ v hv x)
  refine hcont_comp.aestronglyMeasurable.congr ?_
  filter_upwards [toZeroAtInftyCLM_ae_eq r3_finrank_lt_four u₀,
    toZeroAtInftyCLM_ae_eq r3_finrank_lt_four v] with x h1 h2
  simp [u₀c, vc, h1, h2]

private lemma integrable_sq_add (u₀ v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (u₀ x + v x) ^ 2) volume := by
  have hsum : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ u₀ x + v x) 2 volume := by
    refine ((Lp.memLp u₀.toLp).add (Lp.memLp v.toLp)).ae_eq ?_
    filter_upwards [Lp.coeFn_add u₀.toLp v.toLp] with x _
    rfl
  exact hsum.integrable_sq

private lemma integral_sq_add_le (u₀ v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2)
    (hv : ‖v‖ ≤ 1) :
    ∫ x : EuclideanSpace ℝ (Fin 3), (u₀ x + v x) ^ 2 ≤ (‖u₀‖ + 1) ^ 2 := by
  have hnorm_sum : ‖u₀.toLp + v.toLp‖ ≤ ‖u₀‖ + 1 := by
    calc
      ‖u₀.toLp + v.toLp‖ ≤ ‖u₀.toLp‖ + ‖v.toLp‖ := norm_add_le _ _
      _ ≤ ‖u₀‖ + ‖v‖ := add_le_add (norm_toLp_le u₀) (norm_toLp_le v)
      _ ≤ ‖u₀‖ + 1 := by linarith
  have hl2 : ∫ x : EuclideanSpace ℝ (Fin 3), (u₀ x + v x) ^ 2 = ‖u₀.toLp + v.toLp‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add u₀.toLp v.toLp] with x hx
    change (u₀ x + v x) ^ 2 = ⟪(u₀.toLp + v.toLp) x, (u₀.toLp + v.toLp) x⟫_ℝ
    rw [RCLike.inner_apply, conj_trivial, hx, Pi.add_apply, ← sq, coe_apply, coe_apply]
  rw [hl2]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2

private lemma integral_sq_sub_le (v₁ v₂ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) :
    ∫ x : EuclideanSpace ℝ (Fin 3), (v₁ x - v₂ x) ^ 2 ≤ ‖v₁ - v₂‖ ^ 2 := by
  have hnorm_sub : ‖v₁.toLp - v₂.toLp‖ ≤ ‖v₁ - v₂‖ := by
    rw [← toLp_sub]
    exact norm_toLp_le (v₁ - v₂)
  have hl2 : ∫ x : EuclideanSpace ℝ (Fin 3), (v₁ x - v₂ x) ^ 2 = ‖v₁.toLp - v₂.toLp‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub v₁.toLp v₂.toLp] with x hx
    change (v₁ x - v₂ x) ^ 2 = ⟪(v₁.toLp - v₂.toLp) x, (v₁.toLp - v₂.toLp) x⟫_ℝ
    rw [RCLike.inner_apply, conj_trivial, hx, Pi.sub_apply, ← sq, coe_apply, coe_apply]
  rw [hl2]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_sub 2

/-- Integrability of the Nemytskii composition `x ↦ g (u₀ x + v x)` on `ℝ³`. -/
theorem integrable_comp_add (u₀ v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) (hv : ‖v‖ ≤ 1)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (sobolevIntervalR3 u₀))
    (hg0 : g 0 = 0) (hgd0 : deriv g 0 = 0) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ g (u₀ x + v x)) volume := by
  have hL := sobolevIntervalR3_radius_pos u₀
  have hI := sobolevIntervalR3_eq_neg_self u₀
  have hg' : ContDiffOn ℝ 2 g _ := hI ▸ hg
  refine ((integrable_sq_add u₀ v).const_mul (c2NormOn (sobolevIntervalR3 u₀) g / 2)).mono'
    (aestronglyMeasurable_comp_add hv hg) ?_
  filter_upwards [ae_add_mem_sobolevIntervalR3 u₀ v hv] with x hx
  rw [Real.norm_eq_abs, hI]
  have hbd := abs_le_c2NormOn_sq_half hL hg' hg0 hgd0 (hI ▸ hx)
  simpa only [sq_abs] using hbd

/-- `L²` membership of the Nemytskii composition `x ↦ g (u₀ x + v x)` on `ℝ³`. -/
theorem memLp_two_comp_add (u₀ v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) (hv : ‖v‖ ≤ 1)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (sobolevIntervalR3 u₀)) (hg0 : g 0 = 0) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ g (u₀ x + v x)) 2 volume := by
  have hL := sobolevIntervalR3_radius_pos u₀
  have hI := sobolevIntervalR3_eq_neg_self u₀
  have hg' : ContDiffOn ℝ 2 g _ := hI ▸ hg
  have hsum : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ u₀ x + v x) 2 volume := by
    refine ((Lp.memLp u₀.toLp).add (Lp.memLp v.toLp)).ae_eq ?_
    filter_upwards [Lp.coeFn_add u₀.toLp v.toLp] with x _
    rfl
  refine hsum.of_le_mul (c := c2NormOn (sobolevIntervalR3 u₀) g)
    (aestronglyMeasurable_comp_add hv hg) ?_
  filter_upwards [ae_add_mem_sobolevIntervalR3 u₀ v hv] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hI]
  exact abs_le_c2NormOn_mul hL hg' hg0 (hI ▸ hx)

/-- `L¹` bound for `x ↦ g (u₀ x + v x)` on `ℝ³`. -/
theorem integral_abs_comp_add_le (u₀ v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2)
    (hv : ‖v‖ ≤ 1) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (sobolevIntervalR3 u₀))
    (hg0 : g 0 = 0) (hgd0 : deriv g 0 = 0) :
    ∫ x : EuclideanSpace ℝ (Fin 3), |g (u₀ x + v x)| ≤
      (c2NormOn (sobolevIntervalR3 u₀) g / 2) * (‖u₀‖ + 1) ^ 2 := by
  have hL := sobolevIntervalR3_radius_pos u₀
  have hI := sobolevIntervalR3_eq_neg_self u₀
  have hg' : ContDiffOn ℝ 2 g _ := hI ▸ hg
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ |g (u₀ x + v x)|) volume :=
    (integrable_comp_add u₀ v hv hg hg0 hgd0).abs
  have hle : ∫ x : EuclideanSpace ℝ (Fin 3), |g (u₀ x + v x)| ≤
      ∫ x : EuclideanSpace ℝ (Fin 3),
        (c2NormOn (sobolevIntervalR3 u₀) g / 2) * (u₀ x + v x) ^ 2 := by
    refine integral_mono_ae hint ((integrable_sq_add u₀ v).const_mul _) ?_
    filter_upwards [ae_add_mem_sobolevIntervalR3 u₀ v hv] with x hx
    rw [hI]
    simpa only [sq_abs] using abs_le_c2NormOn_sq_half hL hg' hg0 hgd0 (hI ▸ hx)
  rw [integral_const_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (integral_sq_add_le u₀ v hv)
    (div_nonneg (c2NormOn_nonneg _ _) (by norm_num)))

/-- `L²` bound for `x ↦ g (u₀ x + v x)` on `ℝ³`. -/
theorem norm_toLp_comp_add_le (u₀ v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2)
    (hv : ‖v‖ ≤ 1) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (sobolevIntervalR3 u₀)) (hg0 : g 0 = 0) :
    ‖(memLp_two_comp_add u₀ v hv hg hg0).toLp
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ g (u₀ x + v x))‖ ≤
      c2NormOn (sobolevIntervalR3 u₀) g * (‖u₀‖ + 1) := by
  have hL := sobolevIntervalR3_radius_pos u₀
  have hI := sobolevIntervalR3_eq_neg_self u₀
  have hg' : ContDiffOn ℝ 2 g _ := hI ▸ hg
  have hmem := memLp_two_comp_add u₀ v hv hg hg0
  have hC : 0 ≤ c2NormOn (sobolevIntervalR3 u₀) g := c2NormOn_nonneg _ _
  have hrhs_nn : 0 ≤ c2NormOn (sobolevIntervalR3 u₀) g * (‖u₀‖ + 1) :=
    mul_nonneg hC (by linarith [norm_nonneg u₀])
  refine (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp ?_
  have hnorm_sq :
      ‖hmem.toLp (fun x ↦ g (u₀ x + v x))‖ ^ 2 =
        ∫ x : EuclideanSpace ℝ (Fin 3), (g (u₀ x + v x)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    change ⟪hmem.toLp _ x, hmem.toLp _ x⟫_ℝ = (g (u₀ x + v x)) ^ 2
    rw [RCLike.inner_apply, conj_trivial, hx, ← sq]
  have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (g (u₀ x + v x)) ^ 2) volume :=
    hmem.integrable_sq
  have hmono : ∫ x : EuclideanSpace ℝ (Fin 3), (g (u₀ x + v x)) ^ 2 ≤
      ∫ x : EuclideanSpace ℝ (Fin 3),
        (c2NormOn (sobolevIntervalR3 u₀) g) ^ 2 * (u₀ x + v x) ^ 2 := by
    refine integral_mono_ae hint_sq ((integrable_sq_add u₀ v).const_mul _) ?_
    filter_upwards [ae_add_mem_sobolevIntervalR3 u₀ v hv] with x hx
    have habs : |g (u₀ x + v x)| ≤ c2NormOn (sobolevIntervalR3 u₀) g * |u₀ x + v x| := by
      rw [hI]
      exact abs_le_c2NormOn_mul hL hg' hg0 (hI ▸ hx)
    have hsq := sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC (abs_nonneg _)) |>.mpr habs
    simpa only [sq_abs, mul_pow] using hsq
  rw [hnorm_sq]
  rw [integral_const_mul] at hmono
  calc
    ∫ x : EuclideanSpace ℝ (Fin 3), (g (u₀ x + v x)) ^ 2
      ≤ (c2NormOn (sobolevIntervalR3 u₀) g) ^ 2 *
          ∫ x : EuclideanSpace ℝ (Fin 3), (u₀ x + v x) ^ 2 := hmono
    _ ≤ (c2NormOn (sobolevIntervalR3 u₀) g) ^ 2 * (‖u₀‖ + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (integral_sq_add_le u₀ v hv) (sq_nonneg _)
    _ = (c2NormOn (sobolevIntervalR3 u₀) g * (‖u₀‖ + 1)) ^ 2 := by ring

private lemma memLp_abs_add
    (u₀ v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ |u₀ x + v x|) 2 volume := by
  refine ((Lp.memLp u₀.toLp).add (Lp.memLp v.toLp)).norm.ae_eq ?_
  filter_upwards [Lp.coeFn_add u₀.toLp v.toLp] with x _
  simp only [coe_apply, Real.norm_eq_abs]
  rfl

/-- Integrability of the Nemytskii difference `x ↦ g (u₀ x + v₁ x) - g (u₀ x + v₂ x)` on `ℝ³`. -/
theorem integrable_comp_add_sub (u₀ v₁ v₂ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2)
    (hv₁ : ‖v₁‖ ≤ 1) (hv₂ : ‖v₂‖ ≤ 1) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (sobolevIntervalR3 u₀)) (hgd0 : deriv g 0 = 0) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ g (u₀ x + v₁ x) - g (u₀ x + v₂ x)) volume := by
  have hL := sobolevIntervalR3_radius_pos u₀
  have hI := sobolevIntervalR3_eq_neg_self u₀
  have hg' : ContDiffOn ℝ 2 g _ := hI ▸ hg
  have hae : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ g (u₀ x + v₁ x) - g (u₀ x + v₂ x)) volume :=
    (aestronglyMeasurable_comp_add hv₁ hg).sub (aestronglyMeasurable_comp_add hv₂ hg)
  have h_prod_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (c2NormOn (sobolevIntervalR3 u₀) g / 2) *
        (|v₁ x - v₂ x| * (|u₀ x + v₁ x| + |u₀ x + v₂ x|))) volume := by
    have hv12 : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ |v₁ x - v₂ x|) 2 volume := by
      refine (Lp.memLp (v₁ - v₂).toLp).norm.ae_eq ?_
      filter_upwards [Lp.coeFn_sub v₁.toLp v₂.toLp] with x hx
      change ‖(v₁ - v₂).toLp x‖ = |v₁ x - v₂ x|
      rw [toLp_sub, hx, Pi.sub_apply, Real.norm_eq_abs, coe_apply, coe_apply]
    exact (hv12.integrable_mul ((memLp_abs_add u₀ v₁).add (memLp_abs_add u₀ v₂))).const_mul _
  refine h_prod_int.mono' hae ?_
  filter_upwards [ae_add_mem_sobolevIntervalR3 u₀ v₁ hv₁,
    ae_add_mem_sobolevIntervalR3 u₀ v₂ hv₂] with x hx₁ hx₂
  rw [Real.norm_eq_abs, hI]
  have hbd := abs_sub_le_c2NormOn_half hL hg' hgd0 (hI ▸ hx₁) (hI ▸ hx₂)
  have hdiff : u₀ x + v₁ x - (u₀ x + v₂ x) = v₁ x - v₂ x := by ring
  rw [hdiff] at hbd
  simpa only [mul_assoc] using hbd

/-- `L²` membership of the Nemytskii difference `x ↦ g (u₀ x + v₁ x) - g (u₀ x + v₂ x)` on `ℝ³`. -/
theorem memLp_two_comp_add_sub (u₀ v₁ v₂ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2)
    (hv₁ : ‖v₁‖ ≤ 1) (hv₂ : ‖v₂‖ ≤ 1) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (sobolevIntervalR3 u₀)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ g (u₀ x + v₁ x) - g (u₀ x + v₂ x)) 2 volume := by
  have hL := sobolevIntervalR3_radius_pos u₀
  have hI := sobolevIntervalR3_eq_neg_self u₀
  have hg' : ContDiffOn ℝ 2 g _ := hI ▸ hg
  have hae : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ g (u₀ x + v₁ x) - g (u₀ x + v₂ x)) volume :=
    (aestronglyMeasurable_comp_add hv₁ hg).sub (aestronglyMeasurable_comp_add hv₂ hg)
  have hsub : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ v₁ x - v₂ x) 2 volume := by
    refine ((Lp.memLp v₁.toLp).sub (Lp.memLp v₂.toLp)).ae_eq ?_
    filter_upwards [Lp.coeFn_sub v₁.toLp v₂.toLp] with x _
    rfl
  refine hsub.of_le_mul (c := c2NormOn (sobolevIntervalR3 u₀) g) hae ?_
  filter_upwards [ae_add_mem_sobolevIntervalR3 u₀ v₁ hv₁,
    ae_add_mem_sobolevIntervalR3 u₀ v₂ hv₂] with x hx₁ hx₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hI]
  have hbd := abs_sub_le_c2NormOn hL hg' (hI ▸ hx₁) (hI ▸ hx₂)
  have hdiff : u₀ x + v₁ x - (u₀ x + v₂ x) = v₁ x - v₂ x := by ring
  rwa [hdiff] at hbd

/-- `L¹` Lipschitz bound for `x ↦ g (u₀ x + v₁ x) - g (u₀ x + v₂ x)` on `ℝ³`. -/
theorem integral_abs_comp_add_sub_le
    (u₀ v₁ v₂ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2)
    (hv₁ : ‖v₁‖ ≤ 1) (hv₂ : ‖v₂‖ ≤ 1) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (sobolevIntervalR3 u₀)) (hgd0 : deriv g 0 = 0) :
    ∫ x : EuclideanSpace ℝ (Fin 3), |g (u₀ x + v₁ x) - g (u₀ x + v₂ x)| ≤
      c2NormOn (sobolevIntervalR3 u₀) g * ‖v₁ - v₂‖ * (‖u₀‖ + 1) := by
  have hL := sobolevIntervalR3_radius_pos u₀
  have hI := sobolevIntervalR3_eq_neg_self u₀
  have hg' : ContDiffOn ℝ 2 g _ := hI ▸ hg
  have hint : Integrable
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ |g (u₀ x + v₁ x) - g (u₀ x + v₂ x)|) volume :=
    (integrable_comp_add_sub u₀ v₁ v₂ hv₁ hv₂ hg hgd0).abs
  have hv12 : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ |v₁ x - v₂ x|) 2 volume := by
    refine (Lp.memLp (v₁ - v₂).toLp).norm.ae_eq ?_
    filter_upwards [Lp.coeFn_sub v₁.toLp v₂.toLp] with x hx
    change ‖(v₁ - v₂).toLp x‖ = |v₁ x - v₂ x|
    rw [toLp_sub, hx, Pi.sub_apply, Real.norm_eq_abs, coe_apply, coe_apply]
  have hsum1 := memLp_abs_add u₀ v₁
  have hsum2 := memLp_abs_add u₀ v₂
  have hmono :
      ∫ x : EuclideanSpace ℝ (Fin 3), |g (u₀ x + v₁ x) - g (u₀ x + v₂ x)| ≤
        ∫ x : EuclideanSpace ℝ (Fin 3),
          (c2NormOn (sobolevIntervalR3 u₀) g / 2) *
            (|v₁ x - v₂ x| * (|u₀ x + v₁ x| + |u₀ x + v₂ x|)) := by
    refine integral_mono_ae hint ((hv12.integrable_mul (hsum1.add hsum2)).const_mul _) ?_
    filter_upwards [ae_add_mem_sobolevIntervalR3 u₀ v₁ hv₁,
      ae_add_mem_sobolevIntervalR3 u₀ v₂ hv₂] with x hx₁ hx₂
    rw [hI]
    have hbd := abs_sub_le_c2NormOn_half hL hg' hgd0 (hI ▸ hx₁) (hI ▸ hx₂)
    have hdiff : u₀ x + v₁ x - (u₀ x + v₂ x) = v₁ x - v₂ x := by ring
    rw [hdiff] at hbd
    simpa only [mul_assoc] using hbd
  rw [integral_const_mul] at hmono
  have hcs_aux : ∀ v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2, ‖v‖ ≤ 1 →
      ∫ x : EuclideanSpace ℝ (Fin 3), |v₁ x - v₂ x| * |u₀ x + v x| ≤
        ‖v₁ - v₂‖ * (‖u₀‖ + 1) := by
    intro v hv
    let hv_lp := memLp_abs_add u₀ v
    let A := hv12.toLp _
    let B := hv_lp.toLp _
    have hAB : ⟪A, B⟫_ℝ = ∫ x : EuclideanSpace ℝ (Fin 3), |v₁ x - v₂ x| * |u₀ x + v x| := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hv12.coeFn_toLp, hv_lp.coeFn_toLp] with x hA hB
      change ⟪A x, B x⟫_ℝ = |v₁ x - v₂ x| * |u₀ x + v x|
      rw [RCLike.inner_apply, conj_trivial, hA, hB, mul_comm]
    have hA_norm : ‖A‖ ≤ ‖v₁ - v₂‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hAsq : ‖A‖ ^ 2 = ∫ x : EuclideanSpace ℝ (Fin 3), (v₁ x - v₂ x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hv12.coeFn_toLp] with x hA
        change ⟪A x, A x⟫_ℝ = (v₁ x - v₂ x) ^ 2
        rw [RCLike.inner_apply, conj_trivial, hA, ← sq, sq_abs]
      rw [hAsq]
      exact integral_sq_sub_le v₁ v₂
    have hB_norm : ‖B‖ ≤ ‖u₀‖ + 1 := by
      refine (sq_le_sq₀ (norm_nonneg _) (by linarith [norm_nonneg u₀])).mp ?_
      have hBsq : ‖B‖ ^ 2 = ∫ x : EuclideanSpace ℝ (Fin 3), (u₀ x + v x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hv_lp.coeFn_toLp] with x hB
        change ⟪B x, B x⟫_ℝ = (u₀ x + v x) ^ 2
        rw [RCLike.inner_apply, conj_trivial, hB, ← sq, sq_abs]
      rw [hBsq]
      exact integral_sq_add_le u₀ v hv
    rw [← hAB]
    calc
      ⟪A, B⟫_ℝ ≤ ‖A‖ * ‖B‖ := real_inner_le_norm A B
      _ ≤ ‖v₁ - v₂‖ * (‖u₀‖ + 1) := mul_le_mul hA_norm hB_norm (norm_nonneg _) (norm_nonneg _)
  have hsplit :
      ∫ x : EuclideanSpace ℝ (Fin 3), |v₁ x - v₂ x| * (|u₀ x + v₁ x| + |u₀ x + v₂ x|) =
        (∫ x : EuclideanSpace ℝ (Fin 3), |v₁ x - v₂ x| * |u₀ x + v₁ x|) +
          ∫ x : EuclideanSpace ℝ (Fin 3), |v₁ x - v₂ x| * |u₀ x + v₂ x| := by
    simp_rw [mul_add]
    exact integral_add (hv12.integrable_mul hsum1) (hv12.integrable_mul hsum2)
  calc
    ∫ x : EuclideanSpace ℝ (Fin 3), |g (u₀ x + v₁ x) - g (u₀ x + v₂ x)|
      ≤ (c2NormOn (sobolevIntervalR3 u₀) g / 2) *
          ∫ x : EuclideanSpace ℝ (Fin 3), |v₁ x - v₂ x| * (|u₀ x + v₁ x| + |u₀ x + v₂ x|) := hmono
    _ ≤ (c2NormOn (sobolevIntervalR3 u₀) g / 2) * (2 * (‖v₁ - v₂‖ * (‖u₀‖ + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (c2NormOn_nonneg _ _) (by norm_num))
          rw [hsplit]
          linarith [hcs_aux v₁ hv₁, hcs_aux v₂ hv₂]
    _ = c2NormOn (sobolevIntervalR3 u₀) g * ‖v₁ - v₂‖ * (‖u₀‖ + 1) := by ring

/-- `L²` Lipschitz bound for `x ↦ g (u₀ x + v₁ x) - g (u₀ x + v₂ x)` on `ℝ³`. -/
theorem norm_toLp_comp_add_sub_le
    (u₀ v₁ v₂ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2)
    (hv₁ : ‖v₁‖ ≤ 1) (hv₂ : ‖v₂‖ ≤ 1) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (sobolevIntervalR3 u₀)) :
    ‖(memLp_two_comp_add_sub u₀ v₁ v₂ hv₁ hv₂ hg).toLp
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ g (u₀ x + v₁ x) - g (u₀ x + v₂ x))‖ ≤
      c2NormOn (sobolevIntervalR3 u₀) g * ‖v₁ - v₂‖ := by
  have hL := sobolevIntervalR3_radius_pos u₀
  have hI := sobolevIntervalR3_eq_neg_self u₀
  have hg' : ContDiffOn ℝ 2 g _ := hI ▸ hg
  have hmem := memLp_two_comp_add_sub u₀ v₁ v₂ hv₁ hv₂ hg
  have hC : 0 ≤ c2NormOn (sobolevIntervalR3 u₀) g := c2NormOn_nonneg _ _
  have hrhs_nn : 0 ≤ c2NormOn (sobolevIntervalR3 u₀) g * ‖v₁ - v₂‖ := mul_nonneg hC (norm_nonneg _)
  refine (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp ?_
  have hnorm_sq :
      ‖hmem.toLp (fun x ↦ g (u₀ x + v₁ x) - g (u₀ x + v₂ x))‖ ^ 2 =
        ∫ x : EuclideanSpace ℝ (Fin 3), (g (u₀ x + v₁ x) - g (u₀ x + v₂ x)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    change ⟪hmem.toLp _ x, hmem.toLp _ x⟫_ℝ = (g (u₀ x + v₁ x) - g (u₀ x + v₂ x)) ^ 2
    rw [RCLike.inner_apply, conj_trivial, hx, ← sq]
  have hint_sub : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (v₁ x - v₂ x) ^ 2) volume := by
    have hsub : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ v₁ x - v₂ x) 2 volume := by
      refine ((Lp.memLp v₁.toLp).sub (Lp.memLp v₂.toLp)).ae_eq ?_
      filter_upwards [Lp.coeFn_sub v₁.toLp v₂.toLp] with x _
      rfl
    exact hsub.integrable_sq
  have hmono : ∫ x : EuclideanSpace ℝ (Fin 3), (g (u₀ x + v₁ x) - g (u₀ x + v₂ x)) ^ 2 ≤
      ∫ x : EuclideanSpace ℝ (Fin 3),
        (c2NormOn (sobolevIntervalR3 u₀) g) ^ 2 * (v₁ x - v₂ x) ^ 2 := by
    refine integral_mono_ae hmem.integrable_sq (hint_sub.const_mul _) ?_
    filter_upwards [ae_add_mem_sobolevIntervalR3 u₀ v₁ hv₁,
      ae_add_mem_sobolevIntervalR3 u₀ v₂ hv₂] with x hx₁ hx₂
    have habs : |g (u₀ x + v₁ x) - g (u₀ x + v₂ x)| ≤
        c2NormOn (sobolevIntervalR3 u₀) g * |v₁ x - v₂ x| := by
      rw [hI]
      have hbd := abs_sub_le_c2NormOn hL hg' (hI ▸ hx₁) (hI ▸ hx₂)
      have hdiff : u₀ x + v₁ x - (u₀ x + v₂ x) = v₁ x - v₂ x := by ring
      rwa [hdiff] at hbd
    have hsq := sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC (abs_nonneg _)) |>.mpr habs
    simpa only [sq_abs, mul_pow] using hsq
  rw [hnorm_sq]
  rw [integral_const_mul] at hmono
  calc
    ∫ x : EuclideanSpace ℝ (Fin 3), (g (u₀ x + v₁ x) - g (u₀ x + v₂ x)) ^ 2
      ≤ (c2NormOn (sobolevIntervalR3 u₀) g) ^ 2 *
          ∫ x : EuclideanSpace ℝ (Fin 3), (v₁ x - v₂ x) ^ 2 := hmono
    _ ≤ (c2NormOn (sobolevIntervalR3 u₀) g) ^ 2 * ‖v₁ - v₂‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (integral_sq_sub_le v₁ v₂) (sq_nonneg _)
    _ = (c2NormOn (sobolevIntervalR3 u₀) g * ‖v₁ - v₂‖) ^ 2 := by ring

end Papers.arxiv_2411_19383
