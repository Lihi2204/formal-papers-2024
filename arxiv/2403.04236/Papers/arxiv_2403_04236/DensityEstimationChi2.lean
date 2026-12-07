module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Hui Lan, Vasilis Syrgkanis,
   Mengdi Wang, Masatoshi Uehara, "Regularized DeepIV with Model Selection", arXiv:2403.04236
   (v1), https://arxiv.org/abs/2403.04236v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2403_04236.Preliminaries

import PaperLib.Probability.EmpiricalProcess.Localization
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Conditional $\chi^2$-MLE Rates and Operator Error

Non-asymptotic convergence rates and conditional expectation operator error bounds for Stage-1
conditional density estimation via conditional $\chi^2$-MLE from Section 6 (Remark 11),
Appendix B, and Appendix G.2 of Li, Lan, Syrgkanis, Wang, and Uehara (`arXiv:2403.04236v1`).

## Main definitions

- `condDensitySqNorm`: fiberwise squared $L^2(\mu_X)$ norm $z \mapsto \int g(x \mid z)^2 \, d\mu_X$.
- `condL2DensitySq`: expected squared conditional $L^2(\mu_X)$ density discrepancy.
- `condL1DensitySq`: expected squared conditional $L^1(\mu_X)$ density discrepancy.

## Main results

- `popChi2MLERisk_sub_eq`: exact population $\chi^2$-MLE excess-risk identity.
- `condL1DensitySq_le_measureReal_mul_condL2DensitySq`: Cauchy–Schwarz comparison between
  `condL1DensitySq` and `condL2DensitySq`.
- `chi2MLE_l2_good_subset`, `chi2MLE_l1_sq_good_subset`: measurable Stage-1 good events and
  complement tail bounds.
- `chi2MLE_l2_convergence`, `chi2MLE_l2_convergence_compl_le`, `chi2MLE_l1_sq_convergence`:
  high-probability conditional $\chi^2$-MLE density convergence rates without lower bounds on $g_0$.
- `chi2MLE_operator_l2_error_of_l2`, `chi2MLE_operator_l2_error`: deterministic and
  high-probability $L^2(P_Z)$ operator error bounds.

## References

- Zihao Li, Hui Lan, Vasilis Syrgkanis, Mengdi Wang, and Masatoshi Uehara,
  *Regularized DeepIV with Model Selection*, `arXiv:2403.04236v1` (2024), Section 6 (Remark 11),
  Appendix B, and Appendix G.2.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2403_04236

/-! ### Private Helpers -/

section PrivateHelpers

private lemma quad_rate_bound {x a b : ℝ} (h : x ^ 2 ≤ a * x + b) : x ^ 2 ≤ a ^ 2 + 2 * b := by
  nlinarith [sq_nonneg (x - a)]

private lemma abs_sub_le_of_nonneg_le {a b C : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (haC : a ≤ C) (hbC : b ≤ C) : |a - b| ≤ C := abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_sq_le_of_abs_le {a C : ℝ} (h : |a| ≤ C) : |a ^ 2| ≤ C ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all μ fun x ↦ Real.norm_eq_abs _ ▸ hC x)

private lemma memLp_two_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all μ fun x ↦ Real.norm_eq_abs _ ▸ hC x)

private lemma linear_localized_tail_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {ℱ : Set (α → ℝ)} {C_G δ : ℝ}
    (hCG : 0 < C_G) (hsep : HasCountablePointwiseDense ℱ) (hm : ∀ f ∈ ℱ, Measurable f)
    (hb : ∀ f ∈ ℱ, ∀ x, 0 ≤ f x ∧ f x ≤ C_G) (hc : IsCriticalRadius μ n ℱ δ) :
    (Measure.pi fun _ : Fin n ↦ μ).real { ω | ∃ f ∈ symmStarHull ℱ,
      |empiricalExpectation ω f - ∫ x, f x ∂μ| > 9 * δ * max δ (l2Norm μ f) } ≤
      Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ ^ 2) := by
  simpa only [one_mul, mul_one, show (9 : ℝ) * (2 * C_G) = 18 * C_G by ring] using
    measureReal_iSup_linear_localized_le μ hn (fun _ hγ _ hf ↦ smul_mem_symmStarHull hγ hf)
      (hasCountablePointwiseDense_symmStarHull hsep) (fun _ hf ↦ measurable_of_mem_symmStarHull hm
        hf) (B := 2 * C_G) (by positivity) (fun _ hf x ↦ abs_le_of_mem_symmStarHull (B := C_G)
        (fun f hf y ↦ (abs_of_nonneg (hb f hf y).1).symm ▸ (hb f hf y).2) hf x)
      (a := fun _ ↦ (1 : ℝ)) measurable_const (M := 1) one_pos (fun _ ↦ by norm_num) hc

private lemma measurableSet_symmStarHull_linear_good {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} {ℱ : Set (α → ℝ)} {B δ : ℝ}
    (hsep : HasCountablePointwiseDense ℱ) (hm : ∀ f ∈ ℱ, Measurable f)
    (hb : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B) :
    MeasurableSet { ω : Fin n → α | ∀ f ∈ symmStarHull ℱ,
      |empiricalExpectation ω f - ∫ x, f x ∂μ| ≤ 9 * δ * max δ (l2Norm μ f) } := by
  obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hasCountablePointwiseDense_symmStarHull hsep
  have hm' : ∀ f ∈ symmStarHull ℱ, Measurable f := fun _ hf ↦ measurable_of_mem_symmStarHull hm hf
  have hb' : ∀ f ∈ symmStarHull ℱ, ∀ x, |f x| ≤ 2 * B :=
    fun _ hf x ↦ abs_le_of_mem_symmStarHull hb hf x
  have heq : { ω : Fin n → α | ∀ f ∈ symmStarHull ℱ,
        |empiricalExpectation ω f - ∫ x, f x ∂μ| ≤ 9 * δ * max δ (l2Norm μ f) } =
      ⋂ f ∈ 𝒟, { ω : Fin n → α |
        |empiricalExpectation ω f - ∫ x, f x ∂μ| ≤ 9 * δ * max δ (l2Norm μ f) } := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hω f hf ↦ hω f (hsub hf), fun hω f hf ↦ ?_⟩
    obtain ⟨u, hu, hu_lim⟩ := hlim f hf
    have hemp_lim : Tendsto (fun k ↦ empiricalExpectation ω (u k)) atTop
        (𝓝 (empiricalExpectation ω f)) := by
      simp_rw [empiricalExpectation_def]
      exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ hu_lim (ω i))
    have hint_lim : Tendsto (fun k ↦ ∫ x, u k x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * B)
        (fun k ↦ (hm' _ (hsub (hu k))).aestronglyMeasurable) (integrable_const _)
        (fun k ↦ ae_of_all μ fun x ↦ Real.norm_eq_abs _ ▸ hb' _ (hsub (hu k)) x)
        (ae_of_all μ hu_lim)
    have hl2_lim : Tendsto (fun k ↦ l2Norm μ (u k)) atTop (𝓝 (l2Norm μ f)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp <|
        tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * B) ^ 2)
          (fun k ↦ ((hm' _ (hsub (hu k))).pow_const 2).aestronglyMeasurable)
          (integrable_const _) (fun k ↦ ae_of_all μ fun x ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hb' _ (hsub (hu k)) x) 2)
          (ae_of_all μ fun x ↦ (hu_lim x).pow 2)
    exact le_of_tendsto_of_tendsto (hemp_lim.sub hint_lim).abs
      ((tendsto_const_nhds.max hl2_lim).const_mul (9 * δ))
      (Eventually.of_forall fun k ↦ hω _ (hu k))
  rw [heq]
  exact MeasurableSet.biInter hcnt fun f hf ↦ measurableSet_le
    (continuous_abs.measurable.comp ((measurable_empiricalExpectation (hm' f (hsub hf))).sub
      measurable_const)) measurable_const

section DensityHelpers

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

private lemma meas_x {μX : Measure 𝒳} {g : 𝒳 → 𝒵 → ℝ} (hg : IsCondDensity μX g) (z : 𝒵) :
    Measurable (fun x ↦ g x z) := hg.measurable.comp measurable_prodMk_right

private lemma nonempty_of_isCondDensity {μX : Measure 𝒳} (PZ : Measure 𝒵) [IsProbabilityMeasure PZ]
    {g : 𝒳 → 𝒵 → ℝ} (hg : IsCondDensity μX g) : Nonempty 𝒳 ∧ Nonempty 𝒵 := by
  have ⟨z₀⟩ : Nonempty 𝒵 := by_contra fun h ↦ zero_ne_one (α := ℝ≥0∞)
    (by simpa [univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)] using measure_univ (μ := PZ))
  exact ⟨by_contra fun h ↦ by
    have := not_nonempty_iff.mp h
    exact zero_ne_one (α := ℝ) (by simpa [integral_of_isEmpty] using hg.integral_eq_one z₀), ⟨z₀⟩⟩

private lemma pos_of_isCondDensity_le {μX : Measure 𝒳} (PZ : Measure 𝒵) [IsProbabilityMeasure PZ]
    {g : 𝒳 → 𝒵 → ℝ} {C : ℝ} (hg : IsCondDensity μX g) (hC : ∀ x z, g x z ≤ C) : 0 < C := by
  obtain ⟨_, ⟨z₀⟩⟩ := nonempty_of_isCondDensity PZ hg; by_contra hle; push Not at hle
  have hi := hg.integral_eq_one z₀
  rw [show (fun x ↦ g x z₀) = 0 from funext fun x ↦ le_antisymm ((hC x z₀).trans hle)
    (hg.nonneg x z₀)] at hi; simp at hi

private lemma integrable_sq_condDensity {μX : Measure 𝒳} {g : 𝒳 → 𝒵 → ℝ} {C_G : ℝ}
    (hg : IsCondDensity μX g) (hg_ub : ∀ x z, g x z ≤ C_G) (z : 𝒵) :
    Integrable (fun x ↦ (g x z) ^ 2) μX :=
  ((hg.integrable z).const_mul C_G).mono' ((meas_x hg z).pow_const 2).aestronglyMeasurable
    (ae_of_all μX fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (hg_ub x z) (hg.nonneg x z))

private lemma integrable_sq_sub_condDensity_x {μX : Measure 𝒳} {g₁ g₂ : 𝒳 → 𝒵 → ℝ} {C_G : ℝ}
    (hg₁ : IsCondDensity μX g₁) (hg₂ : IsCondDensity μX g₂)
    (hb₁ : ∀ x z, g₁ x z ≤ C_G) (hb₂ : ∀ x z, g₂ x z ≤ C_G) (z : 𝒵) :
    Integrable (fun x ↦ (g₁ x z - g₂ x z) ^ 2) μX :=
  ((integrable_sq_condDensity hg₁ hb₁ z).add (integrable_sq_condDensity hg₂ hb₂ z)).mono'
    (((meas_x hg₁ z).sub (meas_x hg₂ z)).pow_const 2).aestronglyMeasurable (ae_of_all μX fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
      nlinarith [hg₁.nonneg x z, hg₂.nonneg x z])

private lemma abs_condExpFn_sub_le (μX : Measure 𝒳) {g₀ gHat : 𝒳 → 𝒵 → ℝ} {M : ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat) {h : 𝒳 → ℝ} (hh : Measurable h)
    (hh_bdd : ∀ x, |h x| ≤ M) (z : 𝒵) : |condExpFn μX gHat h z - condExpFn μX g₀ h z| ≤ 2 * M := by
  linarith [abs_sub (condExpFn μX gHat h z) (condExpFn μX g₀ h z),
    abs_condExpFn_le μX hgHat hh hh_bdd z, abs_condExpFn_le μX hg₀ hh hh_bdd z]

private lemma integrable_mul_prod_of_jointXZ (μX : Measure 𝒳) (PZ : Measure 𝒵) {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {f : 𝒳 × 𝒵 → ℝ} (hf : Integrable f (jointXZMeasure μX PZ g₀)) :
    Integrable (fun p : 𝒳 × 𝒵 ↦ g₀ p.1 p.2 * f p) (μX.prod PZ) :=
  ((integrable_withDensity_iff hg₀.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp (jointXZMeasure_def μX PZ g₀ ▸ hf)).congr
    (ae_of_all _ fun p ↦ by
      dsimp only [Function.uncurry]; rw [ENNReal.toReal_ofReal (hg₀.nonneg p.1 p.2), mul_comm])

variable (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]

private lemma integrable_prod_right_of_jointXZ {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀)
    {f : 𝒳 × 𝒵 → ℝ} (hf : Integrable f (jointXZMeasure μX PZ g₀)) :
    Integrable (fun z ↦ ∫ x, g₀ x z * f (x, z) ∂μX) PZ := by
  simpa using (integrable_mul_prod_of_jointXZ μX PZ hg₀ hf).integral_prod_right

private lemma integrable_sq_sub_fiber {g₁ g₂ : 𝒳 → 𝒵 → ℝ} {C_G : ℝ}
    (hg₁ : IsCondDensity μX g₁) (hg₂ : IsCondDensity μX g₂)
    (hb₁ : ∀ x z, g₁ x z ≤ C_G) (hb₂ : ∀ x z, g₂ x z ≤ C_G) :
    Integrable (fun z ↦ ∫ x, (g₁ x z - g₂ x z) ^ 2 ∂μX) PZ := by
  refine integrable_of_abs_le ((hg₁.measurable.sub hg₂.measurable).pow_const
    2).stronglyMeasurable.integral_prod_left.measurable (C := 2 * C_G) fun z ↦ ?_
  rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hadd : Integrable (fun x ↦ g₁ x z + g₂ x z) μX := (hg₁.integrable z).add (hg₂.integrable z)
  exact (integral_mono (integrable_sq_sub_condDensity_x hg₁ hg₂ hb₁ hb₂ z) (hadd.const_mul C_G)
    fun x ↦ by nlinarith [hg₁.nonneg x z, hg₂.nonneg x z, hb₁ x z, hb₂ x z]).trans_eq
    (by rw [integral_const_mul, integral_add (hg₁.integrable z) (hg₂.integrable z),
      hg₁.integral_eq_one z, hg₂.integral_eq_one z]; ring)

private lemma l2Norm_sq_sub_le_mul_condL2 {g₀ g₁ g₂ : 𝒳 → 𝒵 → ℝ} {C_G : ℝ}
    (hg₀ : IsCondDensity μX g₀) (hg₁ : IsCondDensity μX g₁) (hg₂ : IsCondDensity μX g₂)
    (hb₀ : ∀ x z, g₀ x z ≤ C_G) (hb₁ : ∀ x z, g₁ x z ≤ C_G) (hb₂ : ∀ x z, g₂ x z ≤ C_G) :
    (l2Norm (jointXZMeasure μX PZ g₀) (fun p ↦ g₁ p.1 p.2 - g₂ p.1 p.2)) ^ 2 ≤
      C_G * ∫ z, ∫ x, (g₁ x z - g₂ x z) ^ 2 ∂μX ∂PZ := by
  have hsq : Integrable (fun p : 𝒳 × 𝒵 ↦ (g₁ p.1 p.2 - g₂ p.1 p.2) ^ 2) (jointXZMeasure μX PZ g₀) :=
    integrable_jointXZMeasure_of_bdd μX PZ hg₀ ((hg₁.measurable.sub hg₂.measurable).pow_const 2)
      fun p ↦ abs_sq_le_of_abs_le (abs_sub_le_of_nonneg_le (hg₁.nonneg p.1 p.2) (hg₂.nonneg p.1 p.2)
        (hb₁ p.1 p.2) (hb₂ p.1 p.2))
  rw [l2Norm_sq, integral_jointXZMeasure μX PZ hg₀ hsq, ← integral_const_mul]
  refine integral_mono (integrable_prod_right_of_jointXZ μX PZ hg₀ hsq)
    ((integrable_sq_sub_fiber μX PZ hg₁ hg₂ hb₁ hb₂).const_mul C_G) fun z ↦ ?_
  have hr := (integrable_sq_sub_condDensity_x hg₁ hg₂ hb₁ hb₂ z).const_mul C_G
  rw [← integral_const_mul]
  exact integral_mono (hr.mono' ((meas_x hg₀ z).mul
    (((meas_x hg₁ z).sub (meas_x hg₂ z)).pow_const 2)).aestronglyMeasurable
    (ae_of_all μX fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hg₀.nonneg x z) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hb₀ x z) (sq_nonneg _)))
    hr fun x ↦ mul_le_mul_of_nonneg_right (hb₀ x z) (sq_nonneg _)

end DensityHelpers

end PrivateHelpers

/-! ### Conditional $\chi^2$-MLE Convergence Rates and Operator Error -/

section ConditionalChi2MLE

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳]

/-- Fiberwise squared $L^2(\mu_X)$ norm `z ↦ ∫ (g(x|z))² dμ_X`. -/
@[expose] def condDensitySqNorm (μX : Measure 𝒳) (g : 𝒳 → 𝒵 → ℝ) (z : 𝒵) : ℝ :=
  ∫ x, (g x z) ^ 2 ∂μX

/-- Definitional formula for `condDensitySqNorm`. -/
theorem condDensitySqNorm_def (μX : Measure 𝒳) (g : 𝒳 → 𝒵 → ℝ) (z : 𝒵) :
    condDensitySqNorm μX g z = ∫ x, (g x z) ^ 2 ∂μX := rfl

variable [MeasurableSpace 𝒵]

/-- Expected squared conditional $L^2(\mu_X)$ density discrepancy. -/
@[expose] def condL2DensitySq (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ g : 𝒳 → 𝒵 → ℝ) : ℝ :=
  ∫ z, ∫ x, (g x z - g₀ x z) ^ 2 ∂μX ∂PZ

/-- Definitional formula for `condL2DensitySq`. -/
theorem condL2DensitySq_def (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ g : 𝒳 → 𝒵 → ℝ) :
    condL2DensitySq μX PZ g₀ g = ∫ z, ∫ x, (g x z - g₀ x z) ^ 2 ∂μX ∂PZ := rfl

/-- Nonnegativity of `condL2DensitySq`. -/
theorem condL2DensitySq_nonneg (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ g : 𝒳 → 𝒵 → ℝ) :
    0 ≤ condL2DensitySq μX PZ g₀ g := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Expected squared conditional $L^1(\mu_X)$ density discrepancy. -/
@[expose] def condL1DensitySq (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ g : 𝒳 → 𝒵 → ℝ) : ℝ :=
  ∫ z, (∫ x, |g x z - g₀ x z| ∂μX) ^ 2 ∂PZ

/-- Definitional formula for `condL1DensitySq`. -/
theorem condL1DensitySq_def (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ g : 𝒳 → 𝒵 → ℝ) :
    condL1DensitySq μX PZ g₀ g = ∫ z, (∫ x, |g x z - g₀ x z| ∂μX) ^ 2 ∂PZ := rfl

/-- Nonnegativity of `condL1DensitySq`. -/
theorem condL1DensitySq_nonneg (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ g : 𝒳 → 𝒵 → ℝ) :
    0 ≤ condL1DensitySq μX PZ g₀ g := integral_nonneg fun _ ↦ sq_nonneg _

private lemma measurable_condDensitySqNorm (μX : Measure 𝒳) [SigmaFinite μX] {g : 𝒳 → 𝒵 → ℝ}
    (hg : IsCondDensity μX g) : Measurable (condDensitySqNorm μX g) :=
  (hg.measurable.pow_const 2).stronglyMeasurable.integral_prod_left.measurable

private lemma condDensitySqNorm_bounds (μX : Measure 𝒳) {g : 𝒳 → 𝒵 → ℝ} {C_G : ℝ}
    (hg : IsCondDensity μX g) (hg_ub : ∀ x z, g x z ≤ C_G) (z : 𝒵) :
    0 ≤ condDensitySqNorm μX g z ∧ condDensitySqNorm μX g z ≤ C_G :=
  ⟨integral_nonneg fun _ ↦ sq_nonneg _,
    (integral_mono (integrable_sq_condDensity hg hg_ub z) ((hg.integrable z).const_mul C_G)
      fun x ↦ by rw [sq]; exact mul_le_mul_of_nonneg_right (hg_ub x z) (hg.nonneg x z)).trans_eq
      (by rw [integral_const_mul, hg.integral_eq_one z, mul_one])⟩

variable (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]

private lemma integrable_condDensitySqNorm_z {q : 𝒳 → 𝒵 → ℝ} {C_G : ℝ}
    (hq : IsCondDensity μX q) (hq_ub : ∀ x z, q x z ≤ C_G) :
    Integrable (condDensitySqNorm μX q) PZ :=
  integrable_of_abs_le (measurable_condDensitySqNorm μX hq) fun z ↦
    (abs_of_nonneg (condDensitySqNorm_bounds μX hq hq_ub z).1).symm ▸
      (condDensitySqNorm_bounds μX hq hq_ub z).2

private lemma integrable_condDensity_P {g₀ f : 𝒳 → 𝒵 → ℝ} {C_G : ℝ} (hg₀ : IsCondDensity μX g₀)
    (hf : IsCondDensity μX f) (hf_ub : ∀ x z, f x z ≤ C_G) :
    Integrable (fun p : 𝒳 × 𝒵 ↦ f p.1 p.2) (jointXZMeasure μX PZ g₀) := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  exact integrable_of_abs_le hf.measurable fun p ↦
    (abs_of_nonneg (hf.nonneg p.1 p.2)).symm ▸ hf_ub p.1 p.2

private lemma integrable_sq_l1_fiber {g₁ g₂ : 𝒳 → 𝒵 → ℝ}
    (hg₁ : IsCondDensity μX g₁) (hg₂ : IsCondDensity μX g₂) :
    Integrable (fun z ↦ (∫ x, |g₁ x z - g₂ x z| ∂μX) ^ 2) PZ := by
  have hm : Measurable (Function.uncurry fun x z ↦ |g₁ x z - g₂ x z|) :=
    continuous_abs.measurable.comp (hg₁.measurable.sub hg₂.measurable)
  refine integrable_of_abs_le (hm.stronglyMeasurable.integral_prod_left.measurable.pow_const 2)
    (C := 4) fun z ↦ ?_
  have hadd : Integrable (fun x ↦ g₁ x z + g₂ x z) μX := (hg₁.integrable z).add (hg₂.integrable z)
  have hsub : Integrable (fun x ↦ |g₁ x z - g₂ x z|) μX := ((hg₁.integrable z).sub (hg₂.integrable
    z)).abs
  have hle2 : ∫ x, |g₁ x z - g₂ x z| ∂μX ≤ 2 := (integral_mono hsub hadd fun x ↦ abs_le.mpr
    ⟨by linarith [hg₁.nonneg x z], by linarith [hg₂.nonneg x z]⟩).trans_eq (by
      rw [integral_add (hg₁.integrable z) (hg₂.integrable z), hg₁.integral_eq_one z,
        hg₂.integral_eq_one z]; norm_num)
  rw [abs_of_nonneg (sq_nonneg _)]; linarith [pow_le_pow_left₀ (integral_nonneg fun _ ↦
    abs_nonneg _) hle2 2]

private lemma popChi2MLERisk_eq_sub {g₀ f : 𝒳 → 𝒵 → ℝ} {C_G : ℝ} (hg₀ : IsCondDensity μX g₀)
    (hf : IsCondDensity μX f) (hf_ub : ∀ x z, f x z ≤ C_G) :
    ∫ p, ((1 / 2) * condDensitySqNorm μX f p.2 - f p.1 p.2) ∂(jointXZMeasure μX PZ g₀) =
      (1 / 2) * ∫ z, condDensitySqNorm μX f z ∂PZ - ∫ p, f p.1 p.2 ∂(jointXZMeasure μX PZ g₀) := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have hphi_P : Integrable (fun p : 𝒳 × 𝒵 ↦ condDensitySqNorm μX f p.2)
      (jointXZMeasure μX PZ g₀) := integrable_of_abs_le ((measurable_condDensitySqNorm μX hf).comp
        measurable_snd) fun p ↦ (abs_of_nonneg (condDensitySqNorm_bounds μX hf hf_ub p.2).1).symm ▸
          (condDensitySqNorm_bounds μX hf hf_ub p.2).2
  have hmap : ∫ p, condDensitySqNorm μX f p.2 ∂(jointXZMeasure μX PZ g₀) =
      ∫ z, condDensitySqNorm μX f z ∂PZ := (integral_map (μ := jointXZMeasure μX PZ g₀)
        measurable_snd.aemeasurable (measurable_condDensitySqNorm μX hf).aestronglyMeasurable
        ).symm.trans (by rw [jointXZMeasure_map_snd μX PZ hg₀])
  rw [integral_sub (hphi_P.const_mul _) (integrable_condDensity_P μX PZ hg₀ hf hf_ub),
    integral_const_mul, hmap]

/-- Exact population $\chi^2$-MLE excess-risk identity. -/
theorem popChi2MLERisk_sub_eq {g₀ g g' : 𝒳 → 𝒵 → ℝ} {C_G : ℝ}
    (hg₀ : IsCondDensity μX g₀) (hg : IsCondDensity μX g) (hg' : IsCondDensity μX g')
    (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) (hg_ub : ∀ x z, g x z ≤ C_G) (hg'_ub : ∀ x z, g' x z ≤ C_G) :
    ∫ p, ((1 / 2) * condDensitySqNorm μX g p.2 - g p.1 p.2) ∂(jointXZMeasure μX PZ g₀) -
      ∫ p, ((1 / 2) * condDensitySqNorm μX g' p.2 - g' p.1 p.2) ∂(jointXZMeasure μX PZ g₀) =
      (1 / 2) * condL2DensitySq μX PZ g₀ g - (1 / 2) * condL2DensitySq μX PZ g₀ g' := by
  have hsingle : ∀ {f : 𝒳 → 𝒵 → ℝ} (hf : IsCondDensity μX f) (hf_ub : ∀ x z, f x z ≤ C_G),
      ∫ p, ((1 / 2) * condDensitySqNorm μX f p.2 - f p.1 p.2) ∂(jointXZMeasure μX PZ g₀) =
        (1 / 2) * condL2DensitySq μX PZ g₀ f - (1 / 2) * ∫ z, condDensitySqNorm μX g₀ z ∂PZ := by
    intro f hf hf_ub; have hf_P := integrable_condDensity_P μX PZ hg₀ hf hf_ub
    have h1 := (integral_jointXZMeasure μX PZ hg₀ hf_P) ▸ popChi2MLERisk_eq_sub μX PZ hg₀ hf hf_ub
    have hfib : ∀ z, ∫ x, (f x z - g₀ x z) ^ 2 ∂μX = condDensitySqNorm μX f z -
        2 * ∫ x, g₀ x z * f x z ∂μX + condDensitySqNorm μX g₀ z := fun z ↦ by
      have hcx : Integrable (fun x ↦ g₀ x z * f x z) μX := ((hg₀.integrable z).const_mul C_G).mono'
        ((meas_x hg₀ z).mul (meas_x hf z)).aestronglyMeasurable (ae_of_all μX fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hg₀.nonneg x z) (hf.nonneg x z)), mul_comm]
          exact mul_le_mul_of_nonneg_right (hf_ub x z) (hg₀.nonneg x z))
      have hsqf := integrable_sq_condDensity hf hf_ub z
      have hsubx : Integrable (fun x ↦ (f x z) ^ 2 - 2 * (g₀ x z * f x z)) μX := hsqf.sub
        (hcx.const_mul 2)
      rw [show (fun x ↦ (f x z - g₀ x z) ^ 2) = fun x ↦ ((f x z) ^ 2 - 2 * (g₀ x z * f x z)) +
          (g₀ x z) ^ 2 by ext; ring, integral_add hsubx (integrable_sq_condDensity hg₀ hg₀_ub z),
        integral_sub hsqf (hcx.const_mul 2), integral_const_mul]; rfl
    have hphi := integrable_condDensitySqNorm_z μX PZ hf hf_ub
    have hcr := integrable_prod_right_of_jointXZ μX PZ hg₀ hf_P
    have hsubz : Integrable (fun z ↦ condDensitySqNorm μX f z - 2 * ∫ x, g₀ x z * f x z ∂μX) PZ :=
      hphi.sub (hcr.const_mul 2)
    have hL2 : condL2DensitySq μX PZ g₀ f = ∫ z, condDensitySqNorm μX f z ∂PZ -
        2 * ∫ z, ∫ x, g₀ x z * f x z ∂μX ∂PZ + ∫ z, condDensitySqNorm μX g₀ z ∂PZ := by
      rw [condL2DensitySq_def]; simp_rw [hfib]
      rw [integral_add hsubz (integrable_condDensitySqNorm_z μX PZ hg₀ hg₀_ub),
        integral_sub hphi (hcr.const_mul 2), integral_const_mul]
    linarith
  rw [hsingle hg hg_ub, hsingle hg' hg'_ub]; ring

/-- Cauchy–Schwarz bound relating `condL1DensitySq` to `μX.real univ * condL2DensitySq`. -/
theorem condL1DensitySq_le_measureReal_mul_condL2DensitySq {g₀ g : 𝒳 → 𝒵 → ℝ} {C_G : ℝ}
    (hg₀ : IsCondDensity μX g₀) (hg : IsCondDensity μX g)
    (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) (hg_ub : ∀ x z, g x z ≤ C_G) :
    condL1DensitySq μX PZ g₀ g ≤ μX.real univ * condL2DensitySq μX PZ g₀ g := by
  rw [condL1DensitySq_def, condL2DensitySq_def, ← integral_const_mul]
  refine integral_mono (integrable_sq_l1_fiber μX PZ hg hg₀)
    ((integrable_sq_sub_fiber μX PZ hg hg₀ hg_ub hg₀_ub).const_mul _) fun z ↦ ?_
  have h2 : MemLp (fun x ↦ |g x z - g₀ x z|) 2 μX := memLp_two_of_abs_le
    (continuous_abs.measurable.comp ((meas_x hg z).sub (meas_x hg₀ z))) fun x ↦ by
      rw [abs_abs]; exact abs_sub_le_of_nonneg_le (hg.nonneg x z) (hg₀.nonneg x z)
        (hg_ub x z) (hg₀_ub x z)
  simpa only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one, sq_abs] using
    TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ)) h2

private lemma chi2MLE_l2_sqNorm_bound {g₁ g₂ : 𝒳 → 𝒵 → ℝ} {C_G : ℝ}
    (hg₁ : IsCondDensity μX g₁) (hg₂ : IsCondDensity μX g₂)
    (hb₁ : ∀ x z, g₁ x z ≤ C_G) (hb₂ : ∀ x z, g₂ x z ≤ C_G) :
    (l2Norm PZ (fun z ↦ condDensitySqNorm μX g₁ z - condDensitySqNorm μX g₂ z)) ^ 2 ≤
      4 * C_G * condL2DensitySq μX PZ g₂ g₁ := by
  rw [l2Norm_sq, condL2DensitySq_def, ← integral_const_mul]
  refine integral_mono (integrable_of_abs_le (((measurable_condDensitySqNorm μX hg₁).sub
    (measurable_condDensitySqNorm μX hg₂)).pow_const 2) fun z ↦ abs_sq_le_of_abs_le
      (abs_sub_le_of_nonneg_le (condDensitySqNorm_bounds μX hg₁ hb₁ z).1
        (condDensitySqNorm_bounds μX hg₂ hb₂ z).1 (condDensitySqNorm_bounds μX hg₁ hb₁ z).2
        (condDensitySqNorm_bounds μX hg₂ hb₂ z).2))
    ((integrable_sq_sub_fiber μX PZ hg₁ hg₂ hb₁ hb₂).const_mul _) fun z ↦ ?_
  rw [condDensitySqNorm_def, condDensitySqNorm_def,
    ← integral_sub (integrable_sq_condDensity hg₁ hb₁ z) (integrable_sq_condDensity hg₂ hb₂ z)]
  have hu : MemLp (fun y ↦ |g₁ y z - g₂ y z|) 2 μX := memLp_two_of_abs_le
    (continuous_abs.measurable.comp ((meas_x hg₁ z).sub (meas_x hg₂ z))) fun y ↦ by
      rw [abs_abs]; exact abs_sub_le_of_nonneg_le (hg₁.nonneg y z) (hg₂.nonneg y z)
        (hb₁ y z) (hb₂ y z)
  have hv : MemLp (fun y ↦ g₁ y z + g₂ y z) 2 μX := memLp_two_of_abs_le
    ((meas_x hg₁ z).add (meas_x hg₂ z)) (C := 2 * C_G) fun y ↦ by
      rw [abs_of_nonneg (add_nonneg (hg₁.nonneg y z) (hg₂.nonneg y z))]; linarith [hb₁ y z, hb₂ y z]
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu hv
  have hadd : Integrable (fun y ↦ g₁ y z + g₂ y z) μX := (hg₁.integrable z).add (hg₂.integrable z)
  have hsum_le : ∫ y, (g₁ y z + g₂ y z) ^ 2 ∂μX ≤ 4 * C_G :=
    (integral_mono (by simpa [Real.norm_eq_abs, sq_abs] using hv.integrable_sq)
      (hadd.const_mul (2 * C_G)) fun y ↦ by
        nlinarith [hg₁.nonneg y z, hg₂.nonneg y z, hb₁ y z, hb₂ y z]).trans_eq (by
      rw [integral_const_mul, integral_add (hg₁.integrable z) (hg₂.integrable z),
        hg₁.integral_eq_one z, hg₂.integral_eq_one z]; ring)
  rw [integral_congr_ae (ae_of_all μX fun _ ↦ sq_abs _)] at hcs; rw [← sq_abs]
  exact ((pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_integral_abs.trans_eq (integral_congr_ae
    (ae_of_all μX fun y ↦ by
      dsimp only; rw [show (g₁ y z) ^ 2 - (g₂ y z) ^ 2 = (g₁ y z - g₂ y z) * (g₁ y z + g₂ y z) by
        ring, abs_mul, abs_of_nonneg (add_nonneg (hg₁.nonneg y z) (hg₂.nonneg y z))]))) 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_left hsum_le (integral_nonneg fun _ ↦ sq_nonneg _)))).trans_eq
    (by ring)

/-- Measurable Stage-1 good event and complement tail bound for conditional $\chi^2$-MLE
squared $L^2(\mu_X)$-density convergence without any lower bound assumption on `g₀`. -/
theorem chi2MLE_l2_good_subset {n : ℕ} (hn : 0 < n) {g₀ gDagger : 𝒳 → 𝒵 → ℝ}
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C_G δ_G ε_G : ℝ} (hg₀ : IsCondDensity μX g₀)
    (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hgD_mem : gDagger ∈ 𝒢) (hmiss : condL2DensitySq μX PZ g₀ gDagger ≤ ε_G)
    (hsep : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hcrit_g : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_G)
    (hcrit_sq : IsCriticalRadius PZ n (condDensitySqNorm μX '' 𝒢) δ_G) :
    ∃ M_good : Set (Fin n → 𝒳 × 𝒵), MeasurableSet M_good ∧
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real M_goodᶜ ≤
        2 * Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_G ^ 2) ∧
      M_good ⊆ { ω | ∀ gHat, IsChi2MLE μX ω 𝒢 gHat →
        condL2DensitySq μX PZ g₀ gHat ≤ (54 + 5184 * C_G) * (δ_G ^ 2 + ε_G) } := by
  have hgD := (h𝒢 gDagger hgD_mem).1; have hgD_ub := (h𝒢 gDagger hgD_mem).2
  have hCG := pos_of_isCondDensity_le PZ hg₀ hg₀_ub
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have hδ := hcrit_g.1; have hε_nn := (condL2DensitySq_nonneg μX PZ g₀ gDagger).trans hmiss
  let P := jointXZMeasure μX PZ g₀; let Pn := Measure.pi fun _ : Fin n ↦ P
  let PZn := Measure.pi fun _ : Fin n ↦ PZ; let π₂ : (Fin n → 𝒳 × 𝒵) → (Fin n → 𝒵) := (· · |>.2)
  let G₁ : Set (Fin n → 𝒳 × 𝒵) := { ω | ∀ f ∈ symmStarHull (Function.uncurry '' 𝒢),
    |empiricalExpectation ω f - ∫ p, f p ∂P| ≤ 9 * δ_G * max δ_G (l2Norm P f) }
  let G₂Z : Set (Fin n → 𝒵) := { ζ | ∀ f ∈ symmStarHull (condDensitySqNorm μX '' 𝒢),
    |empiricalExpectation ζ f - ∫ z, f z ∂PZ| ≤ 9 * δ_G * max δ_G (l2Norm PZ f) }
  have hsep_sq : HasCountablePointwiseDense (condDensitySqNorm μX '' 𝒢) := by
    obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hsep
    let Φ : (𝒳 × 𝒵 → ℝ) → (𝒵 → ℝ) := fun u z ↦ ∫ x, (u (x, z)) ^ 2 ∂μX
    refine ⟨Φ '' 𝒟, by rintro _ ⟨u, hu, rfl⟩; obtain ⟨g, hg, rfl⟩ := hsub hu; exact ⟨g, hg, by
        ext z; rfl⟩, hcnt.image Φ, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨u, hu, hu_lim⟩ := hlim (Function.uncurry g) (mem_image_of_mem _ hg)
    exact ⟨fun k ↦ Φ (u k), fun k ↦ mem_image_of_mem Φ (hu k), fun z ↦
      tendsto_integral_of_dominated_convergence (fun _ ↦ C_G ^ 2)
        (fun k ↦ let ⟨gk, hgk, e⟩ := hsub (hu k)
          e ▸ ((meas_x (h𝒢 gk hgk).1 z).pow_const 2).aestronglyMeasurable)
        (integrable_const _) (fun k ↦ let ⟨gk, hgk, e⟩ := hsub (hu k); ae_of_all μX fun x ↦ by
          rw [← e, Function.uncurry_apply_pair, Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ ((h𝒢 gk hgk).1.nonneg x z) ((h𝒢 gk hgk).2 x z) 2)
        (ae_of_all μX fun x ↦ (hu_lim (x, z)).pow 2)⟩
  have hG₁_m : MeasurableSet G₁ := measurableSet_symmStarHull_linear_good P hsep
    (by rintro _ ⟨g, hg, rfl⟩; exact (h𝒢 g hg).1.measurable)
    (by rintro _ ⟨g, hg, rfl⟩ q
        exact (abs_of_nonneg ((h𝒢 g hg).1.nonneg q.1 q.2)).symm ▸ (h𝒢 g hg).2 q.1 q.2)
  have hG₂Z_m : MeasurableSet G₂Z := measurableSet_symmStarHull_linear_good PZ hsep_sq
    (by rintro _ ⟨g, hg, rfl⟩; exact measurable_condDensitySqNorm μX (h𝒢 g hg).1)
    (by rintro _ ⟨g, hg, rfl⟩ w; exact (abs_of_nonneg
          (condDensitySqNorm_bounds μX (h𝒢 g hg).1 (h𝒢 g hg).2 w).1).symm ▸
        (condDensitySqNorm_bounds μX (h𝒢 g hg).1 (h𝒢 g hg).2 w).2)
  have hπ₂ : Measurable π₂ := Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hB₁ : Pn.real G₁ᶜ ≤ Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_G ^ 2) := by
    rw [show G₁ᶜ = { ω | ∃ f ∈ symmStarHull (Function.uncurry '' 𝒢),
        |empiricalExpectation ω f - ∫ p, f p ∂P| > 9 * δ_G * max δ_G (l2Norm P f) } by
      ext; simp only [G₁, mem_compl_iff, mem_ofPred_eq, not_forall, not_le, gt_iff_lt]
      exact exists_congr fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩]
    exact linear_localized_tail_one P hn hCG hsep
      (by rintro _ ⟨g, hg, rfl⟩; exact (h𝒢 g hg).1.measurable)
      (by rintro _ ⟨g, hg, rfl⟩ q; exact ⟨(h𝒢 g hg).1.nonneg q.1 q.2, (h𝒢 g hg).2 q.1 q.2⟩) hcrit_g
  have hB₂ : Pn.real (π₂ ⁻¹' G₂Z)ᶜ ≤
      Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_G ^ 2) := by
    have : ∀ _ : Fin n, SigmaFinite (P.map Prod.snd) := fun _ ↦ by
      dsimp only [P]; rw [jointXZMeasure_map_snd μX PZ hg₀]; infer_instance
    have hmap : Pn.map π₂ = PZn := by
      dsimp only [Pn, PZn, π₂]; rw [Measure.pi_map_pi (fun _ ↦ measurable_snd.aemeasurable)]
      dsimp only [P]; simp_rw [jointXZMeasure_map_snd μX PZ hg₀]
    rw [← preimage_compl, Measure.real, ← Measure.map_apply hπ₂ hG₂Z_m.compl, hmap]
    rw [show G₂Zᶜ = { ζ | ∃ f ∈ symmStarHull (condDensitySqNorm μX '' 𝒢),
        |empiricalExpectation ζ f - ∫ z, f z ∂PZ| > 9 * δ_G * max δ_G (l2Norm PZ f) } by
      ext; simp only [G₂Z, mem_compl_iff, mem_ofPred_eq, not_forall, not_le, gt_iff_lt]
      exact exists_congr fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩]
    exact linear_localized_tail_one PZ hn hCG hsep_sq
      (by rintro _ ⟨g, hg, rfl⟩; exact measurable_condDensitySqNorm μX (h𝒢 g hg).1)
      (by rintro _ ⟨g, hg, rfl⟩ w; exact condDensitySqNorm_bounds μX (h𝒢 g hg).1 (h𝒢 g hg).2 w)
      hcrit_sq
  refine ⟨G₁ ∩ π₂ ⁻¹' G₂Z, hG₁_m.inter (hG₂Z_m.preimage hπ₂), ?_, fun ω ⟨hω₁, hω₂⟩ gHat hmle ↦ ?_⟩
  · rw [compl_inter]
    exact (measureReal_union_le G₁ᶜ (π₂ ⁻¹' G₂Z)ᶜ).trans (by linarith)
  · have hgHat := (h𝒢 gHat hmle.1).1; have hgHat_ub := (h𝒢 gHat hmle.1).2
    set x := Real.sqrt (condL2DensitySq μX PZ g₀ gHat)
    have hx_sq : x ^ 2 = condL2DensitySq μX PZ g₀ gHat :=
      Real.sq_sqrt (condL2DensitySq_nonneg μX PZ g₀ gHat)
    let Δg : 𝒳 × 𝒵 → ℝ := fun p ↦ gHat p.1 p.2 - gDagger p.1 p.2
    let Δs : 𝒵 → ℝ := fun z ↦ condDensitySqNorm μX gHat z - condDensitySqNorm μX gDagger z
    have hL2_pair : condL2DensitySq μX PZ gDagger gHat ≤ 2 * (x + Real.sqrt ε_G) ^ 2 := by
      have htri : condL2DensitySq μX PZ gDagger gHat ≤
          2 * (condL2DensitySq μX PZ g₀ gHat + condL2DensitySq μX PZ g₀ gDagger) := by
        have i1 := integrable_sq_sub_fiber μX PZ hgHat hg₀ hgHat_ub hg₀_ub
        have i2 := integrable_sq_sub_fiber μX PZ hgD hg₀ hgD_ub hg₀_ub
        rw [condL2DensitySq_def, condL2DensitySq_def, condL2DensitySq_def, ← integral_add i1 i2,
          ← integral_const_mul]
        refine integral_mono (integrable_sq_sub_fiber μX PZ hgHat hgD hgHat_ub hgD_ub)
          ((i1.add i2).const_mul 2) fun z ↦ ?_
        have j1 := integrable_sq_sub_condDensity_x hgHat hg₀ hgHat_ub hg₀_ub z
        have j2 := integrable_sq_sub_condDensity_x hgD hg₀ hgD_ub hg₀_ub z
        rw [← integral_add j1 j2, ← integral_const_mul]
        exact integral_mono (integrable_sq_sub_condDensity_x hgHat hgD hgHat_ub hgD_ub z)
          ((j1.add j2).const_mul 2) fun y ↦ by
            nlinarith [sq_nonneg (gHat y z - g₀ y z + (gDagger y z - g₀ y z))]
      rw [add_sq, hx_sq, Real.sq_sqrt hε_nn]
      nlinarith [Real.sqrt_nonneg ε_G, (Real.sqrt_nonneg _ : 0 ≤ x)]
    have hl2_g : l2Norm P Δg ≤ Real.sqrt (2 * C_G) * (x + Real.sqrt ε_G) := by
      rw [← sq_le_sq₀ (l2Norm_nonneg _ _) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      exact (l2Norm_sq_sub_le_mul_condL2 μX PZ hg₀ hgHat hgD hg₀_ub hgHat_ub hgD_ub).trans
        ((mul_le_mul_of_nonneg_left hL2_pair hCG.le).trans_eq (by ring))
    have hl2_sq : l2Norm PZ Δs ≤ 2 * Real.sqrt (2 * C_G) * (x + Real.sqrt ε_G) := by
      rw [← sq_le_sq₀ (l2Norm_nonneg _ _) (by positivity), mul_pow, mul_pow,
        Real.sq_sqrt (by positivity)]
      exact (chi2MLE_l2_sqNorm_bound μX PZ hgHat hgD hgHat_ub hgD_ub).trans
        ((mul_le_mul_of_nonneg_left hL2_pair (by positivity)).trans_eq (by ring))
    have hpop := popChi2MLERisk_sub_eq μX PZ hg₀ hgHat hgD hg₀_ub hgHat_ub hgD_ub
    rw [popChi2MLERisk_eq_sub μX PZ hg₀ hgHat hgHat_ub, popChi2MLERisk_eq_sub μX PZ hg₀ hgD hgD_ub,
      show (1 / 2) * ∫ z, condDensitySqNorm μX gHat z ∂PZ - ∫ p, gHat p.1 p.2 ∂P -
        ((1 / 2) * ∫ z, condDensitySqNorm μX gDagger z ∂PZ - ∫ p, gDagger p.1 p.2 ∂P) =
        (1 / 2) * ∫ z, Δs z ∂PZ - ∫ p, Δg p ∂P by
        dsimp only [Δs, Δg]
        rw [integral_sub (integrable_condDensitySqNorm_z μX PZ hgHat hgHat_ub)
          (integrable_condDensitySqNorm_z μX PZ hgD hgD_ub),
          integral_sub (integrable_condDensity_P μX PZ hg₀ hgHat hgHat_ub)
          (integrable_condDensity_P μX PZ hg₀ hgD hgD_ub)]; ring] at hpop
    have hemp_split : empChi2MLERisk μX ω gHat - empChi2MLERisk μX ω gDagger =
        (1 / 2) * empiricalExpectation (π₂ ω) Δs - empiricalExpectation ω Δg := by
      simp only [empChi2MLERisk_def, empiricalExpectation_def, condDensitySqNorm_def, π₂, Δs, Δg,
        Finset.sum_sub_distrib, mul_sub]; ring
    have h1 : empiricalExpectation ω Δg - ∫ p, Δg p ∂P ≤
        9 * δ_G * (δ_G + Real.sqrt (2 * C_G) * (x + Real.sqrt ε_G)) :=
      (le_abs_self _).trans ((hω₁ Δg (sub_mem_symmStarHull (mem_image_of_mem _ hmle.1)
        (mem_image_of_mem _ hgD_mem))).trans (mul_le_mul_of_nonneg_left
        (max_le (le_add_of_nonneg_right (by positivity))
          (hl2_g.trans (le_add_of_nonneg_left hδ.le))) (by positivity)))
    have h2 : -(empiricalExpectation (π₂ ω) Δs - ∫ z, Δs z ∂PZ) ≤
        9 * δ_G * (δ_G + 2 * Real.sqrt (2 * C_G) * (x + Real.sqrt ε_G)) :=
      (neg_le_abs _).trans ((hω₂ Δs (sub_mem_symmStarHull (mem_image_of_mem _ hmle.1)
        (mem_image_of_mem _ hgD_mem))).trans (mul_le_mul_of_nonneg_left
        (max_le (le_add_of_nonneg_right (by positivity))
          (hl2_sq.trans (le_add_of_nonneg_left hδ.le))) (by positivity)))
    have hopt := sub_nonpos.mpr (hmle.2 gDagger hgD_mem)
    have hsq2CG : Real.sqrt (2 * C_G) ^ 2 = 2 * C_G := Real.sq_sqrt (by positivity)
    have ham := sq_nonneg (Real.sqrt ε_G - 36 * Real.sqrt (2 * C_G) * δ_G)
    rw [sub_sq, Real.sq_sqrt hε_nn, mul_pow, mul_pow, hsq2CG] at ham
    have hq := quad_rate_bound (show x ^ 2 ≤ (36 * Real.sqrt (2 * C_G) * δ_G) * x +
      ((3 / 2) * ε_G + (27 + 1296 * C_G) * δ_G ^ 2) by rw [hx_sq]; linarith)
    rw [mul_pow, mul_pow, hsq2CG] at hq; rw [← hx_sq]; nlinarith [hCG, hε_nn]

/-- High-probability conditional $\chi^2$-MLE $L^2(\mu_X)$-density convergence rate without any
lower bound assumption on `g₀`. -/
theorem chi2MLE_l2_convergence {n : ℕ} (hn : 0 < n) {g₀ gDagger : 𝒳 → 𝒵 → ℝ}
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C_G δ_G ε_G : ℝ} (hg₀ : IsCondDensity μX g₀)
    (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hgD_mem : gDagger ∈ 𝒢) (hmiss : condL2DensitySq μX PZ g₀ gDagger ≤ ε_G)
    (hsep : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hcrit_g : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_G)
    (hcrit_sq : IsCriticalRadius PZ n (condDensitySqNorm μX '' 𝒢) δ_G) :
    1 - 2 * Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_G ^ 2) ≤
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real
        { ω | ∀ gHat, IsChi2MLE μX ω 𝒢 gHat →
          condL2DensitySq μX PZ g₀ gHat ≤ (54 + 5184 * C_G) * (δ_G ^ 2 + ε_G) } := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  obtain ⟨M_good, hMm, hMc, hsub⟩ :=
    chi2MLE_l2_good_subset μX PZ hn hg₀ hg₀_ub h𝒢 hgD_mem hmiss hsep hcrit_g hcrit_sq
  have hM : 1 - 2 * Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_G ^ 2) ≤
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real M_good := by
    rw [probReal_compl_eq_one_sub hMm] at hMc; linarith
  exact hM.trans (measureReal_mono hsub)

/-- Complement tail bound for conditional $\chi^2$-MLE $L^2(\mu_X)$-density convergence. -/
theorem chi2MLE_l2_convergence_compl_le {n : ℕ} (hn : 0 < n) {g₀ gDagger : 𝒳 → 𝒵 → ℝ}
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C_G δ_G ε_G : ℝ} (hg₀ : IsCondDensity μX g₀)
    (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hgD_mem : gDagger ∈ 𝒢) (hmiss : condL2DensitySq μX PZ g₀ gDagger ≤ ε_G)
    (hsep : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hcrit_g : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_G)
    (hcrit_sq : IsCriticalRadius PZ n (condDensitySqNorm μX '' 𝒢) δ_G) :
    (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real
        { ω | ∀ gHat, IsChi2MLE μX ω 𝒢 gHat →
          condL2DensitySq μX PZ g₀ gHat ≤ (54 + 5184 * C_G) * (δ_G ^ 2 + ε_G) }ᶜ ≤
      2 * Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_G ^ 2) := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  obtain ⟨M_good, _, hMc, hsub⟩ :=
    chi2MLE_l2_good_subset μX PZ hn hg₀ hg₀_ub h𝒢 hgD_mem hmiss hsep hcrit_g hcrit_sq
  exact (measureReal_mono (compl_subset_compl.mpr hsub) (measure_ne_top _ _)).trans hMc

/-- Measurable Stage-1 good event and complement tail bound for conditional $\chi^2$-MLE
squared $L^1(\mu_X)$-density convergence. -/
theorem chi2MLE_l1_sq_good_subset {n : ℕ} (hn : 0 < n) {g₀ gDagger : 𝒳 → 𝒵 → ℝ}
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C_G δ_G ε_G : ℝ} (hg₀ : IsCondDensity μX g₀)
    (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hgD_mem : gDagger ∈ 𝒢) (hmiss : condL2DensitySq μX PZ g₀ gDagger ≤ ε_G)
    (hsep : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hcrit_g : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_G)
    (hcrit_sq : IsCriticalRadius PZ n (condDensitySqNorm μX '' 𝒢) δ_G) :
    ∃ M_good : Set (Fin n → 𝒳 × 𝒵), MeasurableSet M_good ∧
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real M_goodᶜ ≤
        2 * Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_G ^ 2) ∧
      M_good ⊆ { ω | ∀ gHat, IsChi2MLE μX ω 𝒢 gHat →
        condL1DensitySq μX PZ g₀ gHat ≤
          μX.real univ * (54 + 5184 * C_G) * (δ_G ^ 2 + ε_G) } := by
  obtain ⟨M_good, hMm, hMc, hsub⟩ :=
    chi2MLE_l2_good_subset μX PZ hn hg₀ hg₀_ub h𝒢 hgD_mem hmiss hsep hcrit_g hcrit_sq
  refine ⟨M_good, hMm, hMc, hsub.trans fun ω hω gHat hmle ↦
    (condL1DensitySq_le_measureReal_mul_condL2DensitySq μX PZ hg₀ (h𝒢 gHat hmle.1).1 hg₀_ub
      (h𝒢 gHat hmle.1).2).trans
      ((mul_le_mul_of_nonneg_left (hω gHat hmle) measureReal_nonneg).trans_eq (by ring))⟩

/-- High-probability conditional $\chi^2$-MLE squared $L^1(\mu_X)$-density convergence rate. -/
theorem chi2MLE_l1_sq_convergence {n : ℕ} (hn : 0 < n) {g₀ gDagger : 𝒳 → 𝒵 → ℝ}
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C_G δ_G ε_G : ℝ} (hg₀ : IsCondDensity μX g₀)
    (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hgD_mem : gDagger ∈ 𝒢) (hmiss : condL2DensitySq μX PZ g₀ gDagger ≤ ε_G)
    (hsep : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hcrit_g : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_G)
    (hcrit_sq : IsCriticalRadius PZ n (condDensitySqNorm μX '' 𝒢) δ_G) :
    1 - 2 * Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_G ^ 2) ≤
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real
        { ω | ∀ gHat, IsChi2MLE μX ω 𝒢 gHat →
          condL1DensitySq μX PZ g₀ gHat ≤
            μX.real univ * (54 + 5184 * C_G) * (δ_G ^ 2 + ε_G) } := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  obtain ⟨M_good, hMm, hMc, hsub⟩ :=
    chi2MLE_l1_sq_good_subset μX PZ hn hg₀ hg₀_ub h𝒢 hgD_mem hmiss hsep hcrit_g hcrit_sq
  have hM : 1 - 2 * Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_G ^ 2) ≤
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real M_good := by
    rw [probReal_compl_eq_one_sub hMm] at hMc; linarith
  exact hM.trans (measureReal_mono hsub)

/-- Deterministic $L^2(P_Z)$ operator error bound for $\chi^2$-MLE on bounded measurable
functions `|h x| ≤ M`. -/
theorem chi2MLE_operator_l2_error_of_l2 {g₀ gHat : 𝒳 → 𝒵 → ℝ} {C_G M : ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat) (hg₀_ub : ∀ x z, g₀ x z ≤ C_G)
    (hgHat_ub : ∀ x z, gHat x z ≤ C_G) {h : 𝒳 → ℝ} (hh : Measurable h) (hh_bdd : ∀ x, |h x| ≤ M) :
    ∫ z, (condExpFn μX gHat h z - condExpFn μX g₀ h z) ^ 2 ∂PZ ≤
      M ^ 2 * condL1DensitySq μX PZ g₀ gHat ∧
    M ^ 2 * condL1DensitySq μX PZ g₀ gHat ≤
      μX.real univ * M ^ 2 * condL2DensitySq μX PZ g₀ gHat := by
  refine ⟨?_, (mul_le_mul_of_nonneg_left (condL1DensitySq_le_measureReal_mul_condL2DensitySq
    μX PZ hg₀ hgHat hg₀_ub hgHat_ub) (sq_nonneg M)).trans_eq (by ring)⟩
  rw [condL1DensitySq_def, ← integral_const_mul]
  refine integral_mono (integrable_of_abs_le (((measurable_condExpFn μX hgHat hh).sub
    (measurable_condExpFn μX hg₀ hh)).pow_const 2) fun z ↦ abs_sq_le_of_abs_le
      (abs_condExpFn_sub_le μX hg₀ hgHat hh hh_bdd z))
    ((integrable_sq_l1_fiber μX PZ hgHat hg₀).const_mul (M ^ 2)) fun z ↦ ?_
  have hint_g : ∀ {f : 𝒳 → 𝒵 → ℝ} (hf : IsCondDensity μX f), Integrable (fun x ↦ f x z * h x) μX :=
    fun hf ↦ ((hf.integrable z).const_mul M).mono' ((meas_x hf z).mul hh).aestronglyMeasurable
      (ae_of_all μX fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x z), mul_comm]
        exact mul_le_mul_of_nonneg_right (hh_bdd x) (hf.nonneg x z))
  have hle : |condExpFn μX gHat h z - condExpFn μX g₀ h z| ≤
      M * ∫ x, |gHat x z - g₀ x z| ∂μX := by
    simp only [condExpFn_apply]
    rw [← integral_sub (hint_g hgHat) (hint_g hg₀), ← integral_const_mul,
      integral_congr_ae (ae_of_all μX fun _ ↦ (sub_mul _ _ _).symm)]
    exact abs_integral_le_integral_abs.trans (integral_mono
      (((hint_g hgHat).sub (hint_g hg₀)).congr (ae_of_all μX fun _ ↦ (sub_mul _ _ _).symm)).abs
      ((((hgHat.integrable z).sub (hg₀.integrable z)).abs.const_mul M :
        Integrable (fun x ↦ M * |gHat x z - g₀ x z|) μX)) fun x ↦ by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hh_bdd x) (abs_nonneg _))
  rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans_eq (by ring)

/-- High-probability conditional $\chi^2$-MLE $L^2(P_Z)$ operator error bound for bounded `h`. -/
theorem chi2MLE_operator_l2_error {n : ℕ} (hn : 0 < n) {g₀ gDagger : 𝒳 → 𝒵 → ℝ}
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C_G δ_G ε_G : ℝ} (hg₀ : IsCondDensity μX g₀)
    (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hgD_mem : gDagger ∈ 𝒢) (hmiss : condL2DensitySq μX PZ g₀ gDagger ≤ ε_G)
    (hsep : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hcrit_g : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_G)
    (hcrit_sq : IsCriticalRadius PZ n (condDensitySqNorm μX '' 𝒢) δ_G) :
    1 - 2 * Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_G ^ 2) ≤
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real
        { ω | ∀ gHat, IsChi2MLE μX ω 𝒢 gHat →
          ∀ (h : 𝒳 → ℝ) (M : ℝ), Measurable h → (∀ x, |h x| ≤ M) →
            (l2Norm PZ (fun z ↦ condExpFn μX gHat h z - condExpFn μX g₀ h z)) ^ 2 ≤
              μX.real univ * (54 + 5184 * C_G) * M ^ 2 * (δ_G ^ 2 + ε_G) } := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  exact (chi2MLE_l2_convergence μX PZ hn hg₀ hg₀_ub h𝒢 hgD_mem hmiss hsep hcrit_g hcrit_sq).trans
    (measureReal_mono fun ω hω gHat hmle h M hh hh_bdd ↦ by
      have hbr := chi2MLE_operator_l2_error_of_l2 μX PZ hg₀ (h𝒢 gHat hmle.1).1 hg₀_ub
        (h𝒢 gHat hmle.1).2 hh hh_bdd
      rw [l2Norm_sq]; exact (hbr.1.trans hbr.2).trans ((mul_le_mul_of_nonneg_left (hω gHat hmle)
        (mul_nonneg measureReal_nonneg (sq_nonneg M))).trans_eq (by ring)))

end ConditionalChi2MLE

end Papers.arxiv_2403_04236
