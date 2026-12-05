module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingxuan Zhang, "Spectral localization
   estimates for abstract linear Schr\"odinger equations", arXiv:2409.10873,
   https://arxiv.org/abs/2409.10873. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10873.MinimalEscapeVelocity
public import PaperLib.Analysis.IntegralOperator.KernelCommutator
public import PaperLib.Analysis.IntegralOperator.Multiplier

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multiplication Spectral Projections and Nonlocal Commutator Estimates

This module connects the abstract spectral localization framework of `MinimalEscapeVelocity` to
multiplication operators `mulRealLp μ f`, distance-profile exterior sets `X_a^c`, bounded
multiplication potentials `Lp.mulOp`, and nonlocal integral-operator Hamiltonians
`Lp.mulOp W - scalarKernelCLM K 2` on `L²`, including Appendix A (`lemA.1`, Eq. `(A.2)`) and its
radial convolution specialization for Jingxuan Zhang, *"Spectral localization estimates for
abstract linear Schrödinger equations"*, `arXiv:2409.10873v1`, in Lean with standard axioms.

## Main declarations

* **Multiplication spectral PVMs and distance sets:**
  `spectralPVM_mulRealLp`, `spectralUpperProj_mulRealLp_apply_ae`,
  `norm_sq_spectralUpperProj_mulRealLp`, `norm_sq_indicatorLp_eq_setIntegral`, `exteriorSet`,
  `measurableSet_exteriorSet`, `exteriorSet_subset_compl`,
  `exteriorSet_zero_eq_compl_of_isClosed`, `norm_sq_spectralUpperProj_infDist_eq`,
  `spectralUpperProj_infDist_zero_eq_zero_of_ae_mem`,
  `norm_sq_spectralUpperProj_infDist_zero_le_setIntegral`.
* **Self-adjointness of nonlocal Hamiltonians:**
  `isSelfAdjoint_mulOp_of_ae_im_eq_zero`, `isSelfAdjoint_scalarKernelCLM_of_ae_conj_symm`,
  `nonlocalOp`, `isSelfAdjoint_nonlocalOp`, `nonlocalPMap`, `isSelfAdjoint_nonlocalPMap`,
  `nonlocalPMap_domain_eq_top`, `resolvent_inv_nonlocalPMap`.
* **Iterated commutators and Appendix A (`lemA.1`):**
  `hasBoundedCommutatorCLM_mulOp`, `hasBoundedCommutatorCLM_neg_scalarKernelCLM`,
  `hasBoundedCommutatorCLM_nonlocalOp`, `hasBoundedFormCommutator_nonlocalPMap`,
  `isIteratedCommutatorSeq_nonlocalOp`, `lemA1_lipschitz_schur`, `lemA1_radialConvolution`.

## Source correspondence

* Section 1 and Section 4 (`MVENonLoc7.tex`, lines 468–472, 1508–1542, 1656–1657).
* Appendix A, Lemma A.1 (`lemA.1`) and Eqs. `(A.0)`–`(A.3)` (lines 2021–2083).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10873

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal ContDiff BigOperators Interval

/-! ### 1. Multiplication Spectral PVMs and Exterior Distance Profiles -/

section MultiplicationPVM

variable {α : Type*} [MeasurableSpace α]

private lemma norm_sq_lp_eq_integral {μ : Measure α} (u : Lp ℂ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖(u : α → ℂ) x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
    _ = ∫ x, ⟪(u : α → ℂ) x, (u : α → ℂ) x⟫_ℂ ∂μ := L2.inner_def u u
    _ = ∫ x, ((‖(u : α → ℂ) x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        congr 1; ext x; simp [inner_self_eq_norm_sq_to_K]

/-- The abstract Cayley spectral PVM of `mulRealLp μ f` coincides with `mulRealLpPVM μ f hf`. -/
theorem spectralPVM_mulRealLp (μ : Measure α) (f : α → ℝ) (hf : Measurable f) :
    (mulRealLp μ f).spectralPVM (isSelfAdjoint_mulRealLp μ f hf.aemeasurable) =
      mulRealLpPVM μ f hf := by
  rw [LinearPMap.spectralPVM_eq_realSpectralPVM]
  symm
  refine LinearPMap.eq_realSpectralPVM_of_integral_resolvent
    (isSelfAdjoint_mulRealLp μ f hf.aemeasurable) (hz := (by simp : (-Complex.I).im ≠ 0)) ?_
  exact (resolvent_mulRealLp_eq_integral_mulRealLpPVM μ f hf (by simp : (-Complex.I).im ≠ 0)).symm

/-- Almost-everywhere action of `spectralUpperProj (mulRealLp μ f)` as multiplication by the
indicator of `{x | a < f x}`. -/
theorem spectralUpperProj_mulRealLp_apply_ae (μ : Measure α) (f : α → ℝ) (hf : Measurable f)
    (a : ℝ) (g : Lp ℂ 2 μ) :
    ⇑(spectralUpperProj (mulRealLp μ f) (isSelfAdjoint_mulRealLp μ f hf.aemeasurable) a g) =ᵐ[μ]
      (f ⁻¹' Set.Ioi a).indicator g := by
  rw [spectralUpperProj_def, spectralPVM_mulRealLp μ f hf]
  exact mulRealLpPVM_proj_apply_ae μ f hf measurableSet_Ioi g

/-- `‖1_{(a, ∞)}(M_f) g‖² = ∫_{f⁻¹(a, ∞)} ‖g(x)‖² dμ`. -/
theorem norm_sq_spectralUpperProj_mulRealLp (μ : Measure α) (f : α → ℝ) (hf : Measurable f)
    (a : ℝ) (g : Lp ℂ 2 μ) :
    ‖spectralUpperProj (mulRealLp μ f) (isSelfAdjoint_mulRealLp μ f hf.aemeasurable) a g‖ ^ 2 =
      ∫ x in f ⁻¹' Set.Ioi a, ‖(g : α → ℂ) x‖ ^ 2 ∂μ := by
  rw [norm_sq_lp_eq_integral, ← integral_indicator (hf measurableSet_Ioi)]
  refine integral_congr_ae ?_
  filter_upwards [spectralUpperProj_mulRealLp_apply_ae μ f hf a g] with x hx
  rw [hx]
  by_cases hmem : x ∈ f ⁻¹' Set.Ioi a <;> simp [hmem]

/-- `‖(1_S g : L²)‖² = ∫_S ‖g(x)‖² dμ` for any measurable set `S`. -/
theorem norm_sq_indicatorLp_eq_setIntegral (μ : Measure α) {S : Set α} (hS : MeasurableSet S)
    (g : Lp ℂ 2 μ) :
    ‖((Lp.memLp g).indicator hS.nullMeasurableSet).toLp (S.indicator g)‖ ^ 2 =
      ∫ x in S, ‖(g : α → ℂ) x‖ ^ 2 ∂μ := by
  rw [norm_sq_lp_eq_integral, ← integral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [((Lp.memLp g).indicator hS.nullMeasurableSet).coeFn_toLp] with x hx
  rw [hx]
  by_cases hmem : x ∈ S <;> simp [hmem]

end MultiplicationPVM

section ExteriorDistance

variable {α : Type*} [PseudoMetricSpace α]

/-- Exterior distance set `X_a^c := {x | a < Metric.infDist x X}`. -/
@[expose] def exteriorSet (X : Set α) (a : ℝ) : Set α :=
  {x | a < Metric.infDist x X}

theorem exteriorSet_def (X : Set α) (a : ℝ) :
    exteriorSet X a = {x | a < Metric.infDist x X} := rfl

theorem exteriorSet_eq_preimage (X : Set α) (a : ℝ) :
    exteriorSet X a = (fun x ↦ Metric.infDist x X) ⁻¹' Set.Ioi a := rfl

/-- For `0 ≤ a`, `X_a^c ⊆ Xᶜ`. -/
theorem exteriorSet_subset_compl {X : Set α} {a : ℝ} (ha : 0 ≤ a) :
    exteriorSet X a ⊆ Xᶜ := fun x hx hmem ↦ by
  rw [exteriorSet_def, Set.mem_ofPred_eq, Metric.infDist_zero_of_mem hmem] at hx
  linarith

/-- For a closed nonempty set `X`, `X_0^c = Xᶜ`. -/
theorem exteriorSet_zero_eq_compl_of_isClosed {X : Set α} (hX : IsClosed X) (hne : X.Nonempty) :
    exteriorSet X 0 = Xᶜ := by
  ext x
  exact (hX.notMem_iff_infDist_pos hne).symm

variable [MeasurableSpace α] [OpensMeasurableSpace α]

theorem measurableSet_exteriorSet (X : Set α) (a : ℝ) : MeasurableSet (exteriorSet X a) :=
  (Metric.continuous_infDist_pt X).measurable measurableSet_Ioi

/-- `‖P_a(d_X) g‖² = ∫_{X_a^c} ‖g(x)‖² dμ`. -/
theorem norm_sq_spectralUpperProj_infDist_eq (μ : Measure α) (X : Set α) (a : ℝ) (g : Lp ℂ 2 μ) :
    let hf : Measurable (fun x : α ↦ Metric.infDist x X) :=
      (Metric.continuous_infDist_pt X).measurable
    ‖spectralUpperProj (mulRealLp μ fun x ↦ Metric.infDist x X)
        (isSelfAdjoint_mulRealLp μ _ hf.aemeasurable) a g‖ ^ 2 =
      ∫ x in exteriorSet X a, ‖(g : α → ℂ) x‖ ^ 2 ∂μ :=
  norm_sq_spectralUpperProj_mulRealLp μ (fun x ↦ Metric.infDist x X)
    (Metric.continuous_infDist_pt X).measurable a g

/-- If `g` vanishes almost everywhere on `Xᶜ`, then `P_0(d_X) g = 0`. -/
theorem spectralUpperProj_infDist_zero_eq_zero_of_ae_mem (μ : Measure α) {X : Set α}
    {g : Lp ℂ 2 μ} (hg : ∀ᵐ x ∂μ, x ∉ X → (g : α → ℂ) x = 0) :
    let hf : Measurable (fun x : α ↦ Metric.infDist x X) :=
      (Metric.continuous_infDist_pt X).measurable
    spectralUpperProj (mulRealLp μ fun x ↦ Metric.infDist x X)
      (isSelfAdjoint_mulRealLp μ _ hf.aemeasurable) 0 g = 0 := by
  intro hf
  refine Lp.ext ?_
  filter_upwards [spectralUpperProj_mulRealLp_apply_ae μ _ hf 0 g, hg, Lp.coeFn_zero ℂ 2 μ] with
    x hx hgx h0
  rw [hx, h0, Pi.zero_apply]
  by_cases hmem : x ∈ (fun y ↦ Metric.infDist y X) ⁻¹' Set.Ioi 0
  · rw [Set.indicator_of_mem hmem]
    exact hgx (exteriorSet_subset_compl le_rfl hmem)
  · rw [Set.indicator_of_notMem hmem]

/-- `‖P_0(d_X) g‖² ≤ ∫_{Xᶜ} ‖g(x)‖² dμ` for every subset `X`. -/
theorem norm_sq_spectralUpperProj_infDist_zero_le_setIntegral (μ : Measure α) (X : Set α)
    (g : Lp ℂ 2 μ) :
    let hf : Measurable (fun x : α ↦ Metric.infDist x X) :=
      (Metric.continuous_infDist_pt X).measurable
    ‖spectralUpperProj (mulRealLp μ fun x ↦ Metric.infDist x X)
        (isSelfAdjoint_mulRealLp μ _ hf.aemeasurable) 0 g‖ ^ 2 ≤
      ∫ x in Xᶜ, ‖(g : α → ℂ) x‖ ^ 2 ∂μ := by
  intro hf
  rw [norm_sq_spectralUpperProj_infDist_eq μ X 0 g]
  refine setIntegral_mono_set (Lp.memLp g).norm.integrable_sq.integrableOn
    (.of_forall fun _ ↦ sq_nonneg _)
    ((exteriorSet_subset_compl (X := X) le_rfl).eventuallySubset)

end ExteriorDistance

/-! ### 2. Self-Adjointness of Multipliers and Nonlocal Schur Operators -/

section NonlocalOperators

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Pointwise multiplication by an a.e. real-valued `L∞` function is self-adjoint on `L²`. -/
theorem isSelfAdjoint_mulOp_of_ae_im_eq_zero {W : Lp ℂ (⊤ : ℝ≥0∞) μ}
    (hW : ∀ᵐ x ∂μ, (W x).im = 0) :
    _root_.IsSelfAdjoint (Lp.mulOp (E := ℂ) (p := 2) W) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext1 v
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_mulOp (E := ℂ) (p := 2) W u,
    Lp.coeFn_mulOp (E := ℂ) (p := 2) W v, hW] with x hu hv hWx
  rw [hu, hv, RCLike.inner_apply, RCLike.inner_apply, smul_eq_mul, smul_eq_mul, map_mul,
    Complex.conj_eq_iff_im.mpr hWx]
  ring

private lemma enorm_mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with hab | hba
  · calc a * b ≤ b * b := by gcongr
      _ = b ^ 2 := (sq b).symm
      _ ≤ a ^ 2 + b ^ 2 := le_add_self
  · calc a * b ≤ a * a := by gcongr
      _ = a ^ 2 := (sq a).symm
      _ ≤ a ^ 2 + b ^ 2 := le_self_add

private lemma integrable_conj_mul_kernel_mul [SFinite μ] {K : α → α → ℂ}
    (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ)) {A B : ℝ≥0}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A) (hB : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B)
    (u v : Lp ℂ 2 μ) :
    Integrable (uncurry fun x y ↦ starRingEnd ℂ ((u : α → ℂ) x) * (K x y * (v : α → ℂ) y))
      (μ.prod μ) := by
  have hmeas : AEStronglyMeasurable
      (uncurry fun x y ↦ starRingEnd ℂ ((u : α → ℂ) x) * (K x y * (v : α → ℂ) y)) (μ.prod μ) :=
    (Complex.continuous_conj.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u).comp_fst).mul
      (hK.mul (Lp.aestronglyMeasurable v).comp_snd)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  let G₁ : α × α → ℝ≥0∞ := fun p ↦ ‖K p.1 p.2‖ₑ * ‖(u : α → ℂ) p.1‖ₑ ^ 2
  let G₂ : α × α → ℝ≥0∞ := fun p ↦ ‖K p.1 p.2‖ₑ * ‖(v : α → ℂ) p.2‖ₑ ^ 2
  have hG₁_meas : AEMeasurable G₁ (μ.prod μ) :=
    hK.eNorm.mul (((Lp.aestronglyMeasurable u).comp_fst.eNorm).pow_const 2)
  have hG₂_meas : AEMeasurable G₂ (μ.prod μ) :=
    hK.eNorm.mul (((Lp.aestronglyMeasurable v).comp_snd.eNorm).pow_const 2)
  have hle : ∫⁻ p : α × α, ‖uncurry (fun x y ↦
        starRingEnd ℂ ((u : α → ℂ) x) * (K x y * (v : α → ℂ) y)) p‖ₑ ∂(μ.prod μ) ≤
      ∫⁻ p : α × α, G₁ p ∂(μ.prod μ) + ∫⁻ p : α × α, G₂ p ∂(μ.prod μ) := by
    calc ∫⁻ p : α × α, ‖uncurry (fun x y ↦
          starRingEnd ℂ ((u : α → ℂ) x) * (K x y * (v : α → ℂ) y)) p‖ₑ ∂(μ.prod μ)
        ≤ ∫⁻ p : α × α, G₁ p + G₂ p ∂(μ.prod μ) := lintegral_mono fun ⟨x, y⟩ ↦ by
          simp only [uncurry_apply_pair, G₁, G₂, eNorm_mul, RCLike.eNorm_conj]
          rw [← mul_add, mul_comm ‖(u : α → ℂ) x‖ₑ, mul_assoc, mul_comm ‖(v : α → ℂ) y‖ₑ]
          exact mul_le_mul_right (enorm_mul_le_sq_add_sq _ _) _
      _ = ∫⁻ p : α × α, G₁ p ∂(μ.prod μ) + ∫⁻ p : α × α, G₂ p ∂(μ.prod μ) :=
          lintegral_add_left' hG₁_meas G₂
  have hG₁_fin : ∫⁻ p : α × α, G₁ p ∂(μ.prod μ) < (⊤ : ℝ≥0∞) := by
    rw [lintegral_prod G₁ hG₁_meas]
    have hinner : ∀ᵐ x ∂μ, ∫⁻ y, G₁ (x, y) ∂μ ≤ (A : ℝ≥0∞) * ‖(u : α → ℂ) x‖ₑ ^ 2 := by
      filter_upwards [hA, hK.prodMk_left] with x hx hKx
      calc ∫⁻ y, ‖K x y‖ₑ * ‖(u : α → ℂ) x‖ₑ ^ 2 ∂μ
          = ‖(u : α → ℂ) x‖ₑ ^ 2 * ∫⁻ y, ‖K x y‖ₑ ∂μ := by
            simp_rw [mul_comm _ (‖(u : α → ℂ) x‖ₑ ^ 2)]
            exact lintegral_const_mul'' _ hKx.eNorm
        _ ≤ ‖(u : α → ℂ) x‖ₑ ^ 2 * (A : ℝ≥0∞) := by gcongr
        _ = (A : ℝ≥0∞) * ‖(u : α → ℂ) x‖ₑ ^ 2 := mul_comm _ _
    have hu_sq : ∫⁻ x, ‖(u : α → ℂ) x‖ₑ ^ 2 ∂μ < (⊤ : ℝ≥0∞) := by
      simpa only [hasFiniteIntegral_iff_eNorm, eNorm_pow, eNorm_norm] using
        (Lp.memLp u).norm.integrable_sq.hasFiniteIntegral
    calc ∫⁻ x, ∫⁻ y, G₁ (x, y) ∂μ ∂μ
        ≤ ∫⁻ x, (A : ℝ≥0∞) * ‖(u : α → ℂ) x‖ₑ ^ 2 ∂μ := lintegral_mono_ae hinner
      _ = (A : ℝ≥0∞) * ∫⁻ x, ‖(u : α → ℂ) x‖ₑ ^ 2 ∂μ :=
          lintegral_const_mul' (A : ℝ≥0∞) _ ENNReal.coe_ne_top
      _ < (⊤ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.coe_lt_top hu_sq
  have hG₂_fin : ∫⁻ p : α × α, G₂ p ∂(μ.prod μ) < (⊤ : ℝ≥0∞) := by
    rw [lintegral_prod_symm G₂ hG₂_meas]
    have hinner : ∀ᵐ y ∂μ, ∫⁻ x, G₂ (x, y) ∂μ ≤ (B : ℝ≥0∞) * ‖(v : α → ℂ) y‖ₑ ^ 2 := by
      filter_upwards [hB, hK.prodMk_right] with y hy hKy
      calc ∫⁻ x, ‖K x y‖ₑ * ‖(v : α → ℂ) y‖ₑ ^ 2 ∂μ
          = ‖(v : α → ℂ) y‖ₑ ^ 2 * ∫⁻ x, ‖K x y‖ₑ ∂μ := by
            simp_rw [mul_comm _ (‖(v : α → ℂ) y‖ₑ ^ 2)]
            exact lintegral_const_mul'' _ hKy.eNorm
        _ ≤ ‖(v : α → ℂ) y‖ₑ ^ 2 * (B : ℝ≥0∞) := by gcongr
        _ = (B : ℝ≥0∞) * ‖(v : α → ℂ) y‖ₑ ^ 2 := mul_comm _ _
    have hv_sq : ∫⁻ y, ‖(v : α → ℂ) y‖ₑ ^ 2 ∂μ < (⊤ : ℝ≥0∞) := by
      simpa only [hasFiniteIntegral_iff_eNorm, eNorm_pow, eNorm_norm] using
        (Lp.memLp v).norm.integrable_sq.hasFiniteIntegral
    calc ∫⁻ y, ∫⁻ x, G₂ (x, y) ∂μ ∂μ
        ≤ ∫⁻ y, (B : ℝ≥0∞) * ‖(v : α → ℂ) y‖ₑ ^ 2 ∂μ := lintegral_mono_ae hinner
      _ = (B : ℝ≥0∞) * ∫⁻ y, ‖(v : α → ℂ) y‖ₑ ^ 2 ∂μ :=
          lintegral_const_mul' (B : ℝ≥0∞) _ ENNReal.coe_ne_top
      _ < (⊤ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.coe_lt_top hv_sq
  exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hG₁_fin, hG₂_fin⟩)

/-- A Hermitian Schur integral kernel `K(y, x) = conj(K(x, y))` a.e. defines a self-adjoint
operator `scalarKernelCLM K 2` on `Lp ℂ 2 μ`. -/
theorem isSelfAdjoint_scalarKernelCLM_of_ae_conj_symm [SFinite μ] {K : α → α → ℂ}
    (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ)) {A B : ℝ≥0}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A) (hB : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B)
    (hK_sym : ∀ᵐ p ∂(μ.prod μ), K p.2 p.1 = starRingEnd ℂ (K p.1 p.2)) :
    _root_.IsSelfAdjoint (scalarKernelCLM K 2 hK hA hB) := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  set T := scalarKernelCLM K 2 hK hA hB
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext1 v
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hint := integrable_conj_mul_kernel_mul hK hA hB u v
  have hlhs : ⟪T u, v⟫_ℂ =
      ∫ y, ∫ x, starRingEnd ℂ ((u : α → ℂ) x) * (K x y * (v : α → ℂ) y) ∂μ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_scalarKernelCLM (hK := hK) (hA := hA) (hB := hB) u,
      ae_integrable_scalarKernel_mul hK hA hB u,
      Measure.ae_ae_of_ae_prod hK_sym] with y hy hint_y hsym_y
    rw [hy, RCLike.inner_apply, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hsym_y] with x hxy
    rw [map_mul, hxy.symm]
    ring
  have hrhs : ⟪u, T v⟫_ℂ =
      ∫ x, ∫ y, starRingEnd ℂ ((u : α → ℂ) x) * (K x y * (v : α → ℂ) y) ∂μ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_scalarKernelCLM (hK := hK) (hA := hA) (hB := hB) v] with x hx
    rw [hx, RCLike.inner_apply, mul_comm _ (starRingEnd ℂ _), ← integral_const_mul]
  rw [hlhs, hrhs, integral_integral_swap hint]

/-- Bounded nonlocal Hamiltonian `Lp.mulOp W - scalarKernelCLM K 2` on `Lp ℂ 2 μ`. -/
@[expose] def nonlocalOp [SFinite μ] (W : Lp ℂ ∞ μ) (K : α → α → ℂ)
    (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ)) {A B : ℝ≥0}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A) (hB : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  Lp.mulOp (E := ℂ) (p := 2) W - scalarKernelCLM K 2 hK hA hB

theorem isSelfAdjoint_nonlocalOp [SFinite μ] {W : Lp ℂ ∞ μ} (hW : ∀ᵐ x ∂μ, (W x).im = 0)
    {K : α → α → ℂ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ)) {A B : ℝ≥0}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A) (hB : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B)
    (hK_sym : ∀ᵐ p ∂(μ.prod μ), K p.2 p.1 = starRingEnd ℂ (K p.1 p.2)) :
    _root_.IsSelfAdjoint (nonlocalOp W K hK hA hB) :=
  (isSelfAdjoint_mulOp_of_ae_im_eq_zero hW).sub
    (isSelfAdjoint_scalarKernelCLM_of_ae_conj_symm hK hA hB hK_sym)

/-- Partial linear map representation of `nonlocalOp W K` on full domain `⊤`. -/
@[expose] def nonlocalPMap [SFinite μ] (W : Lp ℂ ∞ μ) (K : α → α → ℂ)
    (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ)) {A B : ℝ≥0}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A) (hB : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B) :
    Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ :=
  (nonlocalOp W K hK hA hB).toLinearMap.toPMap ⊤

theorem isSelfAdjoint_nonlocalPMap [SFinite μ] {W : Lp ℂ ∞ μ} (hW : ∀ᵐ x ∂μ, (W x).im = 0)
    {K : α → α → ℂ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ)) {A B : ℝ≥0}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A) (hB : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B)
    (hK_sym : ∀ᵐ p ∂(μ.prod μ), K p.2 p.1 = starRingEnd ℂ (K p.1 p.2)) :
    IsSelfAdjoint (nonlocalPMap W K hK hA hB) :=
  LinearPMap.isSelfAdjoint_toPMap_top (isSelfAdjoint_nonlocalOp hW hK hA hB hK_sym)

theorem nonlocalPMap_domain_eq_top [SFinite μ] (W : Lp ℂ ∞ μ) (K : α → α → ℂ)
    (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ)) {A B : ℝ≥0}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A) (hB : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B) :
    (nonlocalPMap W K hK hA hB).domain = ⊤ := rfl

theorem resolvent_inv_nonlocalPMap [SFinite μ] (W : Lp ℂ ∞ μ) (K : α → α → ℂ)
    (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ)) {A B : ℝ≥0}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A) (hB : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B)
    (φ : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) :
    ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ (nonlocalPMap W K hK hA hB).domain,
      φ.resolvent z x ∈ (nonlocalPMap W K hK hA hB).domain :=
  fun _ _ _ _ ↦ trivial

end NonlocalOperators

/-! ### 3. Nonlocal Iterated Commutators and Appendix A (`lemA.1`) -/

section AppendixA

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Every `L∞` multiplication operator commutes with `mulRealLp μ f` as a form commutator. -/
theorem hasBoundedCommutatorCLM_mulOp (W : Lp ℂ ∞ μ) (f : α → ℝ) :
    LinearPMap.HasBoundedCommutatorCLM (mulRealLp μ f) (Lp.mulOp (E := ℂ) (p := 2) W) 0 := by
  intro u v
  rw [L2.inner_def, L2.inner_def, zero_apply, inner_zero_right,
    ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_mulOp (E := ℂ) (p := 2) W (mulRealLp μ f v),
    Lp.coeFn_mulOp (E := ℂ) (p := 2) W (v : Lp ℂ 2 μ),
    coeFn_mulRealLp_apply μ f u, coeFn_mulRealLp_apply μ f v] with x hWu hWv hfu hfv
  simp only [Pi.zero_apply, hWu, hWv, hfu, hfv, RCLike.inner_apply, smul_eq_mul, map_mul,
    Complex.conj_ofReal]
  ring

/-- Sign-preserving kernel commutator step `[-T_{K_k}, M_f] = -T_{K_{k+1}}` matching Eq. `(A.2)`. -/
theorem hasBoundedCommutatorCLM_neg_scalarKernelCLM [SFinite μ] {f : α → ℝ} {K : α → α → ℂ}
    {k : ℕ} {A_k B_k A_succ B_succ : ℝ≥0}
    (hK_k : AEStronglyMeasurable (uncurry (mulCommKernel f K k)) (μ.prod μ))
    (hA_k : ∀ᵐ x ∂μ, ∫⁻ y, ‖mulCommKernel f K k x y‖ₑ ∂μ ≤ A_k)
    (hB_k : ∀ᵐ y ∂μ, ∫⁻ x, ‖mulCommKernel f K k x y‖ₑ ∂μ ≤ B_k)
    (hK_succ : AEStronglyMeasurable (uncurry (mulCommKernel f K (k + 1))) (μ.prod μ))
    (hA_succ : ∀ᵐ x ∂μ, ∫⁻ y, ‖mulCommKernel f K (k + 1) x y‖ₑ ∂μ ≤ A_succ)
    (hB_succ : ∀ᵐ y ∂μ, ∫⁻ x, ‖mulCommKernel f K (k + 1) x y‖ₑ ∂μ ≤ B_succ) :
    have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    LinearPMap.HasBoundedCommutatorCLM (mulRealLp μ f)
      (-scalarKernelCLM (mulCommKernel f K k) 2 hK_k hA_k hB_k)
      (-scalarKernelCLM (mulCommKernel f K (k + 1)) 2 hK_succ hA_succ hB_succ) := by
  intro _ u v
  simp only [neg_apply, inner_neg_right]
  have h := inner_scalarKernelCLM_mulRealLp_sub hK_k hA_k hB_k hK_succ hA_succ hB_succ u v
  linear_combination -h

/-- Base bounded commutator `[Lp.mulOp W - T_K, M_f] = -T_{K_1}` (without requiring
self-adjointness of `W` or `K`). -/
theorem hasBoundedCommutatorCLM_nonlocalOp [SFinite μ] (W : Lp ℂ ∞ μ) {f : α → ℝ}
    {K : α → α → ℂ} {A₀ B₀ A₁ B₁ : ℝ≥0}
    (hK₀ : AEStronglyMeasurable (uncurry K) (μ.prod μ))
    (hA₀ : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A₀) (hB₀ : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B₀)
    (hK₁ : AEStronglyMeasurable (uncurry (mulCommKernel f K 1)) (μ.prod μ))
    (hA₁ : ∀ᵐ x ∂μ, ∫⁻ y, ‖mulCommKernel f K 1 x y‖ₑ ∂μ ≤ A₁)
    (hB₁ : ∀ᵐ y ∂μ, ∫⁻ x, ‖mulCommKernel f K 1 x y‖ₑ ∂μ ≤ B₁) :
    have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    LinearPMap.HasBoundedCommutatorCLM (mulRealLp μ f) (nonlocalOp W K hK₀ hA₀ hB₀)
      (-scalarKernelCLM (mulCommKernel f K 1) 2 hK₁ hA₁ hB₁) := by
  intro _ u v
  have hw := hasBoundedCommutatorCLM_mulOp W f u v
  rw [zero_apply, inner_zero_right] at hw
  have hk := inner_scalarKernelCLM_mulRealLp_sub_zero hK₀ hA₀ hB₀ hK₁ hA₁ hB₁ u v
  simp only [nonlocalOp, sub_apply, neg_apply, inner_sub_right, inner_neg_right]
  linear_combination hw - hk

/-- Self-adjoint form commutator `[nonlocalPMap W K, M_f] = -T_{K_1}`. -/
theorem hasBoundedFormCommutator_nonlocalPMap [SFinite μ] {W : Lp ℂ (⊤ : ℝ≥0∞) μ}
    (hW : ∀ᵐ x ∂μ, (W x).im = 0) {f : α → ℝ} {K : α → α → ℂ} {A₀ B₀ A₁ B₁ : ℝ≥0}
    (hK₀ : AEStronglyMeasurable (uncurry K) (μ.prod μ))
    (hA₀ : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A₀) (hB₀ : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B₀)
    (hK_sym : ∀ᵐ p ∂(μ.prod μ), K p.2 p.1 = starRingEnd ℂ (K p.1 p.2))
    (hK₁ : AEStronglyMeasurable (uncurry (mulCommKernel f K 1)) (μ.prod μ))
    (hA₁ : ∀ᵐ x ∂μ, ∫⁻ y, ‖mulCommKernel f K 1 x y‖ₑ ∂μ ≤ A₁)
    (hB₁ : ∀ᵐ y ∂μ, ∫⁻ x, ‖mulCommKernel f K 1 x y‖ₑ ∂μ ≤ B₁) :
    have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    LinearPMap.HasBoundedFormCommutator (mulRealLp μ f) (nonlocalPMap W K hK₀ hA₀ hB₀)
      (-scalarKernelCLM (mulCommKernel f K 1) 2 hK₁ hA₁ hB₁) := by
  intro _ u v _ huφ _ hvφ
  have hclm := hasBoundedCommutatorCLM_nonlocalOp W hK₀ hA₀ hB₀ hK₁ hA₁ hB₁
    ⟨u, huφ⟩ ⟨v, hvφ⟩
  have hadj : ⟪nonlocalOp W K hK₀ hA₀ hB₀ u, mulRealLp μ f ⟨v, hvφ⟩⟫_ℂ =
      ⟪u, nonlocalOp W K hK₀ hA₀ hB₀ (mulRealLp μ f ⟨v, hvφ⟩)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_nonlocalOp hW hK₀ hA₀ hB₀ hK_sym)]
  simpa [nonlocalPMap, hadj] using hclm

/-- Full `L`-Lipschitz Schur family of iterated commutators `-T_{K_k}` (`1 ≤ k ≤ n + 1`) for a
nonlocal Hamiltonian `nonlocalPMap W K`: establishes `(C2)`, `[B_k, M_f] = B_{k+1}`, and the
repaired Appendix A (`lemA.1`) operator-norm bound `‖B k‖ ≤ L^k √(A_k B_k)`. -/
theorem lemA1_lipschitz_schur [PseudoMetricSpace α] [SFinite μ]
    {W : Lp ℂ (⊤ : ℝ≥0∞) μ} (hW : ∀ᵐ x ∂μ, (W x).im = 0) {K : α → α → ℂ}
    (hK₀ : AEStronglyMeasurable (uncurry K) (μ.prod μ)) {A B : ℕ → ℝ≥0}
    (hA₀ : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A 0) (hB₀ : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B 0)
    (hK_sym : ∀ᵐ p ∂(μ.prod μ), K p.2 p.1 = starRingEnd ℂ (K p.1 p.2))
    {f : α → ℝ} (hf : Measurable f) {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ x y, |f y - f x| ≤ L * dist x y) (n : ℕ)
    (hA : ∀ m ∈ Finset.Icc 1 (n + 1),
      ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ m) ∂μ ≤ A m)
    (hB : ∀ m ∈ Finset.Icc 1 (n + 1),
      ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ m) ∂μ ≤ B m) :
    ∃ B_op : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      LinearPMap.HasBoundedFormCommutator (mulRealLp μ f)
        (nonlocalPMap W K hK₀ hA₀ hB₀) (B_op 1) ∧
      LinearPMap.IsIteratedCommutatorSeq (mulRealLp μ f) B_op n ∧
      (∀ k, 1 ≤ k → k ≤ n + 1 → ‖B_op k‖ ≤ L ^ k * Real.sqrt ((A k : ℝ) * (B k : ℝ))) := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hKm (k : ℕ) : AEStronglyMeasurable (uncurry (mulCommKernel f K k)) (μ.prod μ) :=
    aestronglyMeasurable_mulCommKernel hf hK₀ k
  have hAm (k : ℕ) (hk : k ≤ n + 1) : ∀ᵐ x ∂μ, ∫⁻ y, ‖mulCommKernel f K k x y‖ₑ ∂μ ≤
      ((NNReal.mk L hL ^ k * A k : ℝ≥0) : ℝ≥0∞) :=
    ae_lintegral_enorm_mulCommKernel_row_le hL hf_lip <| by
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa only [pow_zero, ENNReal.ofReal_one, mul_one] using hA₀
      · exact hA k (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hk0, hk⟩)
  have hBm (k : ℕ) (hk : k ≤ n + 1) : ∀ᵐ y ∂μ, ∫⁻ x, ‖mulCommKernel f K k x y‖ₑ ∂μ ≤
      ((NNReal.mk L hL ^ k * B k : ℝ≥0) : ℝ≥0∞) :=
    ae_lintegral_enorm_mulCommKernel_col_le hL hf_lip <| by
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa only [pow_zero, ENNReal.ofReal_one, mul_one] using hB₀
      · exact hB k (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hk0, hk⟩)
  let B_op : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := fun k ↦
    if hk : k ≤ n + 1 then -scalarKernelCLM (mulCommKernel f K k) 2 (hKm k) (hAm k hk) (hBm k hk)
    else 0
  refine ⟨B_op, ?_, ?_, ?_⟩
  · have h1 : (1 : ℕ) ≤ n + 1 := Nat.succ_pos n
    simpa [B_op, h1] using hasBoundedFormCommutator_nonlocalPMap hW hK₀ hA₀ hB₀ hK_sym
      (hKm 1) (hAm 1 h1) (hBm 1 h1)
  · intro k _ hkn
    have hk1 : k ≤ n + 1 := Nat.le_succ_of_le hkn
    have hk2 : k + 1 ≤ n + 1 := Nat.succ_le_succ hkn
    simpa [B_op, hk1, hk2] using hasBoundedCommutatorCLM_neg_scalarKernelCLM
      (hKm k) (hAm k hk1) (hBm k hk1) (hKm (k + 1)) (hAm (k + 1) hk2) (hBm (k + 1) hk2)
  · intro k _ hk
    simp only [B_op, hk, ↓reduceDIte, norm_neg]
    exact norm_scalarKernelCLM_mulCommKernel_le hf hL hf_lip hK₀ hk hA hB hA₀ hB₀

/-- Radial convolution specialization (`MVENonLoc7.tex`, Eqs. `(1.3)`, `(k-cond1)`, `(j-cond)`):
for `K(x, y) = J(x - y)` on `EuclideanSpace ℝ (Fin d)` with `J(-z) = conj(J z)` a.e. and finite
moments `0 ≤ m ≤ n + 1`, `nonlocalPMap W K` is self-adjoint and satisfies `(C2)` with
`‖B_k‖ ≤ L^k ∫ ‖z‖^k ‖J(z)‖ dz`. -/
theorem lemA1_radialConvolution {d n : ℕ}
    {W : Lp ℂ (⊤ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hW : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), (W x).im = 0)
    {J : EuclideanSpace ℝ (Fin d) → ℂ} (hJ_meas : AEStronglyMeasurable J volume)
    (hJ_sym : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), J (-z) = starRingEnd ℂ (J z))
    (hJ : ∀ m ∈ Finset.Icc 0 (n + 1),
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ m * ‖J z‖) volume)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ x y, |f y - f x| ≤ L * dist x y) :
    let K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun x y ↦ J (x - y)
    let hschur := radialConvolution_moment_schur hJ
    let H₀ := nonlocalPMap W K (aestronglyMeasurable_sub_kernel hJ_meas) hschur.1 hschur.2.1
    IsSelfAdjoint H₀ ∧
    ∃ B_op : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      LinearPMap.HasBoundedFormCommutator (mulRealLp volume f) H₀ (B_op 1) ∧
      LinearPMap.IsIteratedCommutatorSeq (mulRealLp volume f) B_op n ∧
      (∀ k, 1 ≤ k → k ≤ n + 1 →
        ‖B_op k‖ ≤ L ^ k * ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ k * ‖J z‖ ∂volume) := by
  intro K hschur H₀
  have hK_sym : ∀ᵐ p ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume),
      K p.2 p.1 = starRingEnd ℂ (K p.1 p.2) := by
    obtain ⟨N, hSN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hJ_sym)
    let E : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      (fun p ↦ p.1 - p.2) ⁻¹' N
    have hE_meas : MeasurableSet E := hN_meas.preimage (measurable_fst.sub measurable_snd)
    have hE_null : ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) E = 0 := by
      rw [Measure.prod_apply_symm hE_meas]
      calc ∫⁻ y, volume ((fun x : EuclideanSpace ℝ (Fin d) ↦ (x, y)) ⁻¹' E) ∂volume
          = ∫⁻ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ≥0∞) ∂volume := by
            refine lintegral_congr fun y ↦ ?_
            have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, y)) ⁻¹' E =
                (fun x ↦ x + (-y)) ⁻¹' N := by
              ext x; simp [E, sub_eq_add_neg]
            rw [hpre, measure_preimage_add_right volume (-y) N, hN_null]
        _ = 0 := lintegral_zero
    refine ae_iff.mpr (measure_mono_null (fun p hp ↦ ?_) hE_null)
    by_contra hpE
    have hpS : p.1 - p.2 ∉ {z : EuclideanSpace ℝ (Fin d) | J (-z) ≠ starRingEnd ℂ (J z)} :=
      fun hmem ↦ hpE (hSN hmem)
    simp only [Set.mem_ofPred_eq, not_not, neg_sub] at hpS
    exact hp hpS
  refine ⟨isSelfAdjoint_nonlocalPMap hW (aestronglyMeasurable_sub_kernel hJ_meas)
    hschur.1 hschur.2.1 hK_sym, ?_⟩
  obtain ⟨B_op, hHB, hB, hnorm⟩ := lemA1_lipschitz_schur hW
    (aestronglyMeasurable_sub_kernel hJ_meas) hschur.1 hschur.2.1 hK_sym hf hL hf_lip n
    hschur.2.2.1 hschur.2.2.2
  refine ⟨B_op, hHB, hB, fun k hk1 hkn ↦ (hnorm k hk1 hkn).trans_eq ?_⟩
  have hnn : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ k * ‖J z‖ ∂volume :=
    integral_nonneg fun z ↦ by positivity
  rw [Real.sqrt_mul_self (NNReal.coe_nonneg _), Real.coe_toNNReal _ hnn]

end AppendixA

end Papers.arxiv_2409_10873

end
