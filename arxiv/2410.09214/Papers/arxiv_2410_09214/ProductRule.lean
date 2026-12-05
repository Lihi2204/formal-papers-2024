module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.W1pMultiplier
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Distribution.Mass.PolarDensity
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Product Rule, Anzellotti Pairing, and $W^{1,\infty}$ Normal Trace

This module formalizes the product rule for extended divergence-measure fields against scalar
multipliers in $W^{1,\infty}(\Omega)$, the Anzellotti-type pairing measure
$\overline{\nabla\phi \cdot \mathbf{F}}$, and the extension of the interior normal trace to
$W^{1,\infty}(\Omega)$ from Section 2.2 (lines 747–890) of Gui-Qiang G. Chen, Christopher Irving,
and Monica Torres, *Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes*
(`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations

- **Anzellotti pairing and product rule**: `isExtendedDivMeasure_w1pTop_smul`, `anzellottiPairing`,
  `divMeasure_w1pTop_smul`, `tendsto_integral_mollified_gradient_anzellottiPairing`,
  `variation_anzellottiPairing_le`, `anzellottiPairing_eq_withDensity_of_contDiffOn`,
  `divMeasure_w1pTop_smul_of_contDiffOn`, `anzellottiPairing_w1pTopMul`,
  `anzellottiPairing_restrict`, and `anzellottiPairingLip`.
- **Extended normal trace on $W^{1,\infty}(\Omega)$**: `normalTraceW1Infty`,
  `normalTraceW1InftyCLM`, `normalTraceW1Infty_eq_neg_integral_sub`,
  `normalTraceW1Infty_eq_normalTraceC1`, `normalTraceW1Infty_eq_integral_of_hasNormalTraceMeasure`,
  `abs_normalTraceW1Infty_le_add`, `abs_normalTraceW1Infty_le`, and `normalTraceW1Infty_w1pTopOne`.

## Source correspondence

- Lines 747–834, Theorem 2.7 (`\label{productrule}`, Eqs. `\label{productrule1}`,
  `\label{eq:pairing_limit}`, `\label{eq:product_measure_bound}`):
  `isExtendedDivMeasure_w1pTop_smul`, `anzellottiPairing`, `divMeasure_w1pTop_smul`,
  `tendsto_integral_mollified_gradient_anzellottiPairing`, and `variation_anzellottiPairing_le`.
- Lines 835–852, Remark 2.8 (`\label{productrulesmooth}`):
  `anzellottiPairing_eq_withDensity_of_contDiffOn`, `anzellottiPairing_eq_withDensity_of_contDiff`,
  and `divMeasure_w1pTop_smul_of_contDiffOn`.
- Lines 854–889, Corollary 2.9 (`\label{cor:normaltrace_lipschitz_extension}`) and
  Eq. 2.22 (`\label{eq:trace_balance_law}`): `normalTraceW1Infty`, `normalTraceW1InftyCLM`,
  `normalTraceW1Infty_eq_neg_integral_sub`, `normalTraceW1Infty_eq_normalTraceC1`,
  `normalTraceW1Infty_eq_integral_of_hasNormalTraceMeasure`, `abs_normalTraceW1Infty_le_add`,
  `abs_normalTraceW1Infty_le`, and `normalTraceW1Infty_w1pTopOne`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology
  Papers.arxiv_2410_09214

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 1. Anzellotti pairing and product rule -/

section ProductRule
variable {n : ℕ}

private lemma norm_innerSL_le_one :
    ‖(innerSL ℝ : Euc (Fin n) →L[ℝ] Euc (Fin n) →L[ℝ] ℝ)‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun u ↦ ?_; rw [one_mul]
  exact opNorm_le_bound _ (norm_nonneg u) fun w ↦ by simpa using abs_real_inner_le_norm u w

private lemma tsupport_gradient_subset (φ : Euc (Fin n) → ℝ) :
    tsupport (gradient φ) ⊆ tsupport φ := by
  refine closure_minimal (fun _ hx ↦ ?_) (isClosed_tsupport φ); by_contra hx'
  exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hx'])

private lemma continuous_gradient_of_contDiff {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (gradient φ) :=
  (InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
    (hφ.continuous_fderiv one_ne_zero)

private lemma hasCompactSupport_gradient {φ : Euc (Fin n) → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (gradient φ) :=
  hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradient_subset φ)

private lemma gradient_mul_at {f g : Euc (Fin n) → ℝ} {x : Euc (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y * g y) x = g x • gradient f x + f x • gradient g x := by
  have hfd := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change (InnerProductSpace.toDual ℝ (Euc (Fin n))).symm (fderiv ℝ (f * g) x) = _
  rw [hfd, map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul, add_comm]
  rfl

private lemma integrable_smul_of_hasCompactSupport_left (F : VecM n) {a : Euc (Fin n) → ℝ}
    {b : Euc (Fin n) → Euc (Fin n)} (ha : Continuous a) (hb : Continuous b)
    (hca : HasCompactSupport a) : F.Integrable (fun x ↦ a x • b x) :=
  (ha.smul hb).integrable_of_hasCompactSupport
    (hca.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left a b))

private lemma integrable_smul_of_hasCompactSupport_right {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    (μ : VectorMeasure (Euc (Fin n)) E₂) [IsFiniteMeasure μ.variation]
    {a : Euc (Fin n) → ℝ} {b : Euc (Fin n) → E₁} (ha : Continuous a) (hb : Continuous b)
    (hcb : HasCompactSupport b) : μ.Integrable (fun x ↦ a x • b x) :=
  (ha.smul hb).integrable_of_hasCompactSupport
    (hcb.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right a b))

private lemma continuous_smul_of_continuousOn_tsupport_subset {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {φ : Euc (Fin n) → ℝ} (hφ : ContinuousOn φ Ω) {g : Euc (Fin n) → E}
    (hg : Continuous g) (hsupp : tsupport g ⊆ Ω) :
    Continuous (fun x ↦ φ x • g x) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ Ω
  · exact (hφ.continuousAt (hΩ.mem_nhds hx)).smul hg.continuousAt
  · refine (continuousAt_const (y := (0 : E))).congr ?_
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds fun hm ↦ hx (hsupp hm)] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

private lemma norm_integral_innerSL_le (F : VecM n) {g : Euc (Fin n) → Euc (Fin n)}
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, ‖g x‖ ≤ C) :
    ‖∫ᵛ x, g x ∂[innerSL ℝ; F]‖ ≤ C * F.variation.real univ :=
  (VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ hC)).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC0 norm_innerSL_le_one)
      measureReal_nonneg)

private lemma norm_integral_mulRR_le (σ : SignM n) {f : Euc (Fin n) → ℝ}
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, |f x| ≤ C) :
    ‖∫ᵛ x, f x ∂[mulRR; σ]‖ ≤ C * σ.variation.real univ := by
  have hop : ‖mulRR‖ ≤ 1 := by simp
  exact (VectorMeasure.norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hC x))).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC0 hop) measureReal_nonneg)

private lemma norm_integral_eq_zero_compl_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (hB : ‖B‖ ≤ 1) (μ : VectorMeasure (Euc (Fin n)) E₂)
    [IsFiniteMeasure μ.variation] {S : Set (Euc (Fin n))} (hS : MeasurableSet S)
    {f : Euc (Fin n) → E₁} (hf : μ.Integrable f) (h0 : ∀ x ∈ Sᶜ, f x = 0)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, ‖f x‖ ≤ C) :
    ‖∫ᵛ x, f x ∂[B; μ]‖ ≤ C * (μ.variation S).toReal := by
  have hcompl : ∫ᵛ x in Sᶜ, f x ∂[B; μ] = 0 :=
    VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero h0
  rw [← VectorMeasure.setIntegral_add_compl hS hf, hcompl, add_zero]
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ hC)).trans ?_
  rw [VectorMeasure.variation_restrict hS, Measure.real_def, Measure.restrict_apply_univ]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC0 hB) ENNReal.toReal_nonneg

private lemma integral_restrict_eq_of_tsupport_subset_meas (σ : SignM n)
    {W : Set (Euc (Fin n))} (hW : MeasurableSet W) {φ : Euc (Fin n) → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ W) :
    ∫ᵛ x, φ x ∂[mulRR; σ.restrict W] = ∫ᵛ x, φ x ∂[mulRR; σ] := by
  have hcompl : ∫ᵛ x in Wᶜ, φ x ∂[mulRR; σ] = 0 :=
    VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsφ hm)
  have hadd := VectorMeasure.setIntegral_add_compl (μ := σ) (B := mulRR) hW
    (hφ.integrable_of_hasCompactSupport hcφ)
  rwa [hcompl, add_zero] at hadd

private lemma tendsto_integral_smul_of_tendstoUniformlyOn {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (hB : ‖B‖ ≤ 1) (μ : VectorMeasure (Euc (Fin n)) E₂)
    [IsFiniteMeasure μ.variation] {Ω K : Set (Euc (Fin n))} (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {f : ℝ → Euc (Fin n) → ℝ} {φ : Euc (Fin n) → ℝ}
    (hunif : TendstoUniformlyOn f φ (𝓝[>] 0) K)
    (hf_cont : ∀ {δ : ℝ}, 0 < δ → Continuous (f δ)) (hφ_cont : ContinuousOn φ Ω)
    {g : Euc (Fin n) → E₁} (hg_cont : Continuous g) (hcg : HasCompactSupport g)
    (hsg : tsupport g ⊆ K) :
    Tendsto (fun δ ↦ ∫ᵛ x, f δ x • g x ∂[B; μ]) (𝓝[>] 0)
      (𝓝 (∫ᵛ x, Ω.indicator φ x • g x ∂[B; μ])) := by
  obtain ⟨Mg, hMg⟩ := hg_cont.norm.bddAbove_range_of_hasCompactSupport hcg.norm
  have hind_cont : ContinuousOn (Ω.indicator φ) Ω := hφ_cont.congr fun _ hy ↦ indicator_of_mem hy φ
  have hf_int : μ.Integrable (fun x ↦ Ω.indicator φ x • g x) :=
    (continuous_smul_of_continuousOn_tsupport_subset hΩ hind_cont hg_cont
      (hsg.trans hKΩ)).integrable_of_hasCompactSupport
      (hcg.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _))
  rw [Metric.tendsto_nhds]; intro ε hε
  let C : ℝ := (max Mg 0 + 1) * (μ.variation.real univ + 1)
  have hC : 0 < C := by positivity
  filter_upwards [self_mem_nhdsWithin,
    Metric.tendstoUniformlyOn_iff.mp hunif (ε / C) (div_pos hε hC)] with δ hδ hdist
  have hintδ := integrable_smul_of_hasCompactSupport_right μ (hf_cont hδ) hg_cont hcg
  rw [dist_eq_norm, ← VectorMeasure.integral_fun_sub hintδ hf_int]
  have hb (x : Euc (Fin n)) :
      ‖f δ x • g x - Ω.indicator φ x • g x‖ ≤ (ε / C) * (max Mg 0 + 1) := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    by_cases hx : x ∈ tsupport g
    · have hd := (hdist x (hsg hx)).le; rw [Real.dist_eq, abs_sub_comm] at hd
      rw [indicator_of_mem (hKΩ (hsg hx))]
      exact mul_le_mul hd ((hMg ⟨x, rfl⟩).trans ((le_max_left _ _).trans (by linarith)))
        (norm_nonneg _) (div_pos hε hC).le
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero]; positivity
  refine ((VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ hb)).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hB)
      measureReal_nonneg)).trans_lt ?_
  calc (ε / C) * (max Mg 0 + 1) * μ.variation.real univ
      < (ε / C) * ((max Mg 0 + 1) * (μ.variation.real univ + 1)) := by
        rw [mul_assoc]
        exact mul_lt_mul_of_pos_left
          (mul_lt_mul_of_pos_left (by linarith) (by positivity)) (div_pos hε hC)
    _ = ε := div_mul_cancel₀ ε hC.ne'

private lemma mollified_gradient_ibp_limit {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {F : VecM n} (hF : IsExtendedDivMeasure Ω F) {φ : Euc (Fin n) → ℝ}
    (hφ_cont : ContinuousOn φ Ω) (hφ_loc : LocallyIntegrable (Ω.indicator φ) volume)
    {ρ : Euc (Fin n) → ℝ} (hρ : IsStandardMollifier ρ)
    {ψ : Euc (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hcψ : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ Ω) :
    Tendsto (fun δ ↦ ∫ᵛ x, ψ x • gradient (mollifyOn Ω φ ρ δ) x ∂[innerSL ℝ; F]) (𝓝[>] 0)
      (𝓝 (-∫ᵛ x, (Ω.indicator φ x) • gradient ψ x ∂[innerSL ℝ; F] -
        ∫ᵛ x, ψ x * Ω.indicator φ x ∂[mulRR; divMeasure Ω F])) := by
  have hunif := tendstoUniformlyOn_mollifyOn hΩ hφ_cont hφ_loc hρ hcψ.isCompact hsupp
  have hcd_grad := continuous_gradient_of_contDiff hψ
  have hcg := hasCompactSupport_gradient hcψ
  have h_id {δ : ℝ} (hδ : 0 < δ) :
      ∫ᵛ x, ψ x • gradient (mollifyOn Ω φ ρ δ) x ∂[innerSL ℝ; F] =
        -∫ᵛ x, mollifyOn Ω φ ρ δ x • gradient ψ x ∂[innerSL ℝ; F] -
          ∫ᵛ x, ψ x * mollifyOn Ω φ ρ δ x ∂[mulRR; divMeasure Ω F] := by
    let φδ := mollifyOn Ω φ ρ δ
    have hcdδ : ContDiff ℝ 1 φδ :=
      (contDiff_mollifyOn hΩ.measurableSet hφ_loc hρ hδ).of_le (by simp)
    have hibp := integral_divMeasure_eq_neg_integral_gradient hΩ hF (hψ.mul hcdδ) hcψ.mul_right
      (tsupport_mul_subset_left.trans hsupp)
    have hleib :
        gradient (fun x ↦ ψ x * φδ x) = fun x ↦ φδ x • gradient ψ x + ψ x • gradient φδ x :=
      funext fun x ↦ gradient_mul_at (hψ.differentiable one_ne_zero x)
        (hcdδ.differentiable one_ne_zero x)
    have hint1 := integrable_smul_of_hasCompactSupport_right F hcdδ.continuous hcd_grad hcg
    have hint2 := integrable_smul_of_hasCompactSupport_left F hψ.continuous
      (continuous_gradient_of_contDiff hcdδ) hcψ
    rw [hleib, VectorMeasure.integral_fun_add hint1 hint2] at hibp
    linarith [hibp]
  have ht1 := tendsto_integral_smul_of_tendstoUniformlyOn (innerSL ℝ) norm_innerSL_le_one F
    hΩ hsupp hunif (fun hδ ↦ (contDiff_mollifyOn hΩ.measurableSet hφ_loc hρ hδ).continuous)
    hφ_cont hcd_grad hcg (tsupport_gradient_subset ψ)
  have ht2 := tendsto_integral_smul_of_tendstoUniformlyOn mulRR (by simp) (divMeasure Ω F)
    hΩ hsupp hunif (fun hδ ↦ (contDiff_mollifyOn hΩ.measurableSet hφ_loc hρ hδ).continuous)
    hφ_cont hψ.continuous hcψ subset_rfl
  simp_rw [smul_eq_mul, mul_comm _ (ψ _)] at ht2
  exact (ht1.neg.sub ht2).congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hδ ↦
    (h_id hδ).symm)

private lemma variation_signedMeasure_le_of_smooth_bound {Ω : Opens (Euc (Fin n))}
    {σ : SignM n} (hσ : IsConcentratedOn σ (Ω : Set (Euc (Fin n))))
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hbdd : ∀ (A : Set (Euc (Fin n))), IsOpen A → A ⊆ Ω →
      ∀ ψ : Euc (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ A →
        (∀ x, |ψ x| ≤ 1) → ‖∫ᵛ x, ψ x ∂[mulRR; σ]‖ₑ ≤ c * μ A) :
    σ.variation ≤ c • μ := by
  let T : 𝓓(Ω, ℝ) →L[ℝ] ℝ := signedMeasureDist Ω σ
  have hle_T : Distribution.mass T ≤ 1 * ‖mulRR‖ₑ * σ.variation univ :=
    Distribution.mass_le_iff.mpr fun φ hφ1 ↦ by
      rw [show T φ = ∫ᵛ x, φ x ∂[mulRR; σ] from signedMeasureDist_apply Ω σ φ]
      exact VectorMeasure.eNorm_integral_le_of_eNorm_le_const (ae_of_all _ fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_le_one]; exact hφ1 x)
  have hlt_T : 1 * ‖mulRR‖ₑ * σ.variation univ < ⊤ := by
    rw [one_mul]; exact ENNReal.mul_lt_top eNorm_lt_top (measure_lt_top σ.variation univ)
  have hmass : Distribution.mass T < ⊤ := hle_T.trans_lt hlt_T
  have hloc := Distribution.hasLocallyFiniteMass_of_mass_ne_top T hmass.ne
  let μ₀ : Measure Ω := Distribution.massMeasure T
  have : IsFiniteMeasure μ₀ := ⟨(Distribution.massMeasure_univ hloc).trans_lt hmass⟩
  let s : Ω → ℝ := fun y ↦ Distribution.polarDensity T y 1
  have hs_meas : Measurable s :=
    (apply ℝ ℝ (1 : ℝ)).measurable.comp Distribution.measurable_polarDensity
  have hs_norm : ∀ᵐ y ∂μ₀, ‖s y‖ = 1 := by
    filter_upwards [Distribution.ae_norm_polarDensity_eq_one hloc] with y hy
    have h1 : ‖s y‖ ≤ ‖Distribution.polarDensity T y‖ := by
      simpa [s] using (Distribution.polarDensity T y).le_opNorm 1
    refine le_antisymm (h1.trans_eq hy)
      (hy.symm.trans_le <| opNorm_le_bound _ (norm_nonneg (s y)) fun r ↦ by
        have hr : Distribution.polarDensity T y r = r * s y := by
          simpa [s, mul_comm] using (Distribution.polarDensity T y).map_smul r 1
        rw [hr, norm_mul, mul_comm])
  have hs_int : Integrable s μ₀ :=
    Integrable.of_bound hs_meas.aestronglyMeasurable 1 (hs_norm.mono fun _ h ↦ h.le)
  have hemb : MeasurableEmbedding (Subtype.val : Ω → Euc (Fin n)) :=
    MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  let σ' : SignM n := (μ₀.withDensityᵥ s).map Subtype.val
  have hσ'_conc : IsConcentratedOn σ' (Ω : Set (Euc (Fin n))) := by
    rw [isConcentratedOn_iff, hemb.variation_map, Measure.variation_withDensityᵥ hs_int,
      Measure.map_apply hemb.measurable Ω.isOpen.measurableSet.compl]
    have hpre : (Subtype.val : Ω → Euc (Fin n)) ⁻¹' (Ω : Set _)ᶜ = ∅ := by
      ext y; exact ⟨fun hy ↦ hy y.2, False.elim⟩
    simp [hpre]
  have hσ_eq : σ = σ' :=
    signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq Ω.isOpen hσ hσ'_conc
      fun φ hφ hcφ hsφ ↦ by
        let φ₀ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hcφ, hsφ⟩
        have hTφ : ∫ᵛ x, φ x ∂[mulRR; σ] = T φ₀ := (signedMeasureDist_apply Ω σ φ₀).symm
        rw [hemb.integral_map_vectorMeasure, hTφ]
        change T φ₀ = ∫ᵛ y : Ω, φ₀ y ∂[mulRR; μ₀.withDensityᵥ s]
        rw [VectorMeasure.integral_mul_withDensityᵥ hs_int,
          Distribution.apply_eq_integral_polarDensity hloc φ₀]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by
          simpa [s] using (Distribution.polarDensity T y).map_smul (φ₀ y) 1)
  have hσ_var_open {A : Set (Euc (Fin n))} (hA : IsOpen A) (hAΩ : A ⊆ Ω) :
      σ.variation A ≤ (c • μ) A := by
    rw [hσ_eq, hemb.variation_map, Measure.variation_withDensityᵥ hs_int]
    have hae1 : (fun y ↦ ‖s y‖ₑ) =ᵐ[μ₀] 1 := hs_norm.mono fun _ hy ↦ by simp [← ofReal_norm, hy]
    rw [withDensity_congr_ae hae1, withDensity_one,
      Measure.map_apply hemb.measurable hA.measurableSet,
      Distribution.massMeasure_preimage_coe hloc hA, Distribution.localMass_le_iff]
    intro φ hφA hφ1
    rw [show T φ = _ from signedMeasureDist_apply Ω σ φ]
    exact hbdd A hA hAΩ φ φ.contDiff φ.hasCompactSupport hφA
      fun x ↦ (Real.norm_eq_abs _).symm.trans_le (hφ1 x)
  have : IsFiniteMeasure (c • μ) := ⟨by
    rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ univ)⟩
  refine Measure.le_iff'.mpr fun E ↦ ?_
  rw [E.measure_eq_iInf_isOpen σ.variation, E.measure_eq_iInf_isOpen (c • μ)]
  refine iInf₂_mono fun U _ ↦ iInf_mono fun hU ↦ ?_
  have hsplit : σ.variation U = σ.variation (U ∩ Ω) := by
    have h0 : σ.variation (U \ Ω) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) (isConcentratedOn_iff.mp hσ)
    nth_rw 1 [← inter_union_sdiff U (Ω : Set _)]
    rw [measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (hU.measurableSet.diff Ω.isOpen.measurableSet), h0, add_zero]
  rw [hsplit]
  exact (hσ_var_open (hU.inter Ω.isOpen) inter_subset_right).trans (measure_mono inter_subset_left)

/-- Multiplying an extended divergence-measure field $\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}
(\Omega)$ by a function $u \in W^{1,\infty}(\Omega)$ yields a field in
$\mathcal{DM}^{\mathrm{ext}}(\Omega)$. -/
theorem isExtendedDivMeasure_w1pTop_smul (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (u : TauCeti.W1p volume Ω ⊤) :
    IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) (smulVectorMeasure (w1pTopRep Ω u) F) := by
  let φ := w1pTopRep Ω u
  obtain ⟨ρ, hρ⟩ := exists_isStandardMollifier (n := n)
  rw [isExtendedDivMeasure_iff]
  refine ⟨isConcentratedOn_smulVectorMeasure φ hF.isConcentratedOn, ?_⟩
  rw [divTotalVariation_eq_iSup_smooth Ω.isOpen]
  let B : ℝ := ‖TauCeti.W1p.value u‖ * (divMeasure (Ω : Set _) F).variation.real univ +
    ‖TauCeti.W1p.gradient u‖ * F.variation.real univ
  refine (iSup_le fun ψ ↦ iSup_le fun hψ ↦ iSup_le fun hcψ ↦ iSup_le fun hsupp ↦
    iSup_le fun hbdd ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := B))
  refine ENNReal.ofReal_le_ofReal ?_
  have hlim := mollified_gradient_ibp_limit Ω.isOpen hF (continuousOn_w1pTopRep Ω u)
    (locallyIntegrable_w1pTopRep Ω u) hρ (hψ.of_le (by simp)) hcψ hsupp
  rw [indicator_w1pTopRep] at hlim
  obtain ⟨r, hr, hrΩ⟩ := hcψ.isCompact.exists_cthickening_subset_open Ω.isOpen hsupp
  have hle_lim : |-∫ᵛ x, φ x • gradient ψ x ∂[innerSL ℝ; F] -
      ∫ᵛ x, ψ x * φ x ∂[mulRR; divMeasure (Ω : Set _) F]| ≤
        ‖TauCeti.W1p.gradient u‖ * F.variation.real univ := by
    refine le_of_tendsto hlim.abs ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
    rw [← Real.norm_eq_abs]
    refine norm_integral_innerSL_le F ‖TauCeti.W1p.gradient u‖ (norm_nonneg _) fun x ↦ ?_
    by_cases hx : x ∈ tsupport ψ
    · have hcb : closedBall x δ ⊆ (Ω : Set _) := fun y hy ↦
        hrΩ (mem_cthickening_of_dist_le y x r _ hx ((mem_closedBall.mp hy).trans hδ.2.le))
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hbdd x)).trans
        (norm_gradient_mollifyOn_w1pTopRep_le Ω u hρ hδ.1 hcb)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hdiv_le : |∫ᵛ x, ψ x * φ x ∂[mulRR; divMeasure (Ω : Set _) F]| ≤
      ‖TauCeti.W1p.value u‖ * (divMeasure (Ω : Set _) F).variation.real univ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_mulRR_le _ ‖TauCeti.W1p.value u‖ (norm_nonneg _) fun x ↦ ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hbdd x)).trans (abs_w1pTopRep_le Ω u x)
  rw [integral_innerSL_smulVectorMeasure F (integrable_w1pTopRep F Ω u)]
  have h2 := abs_add_le
    (-∫ᵛ x, φ x • gradient ψ x ∂[innerSL ℝ; F] -
      ∫ᵛ x, ψ x * φ x ∂[mulRR; divMeasure (Ω : Set _) F])
    (∫ᵛ x, ψ x * φ x ∂[mulRR; divMeasure (Ω : Set _) F])
  rw [sub_add_cancel, abs_neg] at h2
  linarith [le_abs_self (∫ᵛ x, φ x • gradient ψ x ∂[innerSL ℝ; F]), h2, hle_lim, hdiv_le]

/-- The Anzellotti-type pairing measure $\overline{\nabla u \cdot \mathbf{F}}$ on $\Omega$ for
$\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$ and $u \in W^{1,\infty}(\Omega)$. -/
noncomputable def anzellottiPairing (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (u : TauCeti.W1p volume Ω ⊤) : SignM n :=
  divMeasure (Ω : Set (Euc (Fin n))) (smulVectorMeasure (w1pTopRep Ω u) F) -
    signedSmul (w1pTopRep Ω u) (divMeasure (Ω : Set (Euc (Fin n))) F)

theorem anzellottiPairing_def (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (u : TauCeti.W1p volume Ω ⊤) :
    anzellottiPairing Ω F u =
      divMeasure (Ω : Set (Euc (Fin n))) (smulVectorMeasure (w1pTopRep Ω u) F) -
        signedSmul (w1pTopRep Ω u) (divMeasure (Ω : Set (Euc (Fin n))) F) := (rfl)

@[simp] theorem isConcentratedOn_anzellottiPairing (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (u : TauCeti.W1p volume Ω ⊤) :
    IsConcentratedOn (anzellottiPairing Ω F u) (Ω : Set (Euc (Fin n))) :=
  (isConcentratedOn_divMeasure _ _).sub
    (isConcentratedOn_signedSmul _ (isConcentratedOn_divMeasure _ _))

/-- Product rule $\mathrm{div}(u\mathbf{F}) = u\,\mathrm{div}\,\mathbf{F} +
\overline{\nabla u \cdot \mathbf{F}}$ for $\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$ and
$u \in W^{1,\infty}(\Omega)$. -/
theorem divMeasure_w1pTop_smul (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (u : TauCeti.W1p volume Ω ⊤) :
    divMeasure (Ω : Set (Euc (Fin n))) (smulVectorMeasure (w1pTopRep Ω u) F) =
      signedSmul (w1pTopRep Ω u) (divMeasure (Ω : Set (Euc (Fin n))) F) +
        anzellottiPairing Ω F u :=
  (add_sub_cancel _ _).symm

/-- Weak-star mollification characterization of $\overline{\nabla u \cdot \mathbf{F}}$ against
every compactly supported continuous function $\psi \in C_{\mathrm{c}}(\Omega)$. -/
theorem tendsto_integral_mollified_gradient_anzellottiPairing (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    (u : TauCeti.W1p volume Ω ⊤) {ρ : Euc (Fin n) → ℝ} (hρ : IsStandardMollifier ρ)
    {ψ : Euc (Fin n) → ℝ} (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ (Ω : Set (Euc (Fin n)))) :
    Tendsto
      (fun δ ↦ ∫ᵛ x, ψ x • gradient (mollifyOn (Ω : Set (Euc (Fin n))) (w1pTopRep Ω u) ρ δ) x
        ∂[innerSL ℝ; F])
      (𝓝[>] 0) (𝓝 (∫ᵛ x, ψ x ∂[mulRR; anzellottiPairing Ω F u])) := by
  let φ := w1pTopRep Ω u
  have hφ_loc := locallyIntegrable_w1pTopRep Ω u
  have h_smooth (ψ₀ : 𝓓(Ω, ℝ)) :
      Tendsto (fun δ ↦ ∫ᵛ x, ψ₀ x • gradient (mollifyOn (Ω : Set _) φ ρ δ) x ∂[innerSL ℝ; F])
        (𝓝[>] 0) (𝓝 (∫ᵛ x, ψ₀ x ∂[mulRR; anzellottiPairing Ω F u])) := by
    have hlim := mollified_gradient_ibp_limit Ω.isOpen hF (continuousOn_w1pTopRep Ω u) hφ_loc
      hρ (ψ₀.contDiff.of_le (by simp)) ψ₀.hasCompactSupport ψ₀.tsupport_subset
    rw [indicator_w1pTopRep, ← integral_innerSL_smulVectorMeasure F (integrable_w1pTopRep F Ω u),
      ← integral_divMeasure_eq_neg_integral_gradient Ω.isOpen
        (isExtendedDivMeasure_w1pTop_smul Ω hF u) (ψ₀.contDiff.of_le (by simp))
        ψ₀.hasCompactSupport ψ₀.tsupport_subset,
      ← integral_signedSmul (integrable_w1pTopRep _ Ω u),
      ← VectorMeasure.integral_sub_vectorMeasure
        (ψ₀.continuous.integrable_of_hasCompactSupport ψ₀.hasCompactSupport)
        (ψ₀.continuous.integrable_of_hasCompactSupport ψ₀.hasCompactSupport)] at hlim
    exact hlim
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨r₁, hr₁, hr₁Ω⟩ := hcψ.isCompact.exists_cthickening_subset_open Ω.isOpen hsupp
  obtain ⟨r₂, hr₂, hr₂Ω⟩ := hcψ.isCompact.cthickening.exists_cthickening_subset_open Ω.isOpen hr₁Ω
  let C : ℝ := (‖TauCeti.W1p.gradient u‖ + 1) * (F.variation.real univ + 1) +
    (anzellottiPairing Ω F u).variation.real univ + 1
  have hC : 0 < C := by positivity
  obtain ⟨ψ₀, hψ₀_supp, hψ₀_dist⟩ :=
    hψ.exists_testFunction_dist_le (Ω := Ω) hcψ.isCompact subset_rfl hr₁ hr₁Ω
      (div_pos (div_pos hε (by norm_num : (0 : ℝ) < 3)) hC)
  filter_upwards [Ioo_mem_nhdsGT hr₂,
    Metric.tendsto_nhds.mp (h_smooth ψ₀) (ε / 3) (by positivity)] with δ hδ hδ_mid
  have hgrad_cd := continuous_gradient_of_contDiff
    ((contDiff_mollifyOn Ω.isOpen.measurableSet hφ_loc hρ hδ.1).of_le (by simp))
  have hint_ψ := integrable_smul_of_hasCompactSupport_left F hψ hgrad_cd hcψ
  have hint_ψ₀ := integrable_smul_of_hasCompactSupport_left F ψ₀.continuous hgrad_cd
    ψ₀.hasCompactSupport
  have herr1 : dist (∫ᵛ x, ψ x • gradient (mollifyOn (Ω : Set _) φ ρ δ) x ∂[innerSL ℝ; F])
      (∫ᵛ x, ψ₀ x • gradient (mollifyOn (Ω : Set _) φ ρ δ) x ∂[innerSL ℝ; F]) ≤ ε / 3 := by
    rw [dist_eq_norm, ← VectorMeasure.integral_fun_sub hint_ψ hint_ψ₀]
    refine (norm_integral_innerSL_le F (ε / 3 / C * ‖TauCeti.W1p.gradient u‖) (by positivity)
      fun x ↦ ?_).trans ?_
    · rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      by_cases hx : x ∈ cthickening r₁ (tsupport ψ)
      · have hcb : closedBall x δ ⊆ (Ω : Set _) := fun y hy ↦
          hr₂Ω (mem_cthickening_of_dist_le y x r₂ _ hx ((mem_closedBall.mp hy).trans hδ.2.le))
        have hd := hψ₀_dist x; rw [Real.dist_eq, abs_sub_comm] at hd
        exact mul_le_mul hd (norm_gradient_mollifyOn_w1pTopRep_le Ω u hρ hδ.1 hcb)
          (norm_nonneg _) (by positivity)
      · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (self_subset_cthickening _ hm),
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ₀_supp hm), sub_self, abs_zero, zero_mul]
        positivity
    · rw [mul_assoc]
      have hleC : ‖TauCeti.W1p.gradient u‖ * F.variation.real univ ≤ C := by
        nlinarith [norm_nonneg (TauCeti.W1p.gradient u), @measureReal_nonneg _ _ F.variation univ,
          @measureReal_nonneg _ _ (anzellottiPairing Ω F u).variation univ]
      exact (mul_le_mul_of_nonneg_left hleC (by positivity)).trans_eq (div_mul_cancel₀ _ hC.ne')
  have herr2 : dist (∫ᵛ x, ψ₀ x ∂[mulRR; anzellottiPairing Ω F u])
      (∫ᵛ x, ψ x ∂[mulRR; anzellottiPairing Ω F u]) ≤ ε / 3 := by
    rw [dist_eq_norm, ← VectorMeasure.integral_fun_sub
      (ψ₀.continuous.integrable_of_hasCompactSupport ψ₀.hasCompactSupport)
      (hψ.integrable_of_hasCompactSupport hcψ)]
    refine (norm_integral_mulRR_le _ (ε / 3 / C) (by positivity) fun x ↦ ?_).trans ?_
    · simpa [Real.dist_eq] using hψ₀_dist x
    · have hleC : (anzellottiPairing Ω F u).variation.real univ ≤ C := by
        nlinarith [norm_nonneg (TauCeti.W1p.gradient u), @measureReal_nonneg _ _ F.variation univ]
      exact (mul_le_mul_of_nonneg_left hleC (by positivity)).trans_eq (div_mul_cancel₀ _ hC.ne')
  linarith [dist_triangle
      (∫ᵛ x, ψ x • gradient (mollifyOn (Ω : Set _) φ ρ δ) x ∂[innerSL ℝ; F])
      (∫ᵛ x, ψ₀ x • gradient (mollifyOn (Ω : Set _) φ ρ δ) x ∂[innerSL ℝ; F])
      (∫ᵛ x, ψ x ∂[mulRR; anzellottiPairing Ω F u]),
    dist_triangle
      (∫ᵛ x, ψ₀ x • gradient (mollifyOn (Ω : Set _) φ ρ δ) x ∂[innerSL ℝ; F])
      (∫ᵛ x, ψ₀ x ∂[mulRR; anzellottiPairing Ω F u])
      (∫ᵛ x, ψ x ∂[mulRR; anzellottiPairing Ω F u]),
    herr1, hδ_mid, herr2]

/-- Total variation bound $|\overline{\nabla u \cdot \mathbf{F}}| \le
\|\nabla u\|_{L^\infty(\Omega)}\,|\mathbf{F}|$ on $\mathbb{R}^n$. -/
theorem variation_anzellottiPairing_le (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (u : TauCeti.W1p volume Ω ⊤) :
    (anzellottiPairing Ω F u).variation ≤
      ENNReal.ofReal ‖TauCeti.W1p.gradient u‖ • F.variation := by
  obtain ⟨ρ, hρ⟩ := exists_isStandardMollifier (n := n)
  refine variation_signedMeasure_le_of_smooth_bound (isConcentratedOn_anzellottiPairing Ω F u)
    (ENNReal.ofReal ‖TauCeti.W1p.gradient u‖) ENNReal.ofReal_ne_top
    fun A hA hAΩ ψ hψ hcψ hsupp hbdd ↦ ?_
  have hlim := tendsto_integral_mollified_gradient_anzellottiPairing Ω hF u hρ
    hψ.continuous hcψ (hsupp.trans hAΩ)
  obtain ⟨r, hr, hrΩ⟩ := hcψ.isCompact.exists_cthickening_subset_open Ω.isOpen (hsupp.trans hAΩ)
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal (measure_ne_top F.variation A),
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_tendsto hlim.abs ?_)
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
  have hint := integrable_smul_of_hasCompactSupport_left F hψ.continuous
    (continuous_gradient_of_contDiff
      ((contDiff_mollifyOn Ω.isOpen.measurableSet (locallyIntegrable_w1pTopRep Ω u)
        hρ hδ.1).of_le (by simp))) hcψ
  rw [← Real.norm_eq_abs]
  refine norm_integral_eq_zero_compl_le (innerSL ℝ) norm_innerSL_le_one F hA.measurableSet hint
    (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm), zero_smul])
    ‖TauCeti.W1p.gradient u‖ (norm_nonneg _) fun x ↦ ?_
  by_cases hx : x ∈ tsupport ψ
  · have hcb : closedBall x δ ⊆ (Ω : Set _) := fun y hy ↦
      hrΩ (mem_cthickening_of_dist_le y x r _ hx ((mem_closedBall.mp hy).trans hδ.2.le))
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hbdd x)).trans
      (norm_gradient_mollifyOn_w1pTopRep_le Ω u hρ hδ.1 hcb)
  · simp [image_eq_zero_of_notMem_tsupport hx]

@[simp] theorem anzellottiPairing_zero_right (Ω : Opens (Euc (Fin n))) (F : VecM n) :
    anzellottiPairing Ω F 0 = 0 := by simp [anzellottiPairing]

@[simp] theorem anzellottiPairing_zero_left (Ω : Opens (Euc (Fin n)))
    (u : TauCeti.W1p volume Ω ⊤) :
    anzellottiPairing Ω 0 u = 0 := by simp [anzellottiPairing]

@[simp] theorem anzellottiPairing_w1pTopConst (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (c : ℝ) :
    anzellottiPairing Ω F (w1pTopConst Ω c) = 0 := by
  have h0 : (anzellottiPairing Ω F (w1pTopConst Ω c)).variation univ = 0 :=
    nonpos_iff_eq_zero.mp <|
      ((variation_anzellottiPairing_le Ω hF (w1pTopConst Ω c)) univ).trans (by simp)
  exact VectorMeasure.ext fun s _ ↦ eNorm_eq_zero.mp <| nonpos_iff_eq_zero.mp <|
    ((anzellottiPairing Ω F _).eNorm_measure_le_variation s).trans
      ((measure_mono (subset_univ s)).trans_eq h0)

@[simp] theorem anzellottiPairing_w1pTopOne (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) :
    anzellottiPairing Ω F (w1pTopOne Ω) = 0 := by
  rw [w1pTopOne_eq_w1pTopConst]; exact anzellottiPairing_w1pTopConst Ω hF 1

theorem anzellottiPairing_add_right (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (u v : TauCeti.W1p volume Ω ⊤) :
    anzellottiPairing Ω F (u + v) = anzellottiPairing Ω F u + anzellottiPairing Ω F v := by
  rw [anzellottiPairing_def, anzellottiPairing_def, anzellottiPairing_def, w1pTopRep_add,
    smulVectorMeasure_add_left F (integrable_w1pTopRep F Ω u) (integrable_w1pTopRep F Ω v),
    divMeasure_add Ω.isOpen (isExtendedDivMeasure_w1pTop_smul Ω hF u)
      (isExtendedDivMeasure_w1pTop_smul Ω hF v),
    signedSmul_add_left _ (integrable_w1pTopRep _ Ω u) (integrable_w1pTopRep _ Ω v)]
  abel

theorem anzellottiPairing_smul_right (Ω : Opens (Euc (Fin n))) (F : VecM n) (c : ℝ)
    (u : TauCeti.W1p volume Ω ⊤) :
    anzellottiPairing Ω F (c • u) = c • anzellottiPairing Ω F u := by
  rw [anzellottiPairing_def, anzellottiPairing_def, w1pTopRep_smul,
    smulVectorMeasure_smul_left F c (integrable_w1pTopRep F Ω u), divMeasure_smul,
    signedSmul_smul_left _ c (integrable_w1pTopRep _ Ω u), smul_sub]

theorem anzellottiPairing_neg_right (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (u : TauCeti.W1p volume Ω ⊤) :
    anzellottiPairing Ω F (-u) = -anzellottiPairing Ω F u := by
  simpa using anzellottiPairing_smul_right Ω F (-1 : ℝ) u

theorem anzellottiPairing_sub_right (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (u v : TauCeti.W1p volume Ω ⊤) :
    anzellottiPairing Ω F (u - v) = anzellottiPairing Ω F u - anzellottiPairing Ω F v := by
  rw [sub_eq_add_neg, anzellottiPairing_add_right Ω hF u (-v),
    anzellottiPairing_neg_right Ω F v, ← sub_eq_add_neg]

theorem anzellottiPairing_add_left (Ω : Opens (Euc (Fin n))) {F₁ F₂ : VecM n}
    (h₁ : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F₁)
    (h₂ : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F₂) (u : TauCeti.W1p volume Ω ⊤) :
    anzellottiPairing Ω (F₁ + F₂) u =
      anzellottiPairing Ω F₁ u + anzellottiPairing Ω F₂ u := by
  rw [anzellottiPairing_def, anzellottiPairing_def, anzellottiPairing_def,
    smulVectorMeasure_add_right (integrable_w1pTopRep F₁ Ω u) (integrable_w1pTopRep F₂ Ω u)
      (integrable_w1pTopRep (F₁ + F₂) Ω u),
    divMeasure_add Ω.isOpen (isExtendedDivMeasure_w1pTop_smul Ω h₁ u)
      (isExtendedDivMeasure_w1pTop_smul Ω h₂ u), divMeasure_add Ω.isOpen h₁ h₂,
    signedSmul_add_right (integrable_w1pTopRep _ Ω u) (integrable_w1pTopRep _ Ω u)
      (integrable_w1pTopRep _ Ω u)]
  abel

theorem anzellottiPairing_smul_left (Ω : Opens (Euc (Fin n))) (c : ℝ) (F : VecM n)
    (u : TauCeti.W1p volume Ω ⊤) :
    anzellottiPairing Ω (c • F) u = c • anzellottiPairing Ω F u := by
  have hsmul_sign (σ : SignM n) :
      signedSmul (w1pTopRep Ω u) (c • σ) = c • signedSmul (w1pTopRep Ω u) σ :=
    VectorMeasure.ext fun s hs ↦ by
      rw [smul_apply, signedSmul_apply (integrable_w1pTopRep (c • σ) Ω u),
        signedSmul_apply (integrable_w1pTopRep σ Ω u),
        ← VectorMeasure.integral_indicator hs, ← VectorMeasure.integral_indicator hs,
        VectorMeasure.integral_smul_vectorMeasure]
  rw [anzellottiPairing_def, anzellottiPairing_def,
    smulVectorMeasure_smul_right c (integrable_w1pTopRep F Ω u), divMeasure_smul,
    divMeasure_smul, hsmul_sign, smul_sub]

/-- Open-set locality of `anzellottiPairing`: if two functions in $W^{1,\infty}(\Omega)$ have equal
canonical representatives on an open subset $V \subseteq \Omega$, their Anzellotti pairings agree
when restricted to $V$. -/
theorem anzellottiPairing_restrict_eq_of_eqOn (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {u₁ u₂ : TauCeti.W1p volume Ω ⊤} {V : Set (Euc (Fin n))} (hV : IsOpen V)
    (hVΩ : V ⊆ (Ω : Set (Euc (Fin n)))) (heq : EqOn (w1pTopRep Ω u₁) (w1pTopRep Ω u₂) V) :
    (anzellottiPairing Ω F u₁).restrict V = (anzellottiPairing Ω F u₂).restrict V := by
  suffices h0 : (anzellottiPairing Ω F (u₁ - u₂)).restrict V = 0 by
    have hsub : (anzellottiPairing Ω F u₁).restrict V - (anzellottiPairing Ω F u₂).restrict V =
        (anzellottiPairing Ω F (u₁ - u₂)).restrict V := by
      rw [anzellottiPairing_sub_right Ω hF, VectorMeasure.restrict_sub]
    exact sub_eq_zero.mp (hsub.trans h0)
  let w := u₁ - u₂
  have hw0 : EqOn (w1pTopRep Ω w) 0 V := fun x hx ↦ by simp [w, heq hx]
  refine signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq hV
    (isConcentratedOn_restrict_self _ hV.measurableSet) (isConcentratedOn_zero V)
    fun ψ hψ hcψ hsψ ↦ ?_
  rw [integral_restrict_eq_of_tsupport_subset_meas _ hV.measurableSet hψ.continuous hcψ hsψ,
    VectorMeasure.integral_zero_vectorMeasure, anzellottiPairing_def,
    VectorMeasure.integral_sub_vectorMeasure
      (hψ.continuous.integrable_of_hasCompactSupport hcψ)
      (hψ.continuous.integrable_of_hasCompactSupport hcψ),
    integral_divMeasure_eq_neg_integral_gradient_smooth Ω.isOpen
      (isExtendedDivMeasure_w1pTop_smul Ω hF w) hψ hcψ (hsψ.trans hVΩ),
    integral_innerSL_smulVectorMeasure F (integrable_w1pTopRep F Ω w),
    integral_signedSmul (integrable_w1pTopRep _ Ω w)]
  have h1 (x : Euc (Fin n)) : w1pTopRep Ω w x • gradient ψ x = 0 := by
    by_cases hx : x ∈ V
    · simp [hw0 hx]
    · simp [image_eq_zero_of_notMem_tsupport fun hg ↦ hx (hsψ (tsupport_gradient_subset ψ hg))]
  have h2 (x : Euc (Fin n)) : ψ x * w1pTopRep Ω w x = 0 := by
    by_cases hx : x ∈ V
    · simp [hw0 hx]
    · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsψ hm)]
  simp_rw [h1, h2]; simp

/-- On any open subset $V \subseteq \Omega$ where `w1pTopRep Ω u` is constant, the Anzellotti
pairing has zero total variation on $V$. -/
theorem variation_anzellottiPairing_open_eq_zero_of_eqOn_const (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {u : TauCeti.W1p volume Ω ⊤} {V : Set (Euc (Fin n))} (hV : IsOpen V)
    (hVΩ : V ⊆ (Ω : Set (Euc (Fin n)))) {c : ℝ} (heq : EqOn (w1pTopRep Ω u) (fun _ ↦ c) V) :
    (anzellottiPairing Ω F u).variation V = 0 := by
  have hres := anzellottiPairing_restrict_eq_of_eqOn Ω hF (u₂ := w1pTopConst Ω c) hV hVΩ
    fun x hx ↦ (heq hx).trans (by simp [hVΩ hx])
  rw [anzellottiPairing_w1pTopConst Ω hF c, VectorMeasure.restrict_zero] at hres
  simpa [VectorMeasure.variation_restrict hV.measurableSet] using
    congrArg (fun σ : SignM n ↦ σ.variation univ) hres

/-! ### 2. Classical $C^1$ reduction, Leibniz rule, and Lipschitz pairing -/

/-- Classical reduction of the Anzellotti pairing when $u \in W^{1,\infty}(\Omega)$ is represented
on $\Omega$ by a $C^1(\Omega)$ function $\phi$: $\overline{\nabla u \cdot \mathbf{F}} =
(\mathbf{1}_\Omega \nabla\phi) \cdot \mathbf{F}$. -/
theorem anzellottiPairing_eq_withDensity_of_contDiffOn (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {u : TauCeti.W1p volume Ω ⊤} {φ : Euc (Fin n) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Ω : Set (Euc (Fin n))))
    (huφ : TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set (Euc (Fin n)))] φ) :
    anzellottiPairing Ω F u =
      F.withDensity ((Ω : Set (Euc (Fin n))).indicator (gradient φ)) (innerSL ℝ) := by
  let g := (Ω : Set (Euc (Fin n))).indicator (gradient φ)
  have hg_cont : ContinuousOn (gradient φ) (Ω : Set (Euc (Fin n))) :=
    (InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp_continuousOn
      (hφ.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  have hg_meas : Measurable g := measurable_indicator_of_continuousOn_open Ω.isOpen hg_cont
  have hg_ae : TauCeti.W1p.gradient u =ᵐ[volume.restrict (Ω : Set (Euc (Fin n)))] gradient φ := by
    filter_upwards [((TauCeti.W1p.hasWeakFDerivOn u).congr_ae huφ).ae_eq
      (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) hφ)] with x hx
    have h0 : ⟪TauCeti.W1p.gradient u x - gradient φ x,
        TauCeti.W1p.gradient u x - gradient φ x⟫ = 0 := by
      rw [inner_sub_left, ← innerSL_apply_apply (𝕜 := ℝ), ← innerSL_apply_apply (𝕜 := ℝ), hx,
        sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hg_bdd (x : Euc (Fin n)) : ‖g x‖ ≤ ‖TauCeti.W1p.gradient u‖ := by
    have hae : ∀ᵐ y ∂volume.restrict (Ω : Set (Euc (Fin n))),
        ‖gradient φ y‖ ≤ ‖TauCeti.W1p.gradient u‖ := by
      filter_upwards [hg_ae, Lp.ae_norm_le_norm_top (TauCeti.W1p.gradient u)] with _ hy hb
      exact hy ▸ hb
    by_cases hx : x ∈ Ω
    · rw [show g x = gradient φ x from indicator_of_mem hx _]
      by_contra hlt; push Not at hlt
      have hev := ((hg_cont.continuousAt (Ω.isOpen.mem_nhds hx)).norm.eventually
        (isOpen_lt continuous_const continuous_id |>.mem_nhds hlt)).and (Ω.isOpen.mem_nhds hx)
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
      have hfalse : ∀ᵐ _ ∂volume.restrict (ball x r), False := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun y hy ↦ (hball y hy).2) hae,
          ae_restrict_mem measurableSet_ball] with y hy hyb
        exact (hball y hyb).1.not_ge hy
      exact (Metric.measure_ball_pos volume x hr).ne' (by simpa [ae_iff] using hfalse)
    · simp [g, indicator_of_notMem hx]
  have hg_int : F.Integrable g :=
    Integrable.of_bound hg_meas.aestronglyMeasurable ‖TauCeti.W1p.gradient u‖ (ae_of_all _ hg_bdd)
  have hop_nn : ‖(innerSL ℝ : Euc (Fin n) →L[ℝ] Euc (Fin n) →L[ℝ] ℝ)‖₊ ≤ 1 :=
    NNReal.coe_le_coe.mp norm_innerSL_le_one
  let η : SignM n := F.withDensity g (innerSL ℝ)
  have hη_var_le : η.variation ≤ (‖TauCeti.W1p.gradient u‖₊ : ℝ≥0∞) • F.variation := by
    refine (VectorMeasure.variation_withDensity_le_smul F g (innerSL ℝ)).trans
      (Measure.le_iff'.mpr fun s ↦ ?_)
    simp only [smul_apply, smul_eq_mul]
    exact (mul_le_mul' (ENNReal.coe_le_coe.mpr hop_nn)
      (withDensity_mono (ae_of_all _ fun x ↦
        (eNorm_le_coe (r := ‖TauCeti.W1p.gradient u‖₊)).mpr (hg_bdd x)) s)).trans_eq
      (by rw [ENNReal.coe_one, one_mul, withDensity_const, smul_apply, smul_eq_mul])
  have hconc_rhs : IsConcentratedOn η (Ω : Set (Euc (Fin n))) := by
    rw [isConcentratedOn_iff]
    refine nonpos_iff_eq_zero.mp ((hη_var_le (Ω : Set _)ᶜ).trans ?_)
    rw [smul_apply, isConcentratedOn_iff.mp hF.isConcentratedOn, smul_zero]
  have hint_rhs (ψ : Euc (Fin n) → ℝ) (hfψ : F.Integrable ψ) :
      ∫ᵛ x, ψ x ∂[mulRR; η] = ∫ᵛ x, (ψ x • g x) ∂[innerSL ℝ; F] := by
    have hη_int {f : Euc (Fin n) → ℝ} (hf : F.Integrable f) : η.Integrable f :=
      (hf.smul_measure ENNReal.coe_ne_top).mono_measure hη_var_le
    have hF_smul {f : Euc (Fin n) → ℝ} (hf : F.Integrable f) :
        F.Integrable (fun x ↦ f x • g x) :=
      (hf.norm.mul_const ‖TauCeti.W1p.gradient u‖).mono'
        (hf.1.smul hg_meas.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hg_bdd x) (norm_nonneg _))
    refine Integrable.induction (μ := F.variation)
      (fun f : Euc (Fin n) → ℝ ↦ ∫ᵛ x, f x ∂[mulRR; η] = ∫ᵛ x, (f x • g x) ∂[innerSL ℝ; F])
      ?_ ?_ ?_ ?_ hfψ
    · intro c s hs _
      rw [VectorMeasure.integral_indicator_const _ hs, VectorMeasure.withDensity_apply hg_int,
        mul_apply', ← smul_eq_mul, ← VectorMeasure.integral_fun_smul,
        ← VectorMeasure.integral_indicator hs]
      exact VectorMeasure.integral_congr_ae
        (ae_of_all _ fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])
    · intro f₁ f₂ _ hf₁ hf₂ h₁ h₂
      simp only [Pi.add_apply, add_smul]
      rw [VectorMeasure.integral_fun_add (hη_int hf₁) (hη_int hf₂), h₁, h₂,
        VectorMeasure.integral_fun_add (hF_smul hf₁) (hF_smul hf₂)]
    · have hlip1 : LipschitzWith ‖TauCeti.W1p.gradient u‖₊
          (fun f : Lp ℝ 1 F.variation ↦ ∫ᵛ x, f x ∂[mulRR; η]) := fun f₁ f₂ ↦ by
        rw [eDist_eq_eNorm_sub, ← VectorMeasure.integral_fun_sub
          (hη_int (L1.integrable_coeFn f₁)) (hη_int (L1.integrable_coeFn f₂)), L1.edist_def]
        have hmul_op : ‖mulRR‖ₑ ≤ 1 := by simp [← ofReal_norm]
        refine VectorMeasure.eNorm_integral_le_lintegral_eNorm.trans ?_
        refine ((mul_le_mul_left hmul_op _).trans_eq (one_mul _)).trans ?_
        refine (lintegral_mono' hη_var_le le_rfl).trans_eq ?_
        rw [lintegral_smul_measure, smul_eq_mul]; simp_rw [eDist_eq_eNorm_sub]
      have hlip2 : LipschitzWith ‖TauCeti.W1p.gradient u‖₊
          (fun f : Lp ℝ 1 F.variation ↦ ∫ᵛ x, (f x • g x) ∂[innerSL ℝ; F]) := fun f₁ f₂ ↦ by
        rw [eDist_eq_eNorm_sub, ← VectorMeasure.integral_fun_sub
          (hF_smul (L1.integrable_coeFn f₁)) (hF_smul (L1.integrable_coeFn f₂)), L1.edist_def]
        have hop_e : ‖(innerSL ℝ : Euc (Fin n) →L[ℝ] Euc (Fin n) →L[ℝ] ℝ)‖ₑ ≤ 1 := by
          rw [← ofReal_norm, ENNReal.ofReal_le_one]; exact norm_innerSL_le_one
        refine VectorMeasure.eNorm_integral_le_lintegral_eNorm.trans ?_
        refine ((mul_le_mul_left hop_e _).trans_eq (one_mul _)).trans ?_
        simp_rw [← sub_smul, eNorm_smul, eDist_eq_eNorm_sub]
        exact (lintegral_mono fun x ↦ by
          rw [mul_comm]
          exact mul_le_mul_left
            ((eNorm_le_coe (x := g x) (r := ‖TauCeti.W1p.gradient u‖₊)).mpr (hg_bdd x)) _).trans_eq
          (lintegral_const_mul'' _
            ((L1.integrable_coeFn f₁).sub (L1.integrable_coeFn f₂)).1.eNorm)
      exact isClosed_eq hlip1.continuous hlip2.continuous
    · intro f₁ f₂ hae _ h₁
      have hae_η : f₁ =ᵐ[η.variation] f₂ := ae_iff.mpr
        (VectorMeasure.variation_withDensity_absolutelyContinuous F g (innerSL ℝ) (ae_iff.mp hae))
      rw [← VectorMeasure.integral_congr_ae hae_η, h₁]
      exact VectorMeasure.integral_congr_ae (hae.mono fun _ hx ↦ by dsimp only; rw [hx])
  refine signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq Ω.isOpen
    (isConcentratedOn_anzellottiPairing Ω F u) hconc_rhs fun ψ hψ hcψ hsψ ↦ ?_
  have heq_φ := eqOn_w1pTopRep_of_continuousOn_ae_eq Ω u hφ.continuousOn huφ
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hprod_cd : ContDiff ℝ 1 (fun x ↦ ψ x * φ x) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ by
      by_cases hx : x ∈ Ω
      · exact hψ1.contDiffAt.mul (hφ.contDiffAt (Ω.isOpen.mem_nhds hx))
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx (hsψ hm)] with y hy
        simp [hy]
  have hibp := integral_divMeasure_eq_neg_integral_gradient Ω.isOpen hF hprod_cd hcψ.mul_right
    (tsupport_mul_subset_left.trans hsψ)
  have hleib (x : Euc (Fin n)) :
      gradient (fun y ↦ ψ y * φ y) x = w1pTopRep Ω u x • gradient ψ x + ψ x • g x := by
    by_cases hx : x ∈ Ω
    · rw [gradient_mul_at (hψ1.differentiable one_ne_zero x)
          ((hφ.differentiableOn one_ne_zero x hx).differentiableAt (Ω.isOpen.mem_nhds hx)),
        heq_φ hx, show g x = gradient φ x from indicator_of_mem hx _]
    · have hnot : x ∉ tsupport ψ := fun hm ↦ hx (hsψ hm)
      have hev0 : (fun y ↦ ψ y * φ y) =ᶠ[𝓝 x] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun _ hy ↦ by simp [hy]
      rw [hev0.gradient_eq, image_eq_zero_of_notMem_tsupport hnot,
        image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (tsupport_gradient_subset ψ hm)]
      simp
  have hψ_mul_eq : (fun x ↦ ψ x * w1pTopRep Ω u x) = fun x ↦ ψ x * φ x := by
    ext x; by_cases hx : x ∈ Ω
    · rw [heq_φ hx]
    · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsψ hm)]
  have hint_u_grad : F.Integrable (fun x ↦ w1pTopRep Ω u x • gradient ψ x) :=
    (continuous_smul_of_continuousOn_tsupport_subset Ω.isOpen (continuousOn_w1pTopRep Ω u)
      (continuous_gradient_of_contDiff hψ1)
      ((tsupport_gradient_subset ψ).trans hsψ)).integrable_of_hasCompactSupport
      ((hasCompactSupport_gradient hcψ).isCompact.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_smul_subset_right _ _))
  have hint_ψ_g : F.Integrable (fun x ↦ ψ x • g x) := by
    obtain ⟨Mψ, hMψ⟩ := hψ.continuous.norm.bddAbove_range_of_hasCompactSupport hcψ.norm
    exact Integrable.of_bound
      (hψ.continuous.aestronglyMeasurable.smul hg_meas.aestronglyMeasurable)
      (max Mψ 0 * ‖TauCeti.W1p.gradient u‖) (ae_of_all _ fun x ↦ by
        rw [norm_smul]
        exact mul_le_mul ((hMψ ⟨x, rfl⟩).trans (le_max_left _ _)) (hg_bdd x)
          (norm_nonneg _) (le_max_right _ _))
  rw [hint_rhs ψ (hψ.continuous.integrable_of_hasCompactSupport hcψ), anzellottiPairing_def,
    VectorMeasure.integral_sub_vectorMeasure
      (hψ.continuous.integrable_of_hasCompactSupport hcψ)
      (hψ.continuous.integrable_of_hasCompactSupport hcψ),
    integral_divMeasure_eq_neg_integral_gradient_smooth Ω.isOpen
      (isExtendedDivMeasure_w1pTop_smul Ω hF u) hψ hcψ hsψ,
    integral_innerSL_smulVectorMeasure F (integrable_w1pTopRep F Ω u),
    integral_signedSmul (integrable_w1pTopRep _ Ω u), hψ_mul_eq, hibp]
  simp_rw [hleib]; rw [VectorMeasure.integral_fun_add hint_u_grad hint_ψ_g]; ring

/-- When $u \in W^{1,\infty}(\Omega)$ agrees a.e. on $\Omega$ with a globally $C^1(\mathbb{R}^n)$
function $\phi$, the Anzellotti pairing equals $\nabla\phi \cdot \mathbf{F}$. -/
theorem anzellottiPairing_eq_withDensity_of_contDiff (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {u : TauCeti.W1p volume Ω ⊤} {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (huφ : TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set (Euc (Fin n)))] φ) :
    anzellottiPairing Ω F u = F.withDensity (gradient φ) (innerSL ℝ) := by
  rw [anzellottiPairing_eq_withDensity_of_contDiffOn Ω hF hφ.contDiffOn huφ]
  refine VectorMeasure.withDensity_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (isConcentratedOn_iff.mp hF.isConcentratedOn)] with x hx
  exact indicator_of_mem (not_not.mp hx) _

/-- Classical product rule $\mathrm{div}(u\mathbf{F}) = \tilde{u}\,\mathrm{div}\,\mathbf{F} +
(\mathbf{1}_\Omega\nabla\phi) \cdot \mathbf{F}$ when $u \in W^{1,\infty}(\Omega)$ is represented on
$\Omega$ by a $C^1(\Omega)$ function $\phi$. -/
theorem divMeasure_w1pTop_smul_of_contDiffOn (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {u : TauCeti.W1p volume Ω ⊤} {φ : Euc (Fin n) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Ω : Set (Euc (Fin n))))
    (huφ : TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set (Euc (Fin n)))] φ) :
    divMeasure (Ω : Set (Euc (Fin n))) (smulVectorMeasure (w1pTopRep Ω u) F) =
      signedSmul (w1pTopRep Ω u) (divMeasure (Ω : Set (Euc (Fin n))) F) +
        F.withDensity ((Ω : Set (Euc (Fin n))).indicator (gradient φ)) (innerSL ℝ) := by
  rw [divMeasure_w1pTop_smul, anzellottiPairing_eq_withDensity_of_contDiffOn Ω hF hφ huφ]

/-- Associativity of the Anzellotti pairing with scalar multiplication of the field:
$\overline{\nabla u \cdot (v \mathbf{F})} = v\,\overline{\nabla u \cdot \mathbf{F}}$. -/
theorem anzellottiPairing_w1pTop_smul_left (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (u v : TauCeti.W1p volume Ω ⊤) :
    anzellottiPairing Ω (smulVectorMeasure (w1pTopRep Ω v) F) u =
      signedSmul (w1pTopRep Ω v) (anzellottiPairing Ω F u) := by
  obtain ⟨ρ, hρ⟩ := exists_isStandardMollifier (n := n)
  refine signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq Ω.isOpen
    (isConcentratedOn_anzellottiPairing Ω _ u)
    (isConcentratedOn_signedSmul _ (isConcentratedOn_anzellottiPairing Ω F u))
    fun ψ hψ hcψ hsψ ↦ ?_
  have hψv_cont : Continuous (fun x ↦ ψ x * w1pTopRep Ω v x) := by
    simpa [mul_comm] using continuous_smul_of_continuousOn_tsupport_subset Ω.isOpen
      (continuousOn_w1pTopRep Ω v) hψ.continuous hsψ
  have ht1 := tendsto_integral_mollified_gradient_anzellottiPairing Ω
    (isExtendedDivMeasure_w1pTop_smul Ω hF v) u hρ hψ.continuous hcψ hsψ
  have ht2 := tendsto_integral_mollified_gradient_anzellottiPairing Ω hF u hρ
    hψv_cont hcψ.mul_right (tsupport_mul_subset_left.trans hsψ)
  rw [integral_signedSmul (integrable_w1pTopRep _ Ω v)]
  refine tendsto_nhds_unique ht1 (ht2.congr fun _ ↦ ?_)
  rw [integral_innerSL_smulVectorMeasure F (integrable_w1pTopRep F Ω v)]
  exact VectorMeasure.integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [mul_comm, mul_smul])

/-- Leibniz rule for the Anzellotti pairing on $W^{1,\infty}(\Omega)$:
$\overline{\nabla(u v) \cdot \mathbf{F}} = u\,\overline{\nabla v \cdot \mathbf{F}} +
v\,\overline{\nabla u \cdot \mathbf{F}}$. -/
theorem anzellottiPairing_w1pTopMul (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (u v : TauCeti.W1p volume Ω ⊤) :
    anzellottiPairing Ω F (w1pTopMul Ω u v) =
      signedSmul (w1pTopRep Ω u) (anzellottiPairing Ω F v) +
        signedSmul (w1pTopRep Ω v) (anzellottiPairing Ω F u) := by
  have hvF := integrable_w1pTopRep F Ω v
  have huvF := integrable_w1pTopRep (smulVectorMeasure (w1pTopRep Ω v) F) Ω u
  have hdiv_prod : divMeasure (Ω : Set (Euc (Fin n)))
        (smulVectorMeasure (w1pTopRep Ω (w1pTopMul Ω u v)) F) =
      signedSmul (w1pTopRep Ω (w1pTopMul Ω u v)) (divMeasure (Ω : Set (Euc (Fin n))) F) +
        (signedSmul (w1pTopRep Ω u) (anzellottiPairing Ω F v) +
          signedSmul (w1pTopRep Ω v) (anzellottiPairing Ω F u)) := by
    rw [w1pTopRep_w1pTopMul, ← smulVectorMeasure_smulVectorMeasure F hvF huvF,
      divMeasure_w1pTop_smul Ω (smulVectorMeasure (w1pTopRep Ω v) F) u,
      divMeasure_w1pTop_smul Ω F v,
      signedSmul_add_right (integrable_w1pTopRep _ Ω u) (integrable_w1pTopRep _ Ω u)
        (integrable_w1pTopRep _ Ω u),
      signedSmul_signedSmul (integrable_w1pTopRep _ Ω v),
      anzellottiPairing_w1pTop_smul_left Ω hF u v, add_assoc]
  rw [anzellottiPairing_def, hdiv_prod, add_sub_cancel_left]

/-- Restriction compatibility of the Anzellotti pairing when $\mathbf{1}_E\mathbf{F} \in
\mathcal{DM}^{\mathrm{ext}}(\Omega)$: restricting $\overline{\nabla u \cdot \mathbf{F}}$ to a Borel
set $E$ agrees with $\overline{\nabla u \cdot (\mathbf{F}\mathbin{\llcorner} E)}$. -/
theorem anzellottiPairing_restrict (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {E : Set (Euc (Fin n))}
    (hE : MeasurableSet E) (hFE : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) (F.restrict E))
    (u : TauCeti.W1p volume Ω ⊤) :
    (anzellottiPairing Ω F u).restrict E = anzellottiPairing Ω (F.restrict E) u := by
  obtain ⟨ρ, hρ⟩ := exists_isStandardMollifier (n := n)
  let σ₁ := (anzellottiPairing Ω F u).restrict E
  let σ₂ := anzellottiPairing Ω (F.restrict E) u
  refine signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq Ω.isOpen
    ((isConcentratedOn_anzellottiPairing Ω F u).restrict E)
    (isConcentratedOn_anzellottiPairing Ω (F.restrict E) u) fun ψ hψ hcψ hsψ ↦ ?_
  refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
  obtain ⟨Mψ, hMψ⟩ := hψ.continuous.norm.bddAbove_range_of_hasCompactSupport hcψ.norm
  let B : ℝ := (max Mψ 0 + 1) * (‖TauCeti.W1p.gradient u‖ + 1)
  have hB : 0 < B := by positivity
  let μ : Measure (Euc (Fin n)) := F.variation + (anzellottiPairing Ω F u).variation
  have hε2 : ENNReal.ofReal (ε / B / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨U, hEU, hUo, -, hUE⟩ := hE.exists_isOpen_sdiff_lt (μ := μ) (measure_ne_top μ E) hε2
  obtain ⟨K, hKE, hKc, hEK⟩ := hE.exists_isCompact_sdiff_lt (μ := μ) (measure_ne_top μ E) hε2
  have hUKm : MeasurableSet (U \ K) := hUo.measurableSet.diff hKc.isClosed.measurableSet
  have hμ_UK : (μ (U \ K)).toReal ≤ ε / B := by
    have hlt : μ (U \ K) ≤ ENNReal.ofReal (ε / B) :=
      ((measure_mono fun x hx ↦ (em (x ∈ E)).elim (fun hxE ↦ Or.inr ⟨hxE, hx.2⟩)
        (fun hxE ↦ Or.inl ⟨hx.1, hxE⟩)).trans (measure_union_le (U \ E) (E \ K))).trans
        ((add_le_add hUE.le hEK.le).trans_eq <| by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hF_UK : (F.variation (U \ K)).toReal ≤ ε / B :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (Measure.le_add_right le_rfl _)).trans hμ_UK
  have hA_UK : ((anzellottiPairing Ω F u).variation (U \ K)).toReal ≤ ε / B :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (Measure.le_add_left le_rfl _)).trans hμ_UK
  obtain ⟨η, hηK, hηU, -, hη01⟩ := exists_continuous_one_zero_of_isCompact hKc
    hUo.isClosed_compl (disjoint_compl_right_iff_subset.mpr (hKE.trans hEU))
  have hη_ind (x : Euc (Fin n)) : |η x - E.indicator 1 x| ≤ (U \ K).indicator 1 x := by
    by_cases hxK : x ∈ K
    · rw [hηK hxK, indicator_of_mem (hKE hxK), Pi.one_apply, sub_self, abs_zero]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
    · by_cases hxU : x ∈ U
      · rw [indicator_of_mem (show x ∈ U \ K from ⟨hxU, hxK⟩), Pi.one_apply]
        by_cases hxE : x ∈ E
        · rw [indicator_of_mem hxE, Pi.one_apply, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (hη01 x).2)]; linarith [(hη01 x).1]
        · rw [indicator_of_notMem hxE, sub_zero, abs_of_nonneg (hη01 x).1]; exact (hη01 x).2
      · rw [hηU hxU, Pi.zero_apply, indicator_of_notMem fun hxE ↦ hxU (hEU hxE), sub_zero, abs_zero]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hη1 (x : Euc (Fin n)) : |η x - E.indicator 1 x| ≤ 1 :=
    (hη_ind x).trans (by by_cases h : x ∈ U \ K <;> simp [h])
  have ht_η := tendsto_integral_mollified_gradient_anzellottiPairing Ω hF u hρ
    (hψ.continuous.mul η.continuous) hcψ.mul_right (tsupport_mul_subset_left.trans hsψ)
  have ht_E := tendsto_integral_mollified_gradient_anzellottiPairing Ω hFE u hρ
    hψ.continuous hcψ hsψ
  obtain ⟨r, hr, hrΩ⟩ := hcψ.isCompact.exists_cthickening_subset_open Ω.isOpen hsψ
  have hlim_diff : |∫ᵛ x, (ψ x * η x) ∂[mulRR; anzellottiPairing Ω F u] -
      ∫ᵛ x, ψ x ∂[mulRR; σ₂]| ≤ max Mψ 0 * ‖TauCeti.W1p.gradient u‖ * (ε / B) := by
    refine le_of_tendsto (ht_η.sub ht_E).abs ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
    let gδ := gradient (mollifyOn (Ω : Set _) (w1pTopRep Ω u) ρ δ)
    have hgδ_cont := continuous_gradient_of_contDiff
      ((contDiff_mollifyOn Ω.isOpen.measurableSet (locallyIntegrable_w1pTopRep Ω u)
        hρ hδ.1).of_le (by simp))
    have hint1 : F.Integrable (fun x ↦ (ψ x * η x) • gδ x) :=
      integrable_smul_of_hasCompactSupport_left F (hψ.continuous.mul η.continuous)
        hgδ_cont hcψ.mul_right
    have hint2 : F.Integrable (fun x ↦ E.indicator (fun y ↦ ψ y • gδ y) x) :=
      (integrable_smul_of_hasCompactSupport_left F hψ.continuous hgδ_cont
        hcψ).integrableOn.integrable_indicator hE
    rw [← VectorMeasure.integral_indicator hE]
    change |∫ᵛ x, (ψ x * η x) • gδ x ∂[innerSL ℝ; F] -
        ∫ᵛ x, E.indicator (fun y ↦ ψ y • gδ y) x ∂[innerSL ℝ; F]| ≤ _
    rw [← VectorMeasure.integral_sub hint1 hint2, ← Real.norm_eq_abs]
    refine (norm_integral_eq_zero_compl_le (innerSL ℝ) norm_innerSL_le_one F hUKm
      (hint1.sub hint2) (fun x hx ↦ ?_)
      (max Mψ 0 * ‖TauCeti.W1p.gradient u‖) (by positivity) fun x ↦ ?_).trans
      (mul_le_mul_of_nonneg_left hF_UK (by positivity))
    · have h0 := abs_nonpos_iff.mp ((hη_ind x).trans_eq (indicator_of_notMem hx 1))
      have heq : E.indicator (fun y ↦ ψ y • gδ y) x = (ψ x * E.indicator 1 x) • gδ x := by
        by_cases hxE : x ∈ E <;> simp [hxE]
      change (ψ x * η x) • gδ x - E.indicator (fun y ↦ ψ y • gδ y) x = 0
      rw [heq, ← sub_smul, ← mul_sub, h0, mul_zero, zero_smul]
    · have heq : E.indicator (fun y ↦ ψ y • gδ y) x = (ψ x * E.indicator 1 x) • gδ x := by
        by_cases hxE : x ∈ E <;> simp [hxE]
      change ‖(ψ x * η x) • gδ x - E.indicator (fun y ↦ ψ y • gδ y) x‖ ≤ _
      rw [heq, ← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul]
      by_cases hxψ : x ∈ tsupport ψ
      · have hcb : closedBall x δ ⊆ (Ω : Set _) := fun y hy ↦
          hrΩ (mem_cthickening_of_dist_le y x r _ hxψ ((mem_closedBall.mp hy).trans hδ.2.le))
        exact mul_le_mul
          ((mul_le_of_le_one_right (abs_nonneg _) (hη1 x)).trans
            ((Real.norm_eq_abs (ψ x)).symm.trans_le ((hMψ ⟨x, rfl⟩).trans (le_max_left _ _))))
          (norm_gradient_mollifyOn_w1pTopRep_le Ω u hρ hδ.1 hcb)
          (norm_nonneg _) (le_max_right _ _)
      · rw [image_eq_zero_of_notMem_tsupport hxψ, abs_zero, zero_mul, zero_mul]; positivity
  have hmeas_diff : |∫ᵛ x, ψ x ∂[mulRR; σ₁] -
      ∫ᵛ x, (ψ x * η x) ∂[mulRR; anzellottiPairing Ω F u]| ≤ max Mψ 0 * (ε / B) := by
    have hint1 : (anzellottiPairing Ω F u).Integrable (fun x ↦ E.indicator ψ x) :=
      (hψ.continuous.integrable_of_hasCompactSupport hcψ).integrableOn.integrable_indicator hE
    have hint2 : (anzellottiPairing Ω F u).Integrable (fun x ↦ ψ x * η x) :=
      (hψ.continuous.mul η.continuous).integrable_of_hasCompactSupport hcψ.mul_right
    rw [show σ₁ = (anzellottiPairing Ω F u).restrict E from rfl,
      ← VectorMeasure.integral_indicator hE, ← VectorMeasure.integral_sub hint1 hint2,
      ← Real.norm_eq_abs]
    refine (norm_integral_eq_zero_compl_le mulRR (by simp) (anzellottiPairing Ω F u) hUKm
      (hint1.sub hint2) (fun x hx ↦ ?_) (max Mψ 0) (le_max_right _ _) fun x ↦ ?_).trans
      (mul_le_mul_of_nonneg_left hA_UK (le_max_right _ _))
    · have h0 : E.indicator 1 x - η x = 0 := by
        linarith [abs_nonpos_iff.mp ((hη_ind x).trans_eq (indicator_of_notMem hx 1))]
      have heq : E.indicator ψ x = ψ x * E.indicator 1 x := by
        by_cases hxE : x ∈ E <;> simp [hxE]
      simp only [Pi.sub_apply, heq, ← mul_sub, h0, mul_zero]
    · have heq : E.indicator ψ x = ψ x * E.indicator 1 x := by
        by_cases hxE : x ∈ E <;> simp [hxE]
      simp only [Pi.sub_apply, heq, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_sub_comm]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hη1 x)).trans
        ((Real.norm_eq_abs (ψ x)).symm.trans_le ((hMψ ⟨x, rfl⟩).trans (le_max_left _ _)))
  have hleB : max Mψ 0 + max Mψ 0 * ‖TauCeti.W1p.gradient u‖ ≤ B := by
    dsimp [B]; nlinarith [le_max_right Mψ 0, norm_nonneg (TauCeti.W1p.gradient u)]
  calc |∫ᵛ x, ψ x ∂[mulRR; σ₁] - ∫ᵛ x, ψ x ∂[mulRR; σ₂]|
      ≤ max Mψ 0 * (ε / B) + max Mψ 0 * ‖TauCeti.W1p.gradient u‖ * (ε / B) :=
        (abs_sub_le _ _ _).trans (add_le_add hmeas_diff hlim_diff)
    _ ≤ B * (ε / B) := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hleB (by positivity)
    _ = ε := mul_div_cancel₀ ε hB.ne'

/-- Convenience specialization of `anzellottiPairing` to a bounded Lipschitz function
$\phi \in \mathrm{Lip}_{\mathrm{b}}(\Omega)$. -/
noncomputable def anzellottiPairingLip (Ω : Opens (Euc (Fin n))) (F : VecM n)
    {φ : Euc (Fin n) → ℝ} (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ) : SignM n :=
  anzellottiPairing Ω F (w1pTopOfBoundedLipschitz Ω hφ)

theorem anzellottiPairingLip_def (Ω : Opens (Euc (Fin n))) (F : VecM n)
    {φ : Euc (Fin n) → ℝ} (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ) :
    anzellottiPairingLip Ω F hφ = anzellottiPairing Ω F (w1pTopOfBoundedLipschitz Ω hφ) := (rfl)

theorem anzellottiPairingLip_add (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {φ ψ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ)
    (hψ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) ψ) :
    anzellottiPairingLip Ω F (hφ.add hψ) =
      anzellottiPairingLip Ω F hφ + anzellottiPairingLip Ω F hψ := by
  rw [anzellottiPairingLip_def, w1pTopOfBoundedLipschitz_add,
    anzellottiPairing_add_right Ω hF]; rfl

theorem anzellottiPairingLip_smul (Ω : Opens (Euc (Fin n))) (F : VecM n) (c : ℝ)
    {φ : Euc (Fin n) → ℝ} (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ) :
    anzellottiPairingLip Ω F (hφ.const_smul c) = c • anzellottiPairingLip Ω F hφ := by
  rw [anzellottiPairingLip_def, w1pTopOfBoundedLipschitz_smul,
    anzellottiPairing_smul_right Ω F]; rfl

theorem anzellottiPairingLip_mul (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {φ ψ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ)
    (hψ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) ψ) :
    anzellottiPairingLip Ω F (hφ.mul hψ) =
      signedSmul ((Ω : Set (Euc (Fin n))).indicator φ) (anzellottiPairingLip Ω F hψ) +
        signedSmul ((Ω : Set (Euc (Fin n))).indicator ψ) (anzellottiPairingLip Ω F hφ) := by
  rw [anzellottiPairingLip_def, w1pTopOfBoundedLipschitz_mul,
    anzellottiPairing_w1pTopMul Ω hF, w1pTopRep_w1pTopOfBoundedLipschitz_eq_indicator,
    w1pTopRep_w1pTopOfBoundedLipschitz_eq_indicator]; rfl

theorem variation_anzellottiPairingLip_le (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {φ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ) {K : ℝ≥0}
    (hK : LipschitzOnWith K φ (Ω : Set (Euc (Fin n)))) :
    (anzellottiPairingLip Ω F hφ).variation ≤ ENNReal.ofReal K • F.variation :=
  (variation_anzellottiPairing_le Ω hF _).trans <| Measure.le_iff'.mpr fun s ↦ by
    simp only [smul_apply, smul_eq_mul]
    exact mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (norm_gradient_w1pTopOfBoundedLipschitz_le Ω hφ hK)) _

/-! ### 3. Extension of the normal trace to $W^{1,\infty}(\Omega)$ -/

/-- The extended interior normal trace $\langle \mathbf{F} \cdot \nu, u \rangle_{\partial E} :=
-\mathrm{div}(u \mathbf{F})(E)$ for $u \in W^{1,\infty}(\Omega)$. -/
noncomputable def normalTraceW1Infty (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (E : Set (Euc (Fin n))) (u : TauCeti.W1p volume Ω ⊤) : ℝ :=
  -(divMeasure (Ω : Set (Euc (Fin n))) (smulVectorMeasure (w1pTopRep Ω u) F)) E

theorem normalTraceW1Infty_def (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (E : Set (Euc (Fin n))) (u : TauCeti.W1p volume Ω ⊤) :
    normalTraceW1Infty Ω F E u =
      -(divMeasure (Ω : Set (Euc (Fin n))) (smulVectorMeasure (w1pTopRep Ω u) F)) E := (rfl)

@[simp] theorem normalTraceW1Infty_zero_right (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (E : Set (Euc (Fin n))) :
    normalTraceW1Infty Ω F E 0 = 0 := by simp [normalTraceW1Infty]

@[simp] theorem normalTraceW1Infty_zero_left (Ω : Opens (Euc (Fin n)))
    (E : Set (Euc (Fin n))) (u : TauCeti.W1p volume Ω ⊤) :
    normalTraceW1Infty Ω 0 E u = 0 := by simp [normalTraceW1Infty]

@[simp] theorem normalTraceW1Infty_empty (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (u : TauCeti.W1p volume Ω ⊤) :
    normalTraceW1Infty Ω F ∅ u = 0 := by simp [normalTraceW1Infty]

/-- Decomposition $\langle \mathbf{F} \cdot \nu, u \rangle_{\partial E} =
-(\overline{\nabla u \cdot \mathbf{F}})(E) - \int_E u\,\mathrm{d}(\mathrm{div}\,\mathbf{F})$. -/
theorem normalTraceW1Infty_eq_neg_integral_sub (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (E : Set (Euc (Fin n))) (u : TauCeti.W1p volume Ω ⊤) :
    normalTraceW1Infty Ω F E u =
      -(anzellottiPairing Ω F u) E -
        ∫ᵛ x in E, w1pTopRep Ω u x ∂[mulRR; divMeasure (Ω : Set (Euc (Fin n))) F] := by
  rw [normalTraceW1Infty_def, divMeasure_w1pTop_smul, add_apply,
    signedSmul_apply (integrable_w1pTopRep _ Ω u)]; ring

/-- Indicator-integral form of `normalTraceW1Infty_eq_neg_integral_sub` on a Borel set $E$. -/
theorem normalTraceW1Infty_eq_neg_integral_indicator_sub (Ω : Opens (Euc (Fin n))) (F : VecM n)
    {E : Set (Euc (Fin n))} (hE : MeasurableSet E) (u : TauCeti.W1p volume Ω ⊤) :
    normalTraceW1Infty Ω F E u =
      -∫ᵛ x, E.indicator 1 x ∂[mulRR; anzellottiPairing Ω F u] -
        ∫ᵛ x, E.indicator (w1pTopRep Ω u) x ∂[mulRR; divMeasure (Ω : Set (Euc (Fin n))) F] := by
  rw [normalTraceW1Infty_eq_neg_integral_sub, VectorMeasure.integral_indicator hE,
    VectorMeasure.integral_indicator hE]
  change -(anzellottiPairing Ω F u) E - _ =
    -(∫ᵛ _ : Euc (Fin n), (1 : ℝ) ∂[mulRR; (anzellottiPairing Ω F u).restrict E]) - _
  rw [VectorMeasure.integral_const, mul_apply', one_mul,
    VectorMeasure.restrict_apply _ hE MeasurableSet.univ, univ_inter]

theorem normalTraceW1Infty_add (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (E : Set (Euc (Fin n)))
    (u v : TauCeti.W1p volume Ω ⊤) :
    normalTraceW1Infty Ω F E (u + v) =
      normalTraceW1Infty Ω F E u + normalTraceW1Infty Ω F E v := by
  rw [normalTraceW1Infty_def, normalTraceW1Infty_def, normalTraceW1Infty_def, w1pTopRep_add,
    smulVectorMeasure_add_left F (integrable_w1pTopRep F Ω u) (integrable_w1pTopRep F Ω v),
    divMeasure_add Ω.isOpen (isExtendedDivMeasure_w1pTop_smul Ω hF u)
      (isExtendedDivMeasure_w1pTop_smul Ω hF v), add_apply, neg_add]

theorem normalTraceW1Infty_smul (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (E : Set (Euc (Fin n))) (c : ℝ) (u : TauCeti.W1p volume Ω ⊤) :
    normalTraceW1Infty Ω F E (c • u) = c * normalTraceW1Infty Ω F E u := by
  rw [normalTraceW1Infty_def, normalTraceW1Infty_def, w1pTopRep_smul,
    smulVectorMeasure_smul_left F c (integrable_w1pTopRep F Ω u), divMeasure_smul, smul_apply,
    smul_eq_mul, mul_neg]

theorem normalTraceW1Infty_neg (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (E : Set (Euc (Fin n))) (u : TauCeti.W1p volume Ω ⊤) :
    normalTraceW1Infty Ω F E (-u) = -normalTraceW1Infty Ω F E u := by
  simpa using normalTraceW1Infty_smul Ω F E (-1 : ℝ) u

theorem normalTraceW1Infty_sub (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (E : Set (Euc (Fin n)))
    (u v : TauCeti.W1p volume Ω ⊤) :
    normalTraceW1Infty Ω F E (u - v) =
      normalTraceW1Infty Ω F E u - normalTraceW1Infty Ω F E v := by
  rw [sub_eq_add_neg, normalTraceW1Infty_add Ω hF E u (-v),
    normalTraceW1Infty_neg, ← sub_eq_add_neg]

private lemma abs_apply_le_of_variation_le_smul {V : Type*} [NormedAddCommGroup V]
    {τ : SignM n} {μ : VectorMeasure (Euc (Fin n)) V} [IsFiniteMeasure μ.variation]
    {Ω : Set (Euc (Fin n))} (hΩ : MeasurableSet Ω) (hμ : IsConcentratedOn μ Ω)
    {C : ℝ} (hC0 : 0 ≤ C) (hle : τ.variation ≤ ENNReal.ofReal C • μ.variation)
    (E : Set (Euc (Fin n))) : |τ E| ≤ C * (μ.variation Ω).toReal := by
  have huniv : μ.variation univ = μ.variation Ω := by
    rw [← union_compl_self Ω, measure_union disjoint_compl_right hΩ.compl,
      isConcentratedOn_iff.mp hμ, add_zero]
  have he : ‖τ E‖ₑ ≤ ENNReal.ofReal C * μ.variation Ω := by
    refine (τ.eNorm_measure_le_variation E).trans ?_
    refine ((measure_mono (subset_univ E)).trans (hle univ)).trans_eq ?_
    rw [smul_apply, smul_eq_mul, huniv]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) he
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC0] at htr

/-- Two-term bound $|\langle \mathbf{F} \cdot \nu, u \rangle_{\partial E}| \le
\|u\|_{L^\infty(\Omega)} |\mathrm{div}\,\mathbf{F}|(\Omega) +
\|\nabla u\|_{L^\infty(\Omega)} |\mathbf{F}|(\Omega)$. -/
theorem abs_normalTraceW1Infty_le_add (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (E : Set (Euc (Fin n)))
    (u : TauCeti.W1p volume Ω ⊤) :
    |normalTraceW1Infty Ω F E u| ≤
      ‖TauCeti.W1p.value u‖ *
          ((divMeasure (Ω : Set (Euc (Fin n))) F).variation (Ω : Set (Euc (Fin n)))).toReal +
        ‖TauCeti.W1p.gradient u‖ * (F.variation (Ω : Set (Euc (Fin n)))).toReal := by
  rw [normalTraceW1Infty_def, divMeasure_w1pTop_smul, add_apply, abs_neg]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_apply_le_of_variation_le_smul Ω.isOpen.measurableSet (isConcentratedOn_divMeasure _ _)
      (norm_nonneg _) (variation_signedSmul_le_smul _ (ae_of_all _ (abs_w1pTopRep_le Ω u))) E)
    (abs_apply_le_of_variation_le_smul Ω.isOpen.measurableSet hF.isConcentratedOn
      (norm_nonneg _) (variation_anzellottiPairing_le Ω hF u) E))

/-- Norm bound $|\langle \mathbf{F} \cdot \nu, u \rangle_{\partial E}| \le
\|u\|_{W^{1,\infty}(\Omega)}\,\|\mathbf{F}\|_{\mathcal{DM}^{\mathrm{ext}}(\Omega)}$. -/
theorem abs_normalTraceW1Infty_le (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (E : Set (Euc (Fin n)))
    (u : TauCeti.W1p volume Ω ⊤) :
    |normalTraceW1Infty Ω F E u| ≤ ‖u‖ * extDivMeasureNorm (Ω : Set (Euc (Fin n))) F := by
  refine (abs_normalTraceW1Infty_le_add Ω hF E u).trans ?_
  rw [extDivMeasureNorm_def, mul_add, add_comm (‖u‖ * _)]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (TauCeti.W1p.norm_value_le u) ENNReal.toReal_nonneg)
    (mul_le_mul_of_nonneg_right (TauCeti.W1p.norm_gradient_le u) ENNReal.toReal_nonneg)

/-- The extended interior normal trace on $\partial E$ bundled as a continuous linear functional
$W^{1,\infty}(\Omega) \toL[\mathbb{R}] \mathbb{R}$. -/
noncomputable def normalTraceW1InftyCLM (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    (E : Set (Euc (Fin n))) : TauCeti.W1p volume Ω ⊤ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := normalTraceW1Infty Ω F E
      map_add' := normalTraceW1Infty_add Ω hF E
      map_smul' := fun c u ↦ by
        simpa [RingHom.id_apply] using normalTraceW1Infty_smul Ω F E c u }
    (extDivMeasureNorm (Ω : Set (Euc (Fin n))) F)
    fun u ↦ by rw [Real.norm_eq_abs, mul_comm]; exact abs_normalTraceW1Infty_le Ω hF E u

@[simp] theorem normalTraceW1InftyCLM_apply (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    (E : Set (Euc (Fin n))) (u : TauCeti.W1p volume Ω ⊤) :
    normalTraceW1InftyCLM Ω hF E u = normalTraceW1Infty Ω F E u := (rfl)

theorem norm_normalTraceW1InftyCLM_le (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (E : Set (Euc (Fin n))) :
    ‖normalTraceW1InftyCLM Ω hF E‖ ≤ extDivMeasureNorm (Ω : Set (Euc (Fin n))) F :=
  LinearMap.mkContinuous_norm_le _ (extDivMeasureNorm_nonneg _ _) _

/-- When $u \in W^{1,\infty}(\Omega)$ agrees a.e. on $\Omega$ with $\phi \in C_{\mathrm{c}}^1
(\Omega)$, the $W^{1,\infty}$ normal trace coincides with `normalTraceC1`. -/
theorem normalTraceW1Infty_eq_normalTraceC1_of_ae_eq (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {E : Set (Euc (Fin n))} (hE : MeasurableSet E) {u : TauCeti.W1p volume Ω ⊤}
    {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ (Ω : Set (Euc (Fin n))))
    (huφ : TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set (Euc (Fin n)))] φ) :
    normalTraceW1Infty Ω F E u = normalTraceC1 (Ω : Set (Euc (Fin n))) F E φ := by
  have heq := eqOn_w1pTopRep_of_continuousOn_ae_eq Ω u hφ.continuous.continuousOn huφ
  have hrep_eq : w1pTopRep Ω u = φ := by
    ext x; by_cases hx : x ∈ Ω
    · exact heq hx
    · rw [w1pTopRep_of_notMem Ω u hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm)]
  have hg_int : F.Integrable (gradient φ) :=
    (continuous_gradient_of_contDiff hφ).integrable_of_hasCompactSupport
      (hasCompactSupport_gradient hcφ)
  rw [normalTraceW1Infty_eq_neg_integral_sub,
    anzellottiPairing_eq_withDensity_of_contDiff Ω hF hφ huφ,
    VectorMeasure.withDensity_apply hg_int, ← VectorMeasure.integral_indicator hE,
    hrep_eq, ← VectorMeasure.integral_indicator hE, normalTraceC1_def]

/-- Consistency of `normalTraceW1Infty` with `normalTraceC1` for every compactly supported $C^1$
test function $\phi \in C_{\mathrm{c}}^1(\Omega)$. -/
theorem normalTraceW1Infty_eq_normalTraceC1 (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {E : Set (Euc (Fin n))} (hE : MeasurableSet E)
    {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ (Ω : Set (Euc (Fin n)))) :
    normalTraceW1Infty Ω F E
        (w1pTopOfBoundedLipschitz Ω
          (isBoundedLipschitzOn_of_contDiff_hasCompactSupport (Ω : Set (Euc (Fin n))) hφ hcφ)) =
      normalTraceC1 (Ω : Set (Euc (Fin n))) F E φ :=
  normalTraceW1Infty_eq_normalTraceC1_of_ae_eq Ω hF hE hφ hcφ hsupp
    (value_w1pTopOfBoundedLipschitz_ae Ω _)

private lemma isConcentratedOn_closure_of_integral_smooth_diff_eq_zero
    (Ω : Opens (Euc (Fin n))) {E : Set (Euc (Fin n))} {σ : SignM n}
    (hσ : IsConcentratedOn σ (Ω : Set (Euc (Fin n))))
    (h0 : ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Euc (Fin n))) \ closure E → ∫ᵛ x, φ x ∂[mulRR; σ] = 0) :
    IsConcentratedOn σ (closure E) := by
  let W : Set (Euc (Fin n)) := (Ω : Set (Euc (Fin n))) \ closure E
  have hWo : IsOpen W := Ω.isOpen.sdiff isClosed_closure
  have hres0 : σ.restrict W = 0 :=
    signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq hWo
      (isConcentratedOn_restrict_self σ hWo.measurableSet) (isConcentratedOn_zero W)
      fun φ hφ hcφ hsφ ↦ by
        rw [integral_restrict_eq_of_tsupport_subset_meas σ hWo.measurableSet hφ.continuous hcφ hsφ,
          VectorMeasure.integral_zero_vectorMeasure]
        exact h0 φ hφ hcφ hsφ
  have hW_var : σ.variation W = 0 := by
    simpa [VectorMeasure.variation_restrict hWo.measurableSet] using
      congrArg (fun τ : SignM n ↦ τ.variation univ) hres0
  rw [isConcentratedOn_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hW_var (isConcentratedOn_iff.mp hσ))
  exact (em (x ∈ (Ω : Set (Euc (Fin n))))).elim (fun hxΩ ↦ Or.inl ⟨hxΩ, hx⟩) Or.inr

/-- Any normal trace measure $\nu$ of $E$ in $\Omega$ is concentrated on $\overline{E}$. -/
theorem isConcentratedOn_closure_of_hasNormalTraceMeasure (Ω : Opens (Euc (Fin n)))
    {F : VecM n} {E : Set (Euc (Fin n))} {ν : SignM n}
    (hν : HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F E ν) :
    IsConcentratedOn ν (closure E) := by
  obtain ⟨hν_conc, hν_eq⟩ := hasNormalTraceMeasure_iff.mp hν
  refine isConcentratedOn_closure_of_integral_smooth_diff_eq_zero Ω hν_conc fun φ hφ hcφ hsφ ↦ ?_
  rw [← hν_eq φ (hφ.of_le (by simp)) hcφ (hsφ.trans sdiff_subset), normalTraceC1_def]
  have h1 : E.indicator (gradient φ) = 0 := by
    ext x i; by_cases hx : x ∈ E
    · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦
        (hsφ (tsupport_gradient_subset φ hm)).2 (subset_closure hx)]
    · simp [hx]
  have h2 : E.indicator φ = 0 := by
    ext x; by_cases hx : x ∈ E
    · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ (hsφ hm).2 (subset_closure hx)]
    · simp [hx]
  simp [h1, h2]

/-- When the normal trace on a Borel set $E \Subset \Omega$ is represented by a Radon measure
$\nu$, the $W^{1,\infty}(\Omega)$ normal trace agrees with $\int u\,\mathrm{d}\nu$. -/
theorem normalTraceW1Infty_eq_integral_of_hasNormalTraceMeasure (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {E : Set (Euc (Fin n))} (hE : MeasurableSet E)
    (hEΩ : IsCompactlyContained E (Ω : Set (Euc (Fin n))))
    {ν : SignM n} (hν : HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F E ν)
    (u : TauCeti.W1p volume Ω ⊤) :
    normalTraceW1Infty Ω F E u = ∫ᵛ x, w1pTopRep Ω u x ∂[mulRR; ν] := by
  obtain ⟨hFE, rfl⟩ := (hasNormalTraceMeasure_iff_eq_divMeasure_sub Ω.isOpen hF hE).mp hν
  let G : VecM n := smulVectorMeasure (w1pTopRep Ω u) (F.restrict E)
  have hG : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) G :=
    isExtendedDivMeasure_w1pTop_smul Ω hFE u
  have hG_conc : IsConcentratedOn G (closure E) :=
    isConcentratedOn_smulVectorMeasure _ ((isConcentratedOn_restrict_self F hE).mono subset_closure)
  have hdivG_conc : IsConcentratedOn (divMeasure (Ω : Set (Euc (Fin n))) G) (closure E) :=
    isConcentratedOn_closure_of_integral_smooth_diff_eq_zero Ω (isConcentratedOn_divMeasure _ _)
      fun φ hφ hcφ hsφ ↦ by
        rw [integral_divMeasure_eq_neg_integral_gradient_smooth Ω.isOpen hG hφ hcφ
          (hsφ.trans sdiff_subset)]
        have hae0 : gradient φ =ᵐ[G.variation] 0 := by
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hG_conc)]
            with x hx
          exact image_eq_zero_of_notMem_tsupport fun hg ↦
            (hsφ (tsupport_gradient_subset φ hg)).2 (not_not.mp hx)
        rw [VectorMeasure.integral_eq_zero_of_ae hae0, neg_zero]
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (Ω := Ω) (n := ⊤)
    hEΩ.isCompact_closure hEΩ.closure_subset
  have hKV : closure E ⊆ interior {x | χ x = 1} := subset_interior_iff_mem_nhdsSet.mpr hχ1
  have hdivG_univ : (divMeasure (Ω : Set (Euc (Fin n))) G) univ = 0 := by
    have hconst : (divMeasure (Ω : Set _) G) univ =
        ∫ᵛ _ : Euc (Fin n), (1 : ℝ) ∂[mulRR; divMeasure (Ω : Set _) G] := by
      rw [VectorMeasure.integral_const, mul_apply', one_mul]
    have hae_χ : (fun _ : Euc (Fin n) ↦ (1 : ℝ)) =ᵐ[(divMeasure (Ω : Set _) G).variation] χ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hdivG_conc)]
        with x hx
      exact (interior_subset (hKV (not_not.mp hx))).symm
    have hae_grad : gradient (χ : Euc (Fin n) → ℝ) =ᵐ[G.variation] 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hG_conc)]
        with x hx
      have hev : (χ : Euc (Fin n) → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_interior.mem_nhds (hKV (not_not.mp hx)))
          fun _ hy ↦ interior_subset hy
      rw [hev.gradient_eq]; simp [gradient]
    rw [hconst, VectorMeasure.integral_congr_ae hae_χ,
      integral_divMeasure_eq_neg_integral_gradient_smooth Ω.isOpen hG
        χ.contDiff χ.hasCompactSupport χ.tsupport_subset,
      VectorMeasure.integral_eq_zero_of_ae hae_grad, neg_zero]
  have heval := congrArg (fun σ : SignM n ↦ σ univ) (divMeasure_w1pTop_smul Ω (F.restrict E) u)
  rw [show smulVectorMeasure (w1pTopRep Ω u) (F.restrict E) = G from rfl, hdivG_univ, add_apply,
    signedSmul_apply (integrable_w1pTopRep _ Ω u), VectorMeasure.setIntegral_univ,
    ← anzellottiPairing_restrict Ω hF hE hFE u,
    VectorMeasure.restrict_apply _ hE MeasurableSet.univ, univ_inter] at heval
  rw [VectorMeasure.integral_sub_vectorMeasure (integrable_w1pTopRep _ Ω u)
      (integrable_w1pTopRep _ Ω u), normalTraceW1Infty_eq_neg_integral_sub]
  linarith [heval]

/-- Evaluating the extended normal trace on a constant function $c\,\mathbf{1}_\Omega \in
W^{1,\infty}(\Omega)$ yields $-c\,(\mathrm{div}\,\mathbf{F})(E)$. -/
theorem normalTraceW1Infty_w1pTopConst (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (E : Set (Euc (Fin n))) (c : ℝ) :
    normalTraceW1Infty Ω F E (w1pTopConst Ω c) =
      -c * (divMeasure (Ω : Set (Euc (Fin n))) F) E := by
  have heq : w1pTopConst Ω c = c • w1pTopOne Ω :=
    w1pTop_ext_w1pTopRep fun _ hx ↦ by simp [hx]
  rw [heq, normalTraceW1Infty_smul, normalTraceW1Infty_def, w1pTopRep_w1pTopOne,
    smulVectorMeasure_indicator_one_of_isConcentratedOn hF.isConcentratedOn]
  ring

/-- Balance law for the extended normal trace tested against $\mathbf{1}_\Omega \in
W^{1,\infty}(\Omega)$: $\langle \mathbf{F} \cdot \nu, \mathbf{1}_\Omega \rangle_{\partial E} =
-(\mathrm{div}\,\mathbf{F})(E)$. -/
@[simp] theorem normalTraceW1Infty_w1pTopOne (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (E : Set (Euc (Fin n))) :
    normalTraceW1Infty Ω F E (w1pTopOne Ω) = -(divMeasure (Ω : Set (Euc (Fin n))) F) E := by
  rw [w1pTopOne_eq_w1pTopConst]
  simpa using normalTraceW1Infty_w1pTopConst Ω hF E 1

end ProductRule

end Papers.arxiv_2410_09214
