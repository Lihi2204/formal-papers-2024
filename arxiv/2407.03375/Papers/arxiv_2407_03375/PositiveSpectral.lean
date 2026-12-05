module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Burger, N. Loy, A. Rossi, "Asymptotic
   and stability analysis of kinetic models for opinion formation on networks: an Allen-Cahn
   approach", arXiv:2407.03375 (v1), https://arxiv.org/abs/2407.03375. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2407_03375.AllenCahn

import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Krein-Rutman Positive Spectral Theory for Integral Operators

Formalization of the Krein-Rutman / Jentzsch positive eigenfunction theorem and the coupled
positive eigenvalue existence theorem used in Section 2.3 and Section 4.2 of Burger, Loy, and
Rossi, *"Asymptotic and stability analysis of kinetic models for opinion formation on networks: an
Allen-Cahn approach"* (`arXiv:2407.03375v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_03375.exists_pos_eigenfunction_integralOp`: Krein-Rutman / Jentzsch
  existence of a strictly positive eigenvalue and a.e. positive eigenfunction for bounded positive
  integral operators on $L^2(\mathbb{R}_+, \mu)$, proved via Tychonoff's fixed-point theorem on a
  weakly compact convex density set in $L^2(\mu)$.
* `Papers.arxiv_2407_03375.eigenvalue_le_mul_of_kernel_le_mul`,
  `Papers.arxiv_2407_03375.eigenvalue_eq_of_adjoint_and_bounds`: spectral radius comparison and
  eigenvalue enclosure lemmas used by `exists_pos_eigenvalue_resolvent_eq_one` in
  `ResolventEigenvalue.lean`.
-/

public section

namespace Papers.arxiv_2407_03375

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

/-! ### 1. Connectivity Measure, $L^2(\mu)$ Integral Operators, and Weak Compactness -/

lemma ae_connDomain_connMeasure {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) :
    ∀ᵐ c ∂connMeasure g, c ∈ connDomain := by
  have _ := hg
  rw [connMeasure_def, ae_withDensity_iff hg_meas.ennreal_ofReal, connLebMeasure_def]
  filter_upwards [ae_restrict_mem measurableSet_connDomain] with c hc _
  exact hc

lemma connMeasure_connDomain {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) :
    connMeasure g connDomain = 1 := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  have h_ae : connDomain =ᵐ[connMeasure g] univ :=
    ae_eq_univ.mpr (ae_connDomain_connMeasure hg hg_meas)
  rw [measure_congr h_ae, measure_univ]

lemma integral_connMeasure {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) (f : ℝ → ℝ) :
    (∫ c, f c ∂connMeasure g) = ∫ c in connDomain, f c * g c := by
  rw [connMeasure_def, integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← connLebMeasure_def]
  refine setIntegral_congr_fun measurableSet_connDomain fun c hc ↦ ?_
  rw [ENNReal.toReal_ofReal (hg.nonneg c hc), smul_eq_mul, mul_comm]

lemma integral_pos_of_ae_pos {μ : Measure ℝ}
    (hμ_ne : μ univ ≠ 0) {f : ℝ → ℝ}
    (hf_pos : ∀ᵐ c ∂μ, 0 < f c) (hf_int : Integrable f μ) :
    0 < ∫ c, f c ∂μ := by
  have hnn : 0 ≤ᵐ[μ] f := hf_pos.mono fun _ h ↦ le_of_lt h
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun heq ↦ ?_
  rw [eq_comm, integral_eq_zero_iff_of_nonneg_ae hnn hf_int] at heq
  have hfalse : ∀ᵐ _ : ℝ ∂μ, False := by
    filter_upwards [hf_pos, heq] with c hp hz
    exact ne_of_gt hp hz
  have h0 : μ univ = 0 := by simpa [ae_iff] using hfalse
  exact hμ_ne h0

lemma integral_mul_pos_of_nonneg_ae_integral_one {g h f : ℝ → ℝ}
    (hg : IsConnectivityDensity g) (hg_meas : Measurable g)
    (hh_pos : ∀ c ∈ connDomain, 0 < h c) (hf_nn : 0 ≤ᵐ[connMeasure g] f)
    (hf_int1 : ∫ c, f c ∂connMeasure g = 1)
    (hprod_int : Integrable (fun c ↦ h c * f c) (connMeasure g)) :
    0 < ∫ c, h c * f c ∂connMeasure g := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  have hnn : 0 ≤ᵐ[connMeasure g] fun c ↦ h c * f c := by
    filter_upwards [ae_connDomain_connMeasure hg hg_meas, hf_nn] with c hc hfc
    exact mul_nonneg (le_of_lt (hh_pos c hc)) hfc
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun heq ↦ ?_
  rw [eq_comm, integral_eq_zero_iff_of_nonneg_ae hnn hprod_int] at heq
  have hf0 : f =ᵐ[connMeasure g] 0 := by
    filter_upwards [ae_connDomain_connMeasure hg hg_meas, heq] with c hc hmul
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt (hh_pos c hc))
  rw [integral_congr_ae hf0] at hf_int1
  simp only [Pi.zero_apply, integral_zero] at hf_int1
  norm_num at hf_int1

private noncomputable def integralOpFun (K : ℝ → ℝ → ℝ) (g f : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ c₁, K c c₁ * f c₁ ∂connMeasure g

private lemma integralOpFun_eq_setIntegral {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (c : ℝ) :
    integralOpFun K g f c = ∫ c₁ in connDomain, K c c₁ * f c₁ * g c₁ := by
  rw [integralOpFun, integral_connMeasure hg hg_meas]

private lemma measurable_integralOpFun {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    {K : ℝ → ℝ → ℝ} (hK_meas : Measurable (Function.uncurry K))
    {f : ℝ → ℝ} (hf_meas : Measurable f) :
    Measurable (integralOpFun K g f) := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  exact (hK_meas.mul (hf_meas.comp measurable_snd)).stronglyMeasurable
    |>.integral_prod_right'.measurable

private lemma integrable_of_memLp2 {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (f : Lp ℝ 2 (connMeasure g)) :
    Integrable (f : ℝ → ℝ) (connMeasure g) := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  exact (Lp.memLp f).integrable one_le_two

private lemma integrable_kernel_mul {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) {K : ℝ → ℝ → ℝ} {B : ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |K c c₁| ≤ B)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f (connMeasure g))
    {c : ℝ} (hc : c ∈ connDomain) :
    Integrable (fun c₁ ↦ K c c₁ * f c₁) (connMeasure g) := by
  refine (hf_int.norm.const_mul B).mono'
    (((hK_meas.comp (measurable_const.prodMk measurable_id)).mul hf_meas).aestronglyMeasurable) ?_
  filter_upwards [ae_connDomain_connMeasure hg hg_meas] with c₁ hc₁
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hK_bdd c hc c₁ hc₁) (abs_nonneg _)

private lemma integralOpFun_abs_le {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) {K : ℝ → ℝ → ℝ} {B : ℝ}
    (hK_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |K c c₁| ≤ B)
    {f : ℝ → ℝ} (hf_int : Integrable f (connMeasure g)) {c : ℝ} (hc : c ∈ connDomain) :
    |integralOpFun K g f c| ≤ B * ∫ c₁, |f c₁| ∂connMeasure g := by
  have hB : 0 ≤ B := (abs_nonneg (K c c)).trans (hK_bdd c hc c hc)
  rw [← Real.norm_eq_abs]
  calc ‖∫ c₁, K c c₁ * f c₁ ∂connMeasure g‖
      ≤ ∫ c₁, ‖K c c₁ * f c₁‖ ∂connMeasure g := norm_integral_le_integral_norm _
    _ ≤ ∫ c₁, B * |f c₁| ∂connMeasure g := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hf_int.norm.const_mul B) ?_
        filter_upwards [ae_connDomain_connMeasure hg hg_meas] with c₁ hc₁
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hK_bdd c hc c₁ hc₁) (abs_nonneg _)
    _ = B * ∫ c₁, |f c₁| ∂connMeasure g := integral_const_mul _ _

private lemma memLp2_integralOpFun {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) {K : ℝ → ℝ → ℝ} {B : ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |K c c₁| ≤ B)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f (connMeasure g)) :
    MemLp (integralOpFun K g f) 2 (connMeasure g) := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  refine (memLp_top_of_bound (measurable_integralOpFun hg hK_meas hf_meas).aestronglyMeasurable
    (B * ∫ c₁, |f c₁| ∂connMeasure g) ?_).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  filter_upwards [ae_connDomain_connMeasure hg hg_meas] with c hc
  rw [Real.norm_eq_abs]
  exact integralOpFun_abs_le hg hg_meas hK_bdd hf_int hc

private lemma integrable_mul_integralOpFun {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) {K : ℝ → ℝ → ℝ} {B : ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |K c c₁| ≤ B)
    {φ f : ℝ → ℝ} (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    (hφ_int : Integrable φ (connMeasure g)) (hf_int : Integrable f (connMeasure g)) :
    Integrable (fun c ↦ φ c * integralOpFun K g f c) (connMeasure g) := by
  refine (hφ_int.norm.const_mul (B * ∫ c₁, |f c₁| ∂connMeasure g)).mono'
    ((hφ_meas.mul (measurable_integralOpFun hg hK_meas hf_meas)).aestronglyMeasurable) ?_
  filter_upwards [ae_connDomain_connMeasure hg hg_meas] with c hc
  rw [Real.norm_eq_abs, abs_mul, mul_comm (B * _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (integralOpFun_abs_le hg hg_meas hK_bdd hf_int hc)
    (abs_nonneg _)

private lemma integralOpFun_mono_kernel {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) {K₁ K₂ : ℝ → ℝ → ℝ} {B₁ B₂ : ℝ}
    (hK₁_meas : Measurable (Function.uncurry K₁))
    (hK₁_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |K₁ c c₁| ≤ B₁)
    (hK₂_meas : Measurable (Function.uncurry K₂))
    (hK₂_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |K₂ c c₁| ≤ B₂)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f (connMeasure g))
    (hf_nn : 0 ≤ᵐ[connMeasure g] f) {c : ℝ} (hc : c ∈ connDomain)
    (hle : ∀ c₁ ∈ connDomain, K₁ c c₁ ≤ K₂ c c₁) :
    integralOpFun K₁ g f c ≤ integralOpFun K₂ g f c := by
  refine integral_mono_ae
    (integrable_kernel_mul hg hg_meas hK₁_meas hK₁_bdd hf_meas hf_int hc)
    (integrable_kernel_mul hg hg_meas hK₂_meas hK₂_bdd hf_meas hf_int hc) ?_
  filter_upwards [ae_connDomain_connMeasure hg hg_meas, hf_nn] with c₁ hc₁ hf1
  exact mul_le_mul_of_nonneg_right (hle c₁ hc₁) hf1

private lemma fubini_integralOpFun {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) {K : ℝ → ℝ → ℝ} {B : ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |K c c₁| ≤ B)
    {φ f : ℝ → ℝ} (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    (hφ_int : Integrable φ (connMeasure g)) (hf_int : Integrable f (connMeasure g)) :
    (∫ c, φ c * integralOpFun K g f c ∂connMeasure g) =
      ∫ c₁, integralOpFun (flip K) g φ c₁ * f c₁ ∂connMeasure g := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  have hB : 0 ≤ B := (abs_nonneg (K 1 1)).trans (hK_bdd 1 zero_lt_one 1 zero_lt_one)
  have h_prod_int : Integrable (fun p : ℝ × ℝ ↦ φ p.1 * K p.1 p.2 * f p.2)
      ((connMeasure g).prod (connMeasure g)) := by
    refine ((hφ_int.norm.mul_prod hf_int.norm).const_mul B).mono'
      ((((hφ_meas.comp measurable_fst).mul hK_meas).mul
        (hf_meas.comp measurable_snd)).aestronglyMeasurable) ?_
    have hae1 : ∀ᵐ p : ℝ × ℝ ∂((connMeasure g).prod (connMeasure g)), p.1 ∈ connDomain :=
      Measure.quasiMeasurePreserving_fst.ae (ae_connDomain_connMeasure hg hg_meas)
    have hae2 : ∀ᵐ p : ℝ × ℝ ∂((connMeasure g).prod (connMeasure g)), p.2 ∈ connDomain :=
      Measure.quasiMeasurePreserving_snd.ae (ae_connDomain_connMeasure hg hg_meas)
    filter_upwards [hae1, hae2] with p hp1 hp2
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |φ p.1| * |K p.1 p.2| * |f p.2|
        ≤ |φ p.1| * B * |f p.2| := by gcongr; exact hK_bdd p.1 hp1 p.2 hp2
      _ = B * (|φ p.1| * |f p.2|) := by ring
  have h_lhs : (∫ c, φ c * integralOpFun K g f c ∂connMeasure g) =
      ∫ c, ∫ c₁, φ c * K c c₁ * f c₁ ∂connMeasure g ∂connMeasure g := by
    congr 1 with c
    rw [integralOpFun, ← integral_const_mul]
    congr 1 with c₁; ring
  have h_rhs : (∫ c₁, integralOpFun (flip K) g φ c₁ * f c₁ ∂connMeasure g) =
      ∫ c₁, ∫ c, φ c * K c c₁ * f c₁ ∂connMeasure g ∂connMeasure g := by
    congr 1 with c₁
    rw [integralOpFun, ← integral_mul_const]
    congr 1 with c; dsimp only [flip]; ring
  rw [h_lhs, h_rhs, integral_integral_swap h_prod_int]

private noncomputable def toWD (g : ℝ → ℝ) :
    Lp ℝ 2 (connMeasure g) ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ 2 (connMeasure g)) :=
  InnerProductSpace.toDual ℝ (Lp ℝ 2 (connMeasure g))

private noncomputable def fromWD (g : ℝ → ℝ) (ℓ : WeakDual ℝ (Lp ℝ 2 (connMeasure g))) :
    Lp ℝ 2 (connMeasure g) :=
  (toWD g).symm (WeakDual.toStrongDual ℓ)

private lemma weakDual_apply_eq_inner (g : ℝ → ℝ)
    (ℓ : WeakDual ℝ (Lp ℝ 2 (connMeasure g))) (ψ : Lp ℝ 2 (connMeasure g)) :
    ℓ ψ = ⟪ψ, fromWD g ℓ⟫_ℝ := by
  have h1 : WeakDual.toStrongDual ℓ = toWD g (fromWD g ℓ) :=
    ((toWD g).apply_symm_apply _).symm
  change (WeakDual.toStrongDual ℓ) ψ = _
  rw [h1, toWD, InnerProductSpace.toDual_apply_apply, real_inner_comm]

private lemma weakDual_toWeakDual_apply (g : ℝ → ℝ) (f ψ : Lp ℝ 2 (connMeasure g)) :
    (StrongDual.toWeakDual (toWD g f)) ψ = ⟪ψ, f⟫_ℝ := by
  change (toWD g f) ψ = _
  rw [toWD, InnerProductSpace.toDual_apply_apply, real_inner_comm]

private lemma fromWD_toWeakDual (g : ℝ → ℝ) (f : Lp ℝ 2 (connMeasure g)) :
    fromWD g (StrongDual.toWeakDual (toWD g f)) = f :=
  (toWD g).symm_apply_apply f

private lemma fromWD_add_smul (g : ℝ → ℝ)
    (ℓ₁ ℓ₂ : WeakDual ℝ (Lp ℝ 2 (connMeasure g))) (a b : ℝ) :
    fromWD g (a • ℓ₁ + b • ℓ₂) = a • fromWD g ℓ₁ + b • fromWD g ℓ₂ := by
  dsimp only [fromWD]
  simp [map_add, map_smul]

private def weakPosDensitySet (g : ℝ → ℝ) (R : ℝ) :
    Set (WeakDual ℝ (Lp ℝ 2 (connMeasure g))) :=
  {ℓ | ℓ ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R ∧
    (0 ≤ᵐ[connMeasure g] (fromWD g ℓ : ℝ → ℝ)) ∧
    (∫ c, (fromWD g ℓ : ℝ → ℝ) c ∂connMeasure g = 1)}

private noncomputable def oneLp (g : ℝ → ℝ) [IsProbabilityMeasure (connMeasure g)] :
    Lp ℝ 2 (connMeasure g) :=
  MemLp.toLp (fun _ : ℝ ↦ (1 : ℝ)) (memLp_const (1 : ℝ))

private lemma oneLp_coeFn (g : ℝ → ℝ) [IsProbabilityMeasure (connMeasure g)] :
    (oneLp g : ℝ → ℝ) =ᵐ[connMeasure g] fun _ ↦ (1 : ℝ) :=
  MemLp.coeFn_toLp (memLp_const (p := (2 : ℝ≥0∞)) (1 : ℝ))

private lemma inner_one_eq_integral {g : ℝ → ℝ} [IsProbabilityMeasure (connMeasure g)]
    (f : Lp ℝ 2 (connMeasure g)) :
    ⟪oneLp g, f⟫_ℝ = ∫ c, (f : ℝ → ℝ) c ∂connMeasure g := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [oneLp_coeFn g] with c hc
  rw [hc, Real.inner_apply, one_mul]

private lemma inner_nonneg_iff_ae_nonneg {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (f : Lp ℝ 2 (connMeasure g)) :
    (0 ≤ᵐ[connMeasure g] (f : ℝ → ℝ)) ↔
      ∀ φ : Lp ℝ 2 (connMeasure g), (0 ≤ᵐ[connMeasure g] (φ : ℝ → ℝ)) → 0 ≤ ⟪φ, f⟫_ℝ := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  constructor
  · intro hf φ hφ
    rw [L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hf, hφ] with c hfc hφc
    rw [Real.inner_apply]
    exact mul_nonneg hφc hfc
  · intro hall
    set A := {c : ℝ | (f : ℝ → ℝ) c < 0}
    have hA_meas : MeasurableSet A :=
      measurableSet_lt (Lp.stronglyMeasurable f).measurable measurable_const
    let φ : Lp ℝ 2 (connMeasure g) := indicatorConstLp 2 hA_meas (measure_ne_top _ _) (1 : ℝ)
    have hφ_nn : 0 ≤ᵐ[connMeasure g] (φ : ℝ → ℝ) := by
      filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := connMeasure g)
        (hs := hA_meas) (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with c hc
      rw [hc]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) c
    have h_inner_eq : ⟪φ, f⟫_ℝ = ∫ c in A, (f : ℝ → ℝ) c ∂connMeasure g := by
      rw [L2.inner_def, ← integral_indicator hA_meas]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := connMeasure g)
        (hs := hA_meas) (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with c hc
      rw [hc, Real.inner_apply]
      by_cases hcA : c ∈ A <;> simp [hcA]
    have h_int_zero : ∫ c in A, (f : ℝ → ℝ) c ∂connMeasure g = 0 :=
      le_antisymm (setIntegral_nonpos hA_meas fun _ hc ↦ le_of_lt hc)
        (h_inner_eq ▸ hall φ hφ_nn)
    have h_ae_zero : ∀ᵐ c ∂(connMeasure g).restrict A, (f : ℝ → ℝ) c = 0 := by
      have h_neg_ae : 0 ≤ᵐ[(connMeasure g).restrict A] fun c ↦ -(f : ℝ → ℝ) c := by
        filter_upwards [ae_restrict_mem hA_meas] with c hc
        have hfc : (f : ℝ → ℝ) c < 0 := hc
        have h0 : (0 : ℝ → ℝ) c = 0 := rfl
        linarith
      have h_neg_int : ∫ c in A, -(f : ℝ → ℝ) c ∂connMeasure g = 0 := by
        rw [integral_neg, h_int_zero, neg_zero]
      rw [integral_eq_zero_iff_of_nonneg_ae h_neg_ae
        (integrable_of_memLp2 hg f).integrableOn.neg] at h_neg_int
      filter_upwards [h_neg_int] with c hc
      have hfc : -(f : ℝ → ℝ) c = 0 := hc
      linarith
    have h_zero : connMeasure g ({c | ¬ (f : ℝ → ℝ) c = 0} ∩ A) = 0 := by
      rw [← Measure.restrict_apply' hA_meas]
      simpa [ae_iff] using h_ae_zero
    rw [Filter.EventuallyLE, ae_iff]
    refine measure_mono_null (fun c (hc : ¬ (0 : ℝ → ℝ) c ≤ (f : ℝ → ℝ) c) ↦ ?_) h_zero
    have hlt : (f : ℝ → ℝ) c < 0 := not_le.mp hc
    exact ⟨ne_of_lt hlt, hlt⟩

private lemma norm_toWeakDual_le_of_ae_bounds {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    {f : Lp ℝ 2 (connMeasure g)} {R : ℝ} (hR : 0 ≤ R)
    (hnn : 0 ≤ᵐ[connMeasure g] (f : ℝ → ℝ))
    (hle : ∀ᵐ c ∂connMeasure g, (f : ℝ → ℝ) c ≤ R) :
    StrongDual.toWeakDual (toWD g f) ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  change dist (WeakDual.toStrongDual (StrongDual.toWeakDual (toWD g f))) 0 ≤ R
  have h_eq : WeakDual.toStrongDual (StrongDual.toWeakDual (toWD g f)) = toWD g f := rfl
  rw [dist_zero_right, h_eq, LinearIsometryEquiv.norm_map, Lp.norm_def]
  have h_elp : eLpNorm (f : ℝ → ℝ) 2 (connMeasure g) ≤ ENNReal.ofReal R := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le (le_top : (2 : ℝ≥0∞) ≤ ⊤)).trans ?_
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
    refine essSup_le_of_ae_le (ENNReal.ofReal R) ?_
    filter_upwards [hnn, hle] with c h1c h2c
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg h1c]
    exact ENNReal.ofReal_le_ofReal h2c
  exact ENNReal.toReal_le_of_le_ofReal hR h_elp

private noncomputable def fwdOpLp {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) {K : ℝ → ℝ → ℝ} {B : ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |K c c₁| ≤ B)
    (f : Lp ℝ 2 (connMeasure g)) : Lp ℝ 2 (connMeasure g) :=
  MemLp.toLp (integralOpFun K g (f : ℝ → ℝ))
    (memLp2_integralOpFun hg hg_meas hK_meas hK_bdd
      (Lp.stronglyMeasurable f).measurable (integrable_of_memLp2 hg f))

private lemma fwdOpLp_coeFn {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) {K : ℝ → ℝ → ℝ} {B : ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |K c c₁| ≤ B)
    (f : Lp ℝ 2 (connMeasure g)) :
    (fwdOpLp hg hg_meas hK_meas hK_bdd f : ℝ → ℝ) =ᵐ[connMeasure g]
      integralOpFun K g (f : ℝ → ℝ) :=
  MemLp.coeFn_toLp _

private lemma inner_fwdLp_eq_weakDual_adjLp {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) {K : ℝ → ℝ → ℝ} {B : ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |K c c₁| ≤ B)
    (ℓ : WeakDual ℝ (Lp ℝ 2 (connMeasure g))) (ψ : Lp ℝ 2 (connMeasure g)) :
    ⟪ψ, fwdOpLp hg hg_meas hK_meas hK_bdd (fromWD g ℓ)⟫_ℝ =
      ℓ (fwdOpLp (K := flip K) (B := B) hg hg_meas (hK_meas.comp measurable_swap)
        (fun c hc c₁ hc₁ ↦ hK_bdd c₁ hc₁ c hc) ψ) := by
  set f := fromWD g ℓ
  rw [weakDual_apply_eq_inner g ℓ, L2.inner_def, L2.inner_def]
  have h1 : (∫ c, inner ℝ ((ψ : ℝ → ℝ) c)
      ((fwdOpLp hg hg_meas hK_meas hK_bdd f : ℝ → ℝ) c) ∂connMeasure g) =
      ∫ c, (ψ : ℝ → ℝ) c * integralOpFun K g (f : ℝ → ℝ) c ∂connMeasure g := by
    refine integral_congr_ae ?_
    filter_upwards [fwdOpLp_coeFn hg hg_meas hK_meas hK_bdd f] with c hc
    rw [hc, Real.inner_apply]
  have h2 : (∫ c, inner ℝ
      ((fwdOpLp (K := flip K) (B := B) hg hg_meas (hK_meas.comp measurable_swap)
        (fun c hc c₁ hc₁ ↦ hK_bdd c₁ hc₁ c hc) ψ : ℝ → ℝ) c)
      ((f : ℝ → ℝ) c) ∂connMeasure g) =
      ∫ c, integralOpFun (flip K) g (ψ : ℝ → ℝ) c * (f : ℝ → ℝ) c ∂connMeasure g := by
    refine integral_congr_ae ?_
    filter_upwards [fwdOpLp_coeFn (K := flip K) (B := B) hg hg_meas (hK_meas.comp measurable_swap)
      (fun c hc c₁ hc₁ ↦ hK_bdd c₁ hc₁ c hc) ψ] with c hc
    rw [hc, Real.inner_apply]
  rw [h1, h2]
  exact fubini_integralOpFun hg hg_meas hK_meas hK_bdd
    (Lp.stronglyMeasurable ψ).measurable (Lp.stronglyMeasurable f).measurable
    (integrable_of_memLp2 hg ψ) (integrable_of_memLp2 hg f)

private lemma isCompact_weakPosDensitySet {g : ℝ → ℝ} (hg : IsConnectivityDensity g) (R : ℝ) :
    IsCompact (weakPosDensitySet g R) := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  let H := Lp ℝ 2 (connMeasure g)
  let oneH : H := oneLp g
  have h_eq : weakPosDensitySet g R =
      ((WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R) ∩
      {ℓ : WeakDual ℝ H | ℓ oneH = 1}) ∩
      ⋂ (φ : H) (_ : 0 ≤ᵐ[connMeasure g] (φ : ℝ → ℝ)),
        {ℓ : WeakDual ℝ H | 0 ≤ ℓ φ} := by
    ext ℓ
    simp only [weakPosDensitySet, H, mem_inter_iff, Set.mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨hball, hnn, hint⟩
      refine ⟨⟨hball, ?_⟩, fun φ hφ ↦ ?_⟩
      · rw [weakDual_apply_eq_inner g ℓ oneH, inner_one_eq_integral]; exact hint
      · rw [weakDual_apply_eq_inner g ℓ φ]
        exact (inner_nonneg_iff_ae_nonneg hg _).mp hnn φ hφ
    · rintro ⟨⟨hball, hone⟩, hall⟩
      refine ⟨hball, ?_, ?_⟩
      · exact (inner_nonneg_iff_ae_nonneg hg _).mpr fun φ hφ ↦ by
          rw [← weakDual_apply_eq_inner g ℓ φ]; exact hall φ hφ
      · rw [← inner_one_eq_integral, ← weakDual_apply_eq_inner g ℓ oneH]; exact hone
  rw [h_eq]
  refine ((WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) R).inter_right
    (isClosed_eq (WeakDual.eval_continuous oneH) continuous_const)).inter_right ?_
  exact isClosed_iInter fun φ ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (WeakDual.eval_continuous φ)

private lemma convex_weakPosDensitySet {g : ℝ → ℝ} (hg : IsConnectivityDensity g) (R : ℝ) :
    Convex ℝ (weakPosDensitySet g R) := by
  intro ℓ₁ ⟨hb₁, hnn₁, hi₁⟩ ℓ₂ ⟨hb₂, hnn₂, hi₂⟩ a b ha hb hab
  set f₁ : Lp ℝ 2 (connMeasure g) := fromWD g ℓ₁
  set f₂ : Lp ℝ 2 (connMeasure g) := fromWD g ℓ₂
  have h_lin : fromWD g (a • ℓ₁ + b • ℓ₂) = a • f₁ + b • f₂ := fromWD_add_smul g ℓ₁ ℓ₂ a b
  have h_ae : (fun c ↦ ((a • f₁ + b • f₂ : Lp ℝ 2 (connMeasure g)) : ℝ → ℝ) c) =ᵐ[connMeasure g]
      fun c ↦ a * (f₁ : ℝ → ℝ) c + b * (f₂ : ℝ → ℝ) c := by
    filter_upwards [Lp.coeFn_add (a • f₁) (b • f₂),
      Lp.coeFn_smul a f₁, Lp.coeFn_smul b f₂] with c hadd ha_s hb_s
    rw [hadd, Pi.add_apply, ha_s, hb_s, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · have h_mem1 : ‖WeakDual.toStrongDual ℓ₁‖ ≤ R := by simpa [dist_zero_right] using hb₁
    have h_mem2 : ‖WeakDual.toStrongDual ℓ₂‖ ≤ R := by simpa [dist_zero_right] using hb₂
    change dist (WeakDual.toStrongDual (a • ℓ₁ + b • ℓ₂)) 0 ≤ R
    rw [dist_zero_right, map_add, map_smul, map_smul]
    calc ‖a • WeakDual.toStrongDual ℓ₁ + b • WeakDual.toStrongDual ℓ₂‖
        ≤ ‖a • WeakDual.toStrongDual ℓ₁‖ + ‖b • WeakDual.toStrongDual ℓ₂‖ := norm_add_le _ _
      _ = a * ‖WeakDual.toStrongDual ℓ₁‖ + b * ‖WeakDual.toStrongDual ℓ₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * R + b * R := by gcongr
      _ = R := by rw [← add_mul, hab, one_mul]
  · rw [h_lin]
    filter_upwards [h_ae, hnn₁, hnn₂] with c hc h1 h2
    rw [hc]; exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)
  · rw [h_lin, integral_congr_ae h_ae, integral_add
      ((integrable_of_memLp2 hg f₁).const_mul a) ((integrable_of_memLp2 hg f₂).const_mul b),
      integral_const_mul, integral_const_mul, hi₁, hi₂]
    linarith

private lemma nonempty_weakPosDensitySet {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    {R : ℝ} (hR : 1 ≤ R) :
    (weakPosDensitySet g R).Nonempty := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  have hae := oneLp_coeFn g
  refine ⟨StrongDual.toWeakDual (toWD g (oneLp g)), ?_, ?_, ?_⟩
  · exact norm_toWeakDual_le_of_ae_bounds hg (zero_le_one.trans hR)
      (hae.mono fun _ h ↦ h.symm ▸ zero_le_one) (hae.mono fun _ h ↦ h.symm ▸ hR)
  · rw [fromWD_toWeakDual]; exact hae.mono fun _ h ↦ h.symm ▸ zero_le_one
  · rw [fromWD_toWeakDual, integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-! ### 2. Positive Eigenfunction Theorem for Bounded Positive Integral Operators -/

private lemma ennreal_three_fourths_add_quarter :
    (3 : ℝ≥0∞) / 4 + (1 : ℝ≥0∞) / 4 = 1 := by
  have h1 : (3 : ℝ≥0∞) / 4 ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have h2 : (1 : ℝ≥0∞) / 4 ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (by simp),
    ENNReal.toReal_add h1 h2, ENNReal.toReal_div, ENNReal.toReal_div]
  simp; norm_num

private lemma ennreal_three_fourths_add_eighth :
    (3 : ℝ≥0∞) / 4 + ((1 : ℝ≥0∞) / 4) * ((1 : ℝ≥0∞) / 2) = (7 : ℝ≥0∞) / 8 := by
  have h1 : (3 : ℝ≥0∞) / 4 ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have h2 : (1 : ℝ≥0∞) / 4 ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have h3 : (1 : ℝ≥0∞) / 2 ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have h4 : (7 : ℝ≥0∞) / 8 ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h1, ENNReal.mul_ne_top h2 h3⟩) h4,
    ENNReal.toReal_add h1 (ENNReal.mul_ne_top h2 h3), ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div]
  simp; norm_num

private lemma ennreal_half_add_half :
    (1 : ℝ≥0∞) / 2 + (1 : ℝ≥0∞) / 2 = 1 := by
  have h1 : (1 : ℝ≥0∞) / 2 ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h1, h1⟩) (by simp),
    ENNReal.toReal_add h1 h1, ENNReal.toReal_div]
  simp; norm_num

private lemma ennreal_three_fourths_add_three_fourths :
    (3 : ℝ≥0∞) / 4 + (3 : ℝ≥0∞) / 4 = (1 : ℝ≥0∞) / 2 + 1 := by
  have h1 : (3 : ℝ≥0∞) / 4 ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have h2 : (1 : ℝ≥0∞) / 2 ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h1, h1⟩)
    (ENNReal.add_ne_top.mpr ⟨h2, by simp⟩),
    ENNReal.toReal_add h1 h1, ENNReal.toReal_add h2 (by simp),
    ENNReal.toReal_div, ENNReal.toReal_div]
  simp; norm_num

private lemma slice_measure_gt_half_of_prod_gt {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) {E : Set (ℝ × ℝ)} (hE_meas : MeasurableSet E)
    (hE_gt : (7 : ℝ≥0∞) / 8 < ((connMeasure g).prod (connMeasure g)) E) :
    (1 : ℝ≥0∞) / 2 <
      connMeasure g {c ∈ connDomain | (3 : ℝ≥0∞) / 4 < connMeasure g (Prod.mk c ⁻¹' E)} := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  let μ := connMeasure g
  let F : ℝ → Set ℝ := fun c ↦ Prod.mk c ⁻¹' E
  let S : Set ℝ := {c ∈ connDomain | (3 : ℝ≥0∞) / 4 < μ (F c)}
  have hS_sub : S ⊆ connDomain := fun _ h ↦ h.1
  have hS_meas : MeasurableSet S :=
    measurableSet_connDomain.inter
      (measurableSet_lt measurable_const (measurable_measure_prodMk_left hE_meas))
  by_contra! hle
  have h_part : μ S + μ (connDomain \ S) = 1 := by
    rw [← measure_union disjoint_sdiff_self_right (measurableSet_connDomain.diff hS_meas),
      union_sdiff_cancel hS_sub, connMeasure_connDomain hg hg_meas]
  have h_lint_le : ((connMeasure g).prod (connMeasure g)) E ≤ (7 : ℝ≥0∞) / 8 := by
    rw [Measure.prod_apply hE_meas]
    calc ∫⁻ c, μ (F c) ∂μ
        ≤ ∫⁻ c, (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) c +
            (connDomain \ S).indicator (fun _ ↦ (3 : ℝ≥0∞) / 4) c) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_connDomain_connMeasure hg hg_meas] with c hc
          by_cases hcS : c ∈ S
          · simp [hcS, prob_le_one]
          · have hnot : ¬ (3 : ℝ≥0∞) / 4 < μ (F c) := fun hgt ↦ hcS ⟨hc, hgt⟩
            simp [hc, hcS, not_lt.mp hnot]
      _ = 1 * μ S + ((3 : ℝ≥0∞) / 4) * μ (connDomain \ S) := by
          rw [lintegral_add_left (measurable_const.indicator hS_meas),
            lintegral_indicator hS_meas,
            lintegral_indicator (measurableSet_connDomain.diff hS_meas),
            lintegral_const, lintegral_const,
            Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      _ = ((3 : ℝ≥0∞) / 4) * (μ S + μ (connDomain \ S)) + ((1 : ℝ≥0∞) / 4) * μ S := by
          conv_lhs => rw [← ennreal_three_fourths_add_quarter]
          ring
      _ ≤ (3 : ℝ≥0∞) / 4 + ((1 : ℝ≥0∞) / 4) * ((1 : ℝ≥0∞) / 2) := by
          rw [h_part, mul_one]; gcongr
      _ = (7 : ℝ≥0∞) / 8 := ennreal_three_fourths_add_eighth
  exact not_lt_of_ge h_lint_le hE_gt

private lemma exists_sq_kernel_rect_lower_bound {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) {K : ℝ → ℝ → ℝ} {B : ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_pos : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 < K c c₁)
    (hK_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, K c c₁ ≤ B) :
    ∃ (S : Set ℝ) (α₀ : ℝ),
      MeasurableSet S ∧ S ⊆ connDomain ∧ 0 < (connMeasure g S).toReal ∧ 0 < α₀ ∧
      ∀ c ∈ S, ∀ c₁ ∈ S, α₀ ≤ ∫ x in connDomain, K c x * K x c₁ * g x := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  let μ := connMeasure g
  let ν := μ.prod μ
  have : IsProbabilityMeasure ν := inferInstance
  let E : ℕ → Set (ℝ × ℝ) := fun n ↦
    {p ∈ connDomain ×ˢ connDomain | (1 : ℝ) / (n + 1) ≤ K p.1 p.2}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    (measurableSet_connDomain.prod measurableSet_connDomain).inter
      (measurableSet_le measurable_const hK_meas)
  have hE_mono : Monotone E := fun m n hmn p hp ↦ ⟨hp.1, le_trans
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) hp.2⟩
  have hE_union : (⋃ n, E n) = connDomain ×ˢ connDomain := by
    ext p
    simp only [mem_iUnion, E, mem_sep_iff]
    refine ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hK_pos p.1 hp.1 p.2 hp.2)
    exact ⟨n, hp, le_of_lt hn⟩
  have h_tendsto : Tendsto (fun n ↦ ν (E n)) atTop (𝓝 1) := by
    rw [← show ν (connDomain ×ˢ connDomain) = 1 by
        rw [Measure.prod_prod, connMeasure_connDomain hg hg_meas, one_mul], ← hE_union]
    exact tendsto_measure_iUnion_atTop hE_mono
  have h_lt : (7 : ℝ≥0∞) / 8 < 1 :=
    (ENNReal.div_lt_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h_tendsto.eventually (Ioi_mem_nhds h_lt))
  have hEN_gt : (7 : ℝ≥0∞) / 8 < ν (E N) := hN N le_rfl
  let S_row : Set ℝ := {c ∈ connDomain | (3 : ℝ≥0∞) / 4 < connMeasure g (Prod.mk c ⁻¹' E N)}
  let S_col : Set ℝ :=
    {c₁ ∈ connDomain | (3 : ℝ≥0∞) / 4 < connMeasure g (Prod.mk c₁ ⁻¹' (Prod.swap ⁻¹' E N))}
  have hS_row_sub : S_row ⊆ connDomain := fun _ h ↦ h.1
  have hS_row_gt : (1 : ℝ≥0∞) / 2 < μ S_row :=
    slice_measure_gt_half_of_prod_gt hg hg_meas (hE_meas N) hEN_gt
  have hS_col_gt : (1 : ℝ≥0∞) / 2 < μ S_col := by
    have h_swap_gt : (7 : ℝ≥0∞) / 8 < ν (Prod.swap ⁻¹' E N) := by
      have h_eq : ν (Prod.swap ⁻¹' E N) = ν (E N) :=
        (Measure.measurePreserving_swap (μ := μ) (ν := μ)).measure_preimage
          (hE_meas N).nullMeasurableSet
      rwa [h_eq]
    exact slice_measure_gt_half_of_prod_gt hg hg_meas (measurable_swap (hE_meas N)) h_swap_gt
  have hS_col_meas : MeasurableSet S_col := measurableSet_connDomain.inter
    (measurableSet_lt measurable_const
      (measurable_measure_prodMk_left (measurable_swap (hE_meas N))))
  let S := S_row ∩ S_col
  have hS_meas : MeasurableSet S := (measurableSet_connDomain.inter
    (measurableSet_lt measurable_const (measurable_measure_prodMk_left (hE_meas N)))).inter
      hS_col_meas
  have hS_pos_enn : 0 < μ S := by
    have h_ui := measure_union_add_inter (μ := μ) S_row hS_col_meas
    have h_le1 : μ (S_row ∪ S_col) ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
    by_contra! h0
    rw [nonpos_iff_eq_zero.mp h0, add_zero] at h_ui
    have h_gt1 : (1 : ℝ≥0∞) < μ S_row + μ S_col :=
      ennreal_half_add_half ▸ ENNReal.add_lt_add hS_row_gt hS_col_gt
    exact not_lt_of_ge (h_ui.symm.trans_le h_le1) h_gt1
  have hB_pos : 0 < B := lt_of_lt_of_le (hK_pos 1 zero_lt_one 1 zero_lt_one)
    (hK_bdd 1 zero_lt_one 1 zero_lt_one)
  refine ⟨S, (1 / 2) * ((1 : ℝ) / (N + 1)) ^ 2, hS_meas,
    inter_subset_left.trans hS_row_sub,
    ENNReal.toReal_pos (ne_of_gt hS_pos_enn) (measure_ne_top _ _), by positivity, ?_⟩
  intro c hc c₁ hc₁
  let F_row : ℝ → Set ℝ := fun c ↦ Prod.mk c ⁻¹' E N
  let F_col : ℝ → Set ℝ := fun c₁ ↦ Prod.mk c₁ ⁻¹' (Prod.swap ⁻¹' E N)
  let I_set := F_row c ∩ F_col c₁
  have hI_meas : MeasurableSet I_set := (measurable_prodMk_left (hE_meas N)).inter
    (measurable_prodMk_left (measurable_swap (hE_meas N)))
  have hI_ge : (1 : ℝ≥0∞) / 2 ≤ μ I_set := by
    have h_ui := measure_union_add_inter (μ := μ) (F_row c) (t := F_col c₁)
      (measurable_prodMk_left (measurable_swap (hE_meas N)))
    have h_le1 : μ (F_row c ∪ F_col c₁) ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
    have h_gt32 : (1 : ℝ≥0∞) / 2 + 1 < μ (F_row c) + μ (F_col c₁) :=
      ennreal_three_fourths_add_three_fourths ▸ ENNReal.add_lt_add hc.1.2 hc₁.2.2
    have h_sub : (1 : ℝ≥0∞) / 2 + 1 ≤ 1 + μ I_set :=
      (le_of_lt h_gt32).trans (h_ui.symm ▸ add_le_add_left h_le1 _)
    rw [add_comm] at h_sub
    exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp h_sub
  have hI_real_ge : (1 : ℝ) / 2 ≤ (μ I_set).toReal := by
    have h1 : ((1 : ℝ≥0∞) / 2).toReal = 1 / 2 := by norm_num
    exact h1 ▸ ENNReal.toReal_mono (measure_ne_top _ _) hI_ge
  rw [← integral_connMeasure hg hg_meas (fun x ↦ K c x * K x c₁)]
  have h_nn : 0 ≤ᵐ[μ] fun x ↦ K c x * K x c₁ :=
    (ae_connDomain_connMeasure hg hg_meas).mono fun x hx ↦
      mul_nonneg (le_of_lt (hK_pos c hc.1.1 x hx)) (le_of_lt (hK_pos x hx c₁ hc₁.1.1))
  have h_int_K2 : Integrable (fun x ↦ K c x * K x c₁) μ := by
    have h_meas2 : Measurable (fun x ↦ K c x * K x c₁) :=
      (hK_meas.comp (measurable_const.prodMk measurable_id)).mul
        (hK_meas.comp (measurable_id.prodMk measurable_const))
    refine (integrable_const (B * B)).mono' h_meas2.aestronglyMeasurable ?_
    filter_upwards [ae_connDomain_connMeasure hg hg_meas] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt (hK_pos c hc.1.1 x hx))
      (le_of_lt (hK_pos x hx c₁ hc₁.1.1)))]
    exact mul_le_mul (hK_bdd c hc.1.1 x hx) (hK_bdd x hx c₁ hc₁.1.1)
      (le_of_lt (hK_pos x hx c₁ hc₁.1.1)) (le_of_lt hB_pos)
  calc (1 / 2) * ((1 : ℝ) / (N + 1)) ^ 2
      ≤ ((1 : ℝ) / (N + 1)) ^ 2 * (μ I_set).toReal := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hI_real_ge (by positivity)
    _ = ∫ _ in I_set, ((1 : ℝ) / (N + 1)) ^ 2 ∂μ := by
        rw [setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in I_set, K c x * K x c₁ ∂μ := by
        refine setIntegral_mono_on (integrable_const _).integrableOn h_int_K2.integrableOn
          hI_meas fun x hx ↦ ?_
        rw [sq]
        exact mul_le_mul hx.1.2 hx.2.2 (by positivity) (le_of_lt (hK_pos c hc.1.1 x hx.1.1.2))
    _ ≤ ∫ x, K c x * K x c₁ ∂μ := setIntegral_le_integral h_int_K2 h_nn

private lemma exists_reg_eigenpair {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) {K : ℝ → ℝ → ℝ} {B ε : ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_pos : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 < K c c₁)
    (hK_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, K c c₁ ≤ B)
    (hε : 0 < ε) :
    ∃ (δ : ℝ) (f : Lp ℝ 2 (connMeasure g)),
      ε ≤ δ ∧ δ ≤ B + ε ∧ (0 ≤ᵐ[connMeasure g] (f : ℝ → ℝ)) ∧
      (∫ c, (f : ℝ → ℝ) c ∂connMeasure g = 1) ∧
      (∀ᵐ c ∂connMeasure g,
        integralOpFun (fun x y ↦ K x y + ε) g (f : ℝ → ℝ) c = δ * (f : ℝ → ℝ) c) := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  let Kε : ℝ → ℝ → ℝ := fun c c₁ ↦ K c c₁ + ε
  have hKε_meas : Measurable (Function.uncurry Kε) := hK_meas.add measurable_const
  have hKε_flip_meas : Measurable (Function.uncurry (flip Kε)) :=
    (hK_meas.comp measurable_swap).add measurable_const
  have hKε_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |Kε c c₁| ≤ B + ε := fun c hc c₁ hc₁ ↦ by
    dsimp only [Kε]
    rw [abs_of_pos (by linarith [hK_pos c hc c₁ hc₁])]
    linarith [hK_bdd c hc c₁ hc₁]
  have hKε_flip_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |flip Kε c c₁| ≤ B + ε :=
    fun c hc c₁ hc₁ ↦ hKε_bdd c₁ hc₁ c hc
  let H := Lp ℝ 2 (connMeasure g)
  let oneH : H := oneLp g
  let fwdLp : H → H := fwdOpLp hg hg_meas hKε_meas hKε_bdd
  let adjLp : H → H := fwdOpLp hg hg_meas hKε_flip_meas hKε_flip_bdd
  let regMap : WeakDual ℝ H → WeakDual ℝ H := fun ℓ ↦
    StrongDual.toWeakDual (toWD g ((ℓ (adjLp oneH))⁻¹ • fwdLp (fromWD g ℓ)))
  have h_eval_reg : ∀ (ℓ : WeakDual ℝ H) (ψ : H),
      regMap ℓ ψ = (ℓ (adjLp ψ)) / (ℓ (adjLp oneH)) := by
    intro ℓ ψ
    rw [weakDual_toWeakDual_apply, inner_smul_right,
      inner_fwdLp_eq_weakDual_adjLp hg hg_meas hKε_meas hKε_bdd ℓ ψ, div_eq_inv_mul]
  let R : ℝ := (B + ε) / ε
  have hB_pos : 0 < B := lt_of_lt_of_le (hK_pos 1 zero_lt_one 1 zero_lt_one)
    (hK_bdd 1 zero_lt_one 1 zero_lt_one)
  have hR_ge : 1 ≤ R := (one_le_div hε).mpr (by linarith)
  have h_pt_bounds : ∀ ℓ ∈ weakPosDensitySet g R, ∀ c ∈ connDomain,
      ε ≤ integralOpFun Kε g (fromWD g ℓ : ℝ → ℝ) c ∧
      integralOpFun Kε g (fromWD g ℓ : ℝ → ℝ) c ≤ B + ε := by
    intro ℓ hℓ c hc
    set f : H := fromWD g ℓ
    have hf_int : Integrable (f : ℝ → ℝ) (connMeasure g) := integrable_of_memLp2 hg f
    have h_int_K := integrable_kernel_mul hg hg_meas hKε_meas hKε_bdd
      (Lp.stronglyMeasurable f).measurable hf_int hc
    constructor
    · calc ε = ∫ c₁, ε * (f : ℝ → ℝ) c₁ ∂connMeasure g := by
            rw [integral_const_mul, hℓ.2.2, mul_one]
        _ ≤ integralOpFun Kε g (f : ℝ → ℝ) c := by
            refine integral_mono_ae (hf_int.const_mul ε) h_int_K ?_
            filter_upwards [ae_connDomain_connMeasure hg hg_meas, hℓ.2.1] with c₁ hc₁ hf1
            exact mul_le_mul_of_nonneg_right (by linarith [hK_pos c hc c₁ hc₁]) hf1
    · calc integralOpFun Kε g (f : ℝ → ℝ) c
          ≤ ∫ c₁, (B + ε) * (f : ℝ → ℝ) c₁ ∂connMeasure g := by
            refine integral_mono_ae h_int_K (hf_int.const_mul (B + ε)) ?_
            filter_upwards [ae_connDomain_connMeasure hg hg_meas, hℓ.2.1] with c₁ hc₁ hf1
            exact mul_le_mul_of_nonneg_right (by linarith [hK_bdd c hc c₁ hc₁]) hf1
        _ = B + ε := by rw [integral_const_mul, hℓ.2.2, mul_one]
  have h_denom_bounds : ∀ ℓ ∈ weakPosDensitySet g R,
      ε ≤ ℓ (adjLp oneH) ∧ ℓ (adjLp oneH) ≤ B + ε := by
    intro ℓ hℓ
    set f : H := fromWD g ℓ
    have h_eq : ℓ (adjLp oneH) = ∫ c, integralOpFun Kε g (f : ℝ → ℝ) c ∂connMeasure g := by
      rw [← inner_fwdLp_eq_weakDual_adjLp hg hg_meas hKε_meas hKε_bdd ℓ oneH, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [oneLp_coeFn g, fwdOpLp_coeFn hg hg_meas hKε_meas hKε_bdd f] with c hc1 hc2
      rw [hc1, hc2, Real.inner_apply, one_mul]
    have h_int_fwd := (memLp2_integralOpFun hg hg_meas hKε_meas hKε_bdd
      (Lp.stronglyMeasurable f).measurable (integrable_of_memLp2 hg f)).integrable one_le_two
    rw [h_eq]
    refine ⟨?_, ?_⟩
    · have h1 := integral_mono_ae (integrable_const ε) h_int_fwd
        ((ae_connDomain_connMeasure hg hg_meas).mono fun c hc ↦ (h_pt_bounds ℓ hℓ c hc).1)
      simpa [integral_const, probReal_univ] using h1
    · have h2 := integral_mono_ae h_int_fwd (integrable_const (B + ε))
        ((ae_connDomain_connMeasure hg hg_meas).mono fun c hc ↦ (h_pt_bounds ℓ hℓ c hc).2)
      simpa [integral_const, probReal_univ] using h2
  have h_maps : MapsTo regMap (weakPosDensitySet g R) (weakPosDensitySet g R) := by
    intro ℓ hℓ
    obtain ⟨hd_lo, _⟩ := h_denom_bounds ℓ hℓ
    have hd_pos : 0 < ℓ (adjLp oneH) := lt_of_lt_of_le hε hd_lo
    set f : H := fromWD g ℓ
    set d : ℝ := ℓ (adjLp oneH)
    set f' : H := d⁻¹ • fwdLp f
    have hf'_ae : (f' : ℝ → ℝ) =ᵐ[connMeasure g]
        fun c ↦ d⁻¹ * integralOpFun Kε g (f : ℝ → ℝ) c := by
      filter_upwards [Lp.coeFn_smul d⁻¹ (fwdLp f),
        fwdOpLp_coeFn hg hg_meas hKε_meas hKε_bdd f] with c hc1 hc2
      rw [hc1, Pi.smul_apply, smul_eq_mul, hc2]
    have hf'_bdd : ∀ᵐ c ∂connMeasure g, 0 ≤ (f' : ℝ → ℝ) c ∧ (f' : ℝ → ℝ) c ≤ R := by
      filter_upwards [hf'_ae, ae_connDomain_connMeasure hg hg_meas] with c hfc hc
      obtain ⟨h_fwd_lo, h_fwd_hi⟩ := h_pt_bounds ℓ hℓ c hc
      rw [hfc, inv_mul_eq_div]
      exact ⟨div_nonneg (by linarith) (le_of_lt hd_pos),
        div_le_div₀ (by positivity) h_fwd_hi hε hd_lo⟩
    refine ⟨norm_toWeakDual_le_of_ae_bounds hg (zero_le_one.trans hR_ge)
        (hf'_bdd.mono fun _ h ↦ h.1) (hf'_bdd.mono fun _ h ↦ h.2),
      by rw [fromWD_toWeakDual]; exact hf'_bdd.mono fun _ h ↦ h.1, ?_⟩
    rw [fromWD_toWeakDual, ← inner_one_eq_integral, ← weakDual_toWeakDual_apply]
    change regMap ℓ oneH = 1
    rw [h_eval_reg ℓ oneH, div_self (ne_of_gt hd_pos)]
  have h_cont : ContinuousOn regMap (weakPosDensitySet g R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine WeakDual.continuous_of_continuous_eval_re fun ψ ↦ ?_
    have h_eq : (fun x : weakPosDensitySet g R ↦
        RCLike.re (((weakPosDensitySet g R).domRestrict regMap x) ψ)) =
        fun x : weakPosDensitySet g R ↦ (x.1 (adjLp ψ)) / (x.1 (adjLp oneH)) := by
      ext x; simp [h_eval_reg x.1 ψ]
    rw [h_eq]
    exact Continuous.div ((WeakDual.eval_continuous (adjLp ψ)).comp continuous_subtype_val)
      ((WeakDual.eval_continuous (adjLp oneH)).comp continuous_subtype_val)
      fun x ↦ ne_of_gt (lt_of_lt_of_le hε (h_denom_bounds x.1 x.2).1)
  have : LocallyConvexSpace ℝ (WeakDual ℝ H) := (WeakDual.withSeminorms ℝ H).toLocallyConvexSpace
  obtain ⟨ℓ_star, hℓ_star_mem, hℓ_star_fix⟩ := exists_isFixedPt_of_locallyConvexSpace
    (nonempty_weakPosDensitySet hg hR_ge) (isCompact_weakPosDensitySet hg R)
    (convex_weakPosDensitySet hg R) h_cont h_maps
  obtain ⟨hd_lo, hd_hi⟩ := h_denom_bounds ℓ_star hℓ_star_mem
  have hd_pos : 0 < ℓ_star (adjLp oneH) := lt_of_lt_of_le hε hd_lo
  set δ : ℝ := ℓ_star (adjLp oneH)
  set f_star : H := fromWD g ℓ_star
  refine ⟨δ, f_star, hd_lo, hd_hi, hℓ_star_mem.2.1, hℓ_star_mem.2.2, ?_⟩
  have hf_eq : f_star = δ⁻¹ • fwdLp f_star := by
    have h1 : fromWD g (regMap ℓ_star) = fromWD g ℓ_star := congrArg (fromWD g) hℓ_star_fix
    rw [fromWD_toWeakDual] at h1; exact h1.symm
  filter_upwards [Lp.coeFn_smul δ⁻¹ (fwdLp f_star),
    fwdOpLp_coeFn hg hg_meas hKε_meas hKε_bdd f_star] with c hc1 hc2
  have hfc : (f_star : ℝ → ℝ) c = (δ⁻¹ • fwdLp f_star : H) c := by rw [← hf_eq]
  rw [hfc, hc1, Pi.smul_apply, smul_eq_mul, hc2]
  dsimp only [Kε]
  field_simp [ne_of_gt hd_pos]

/-- Krein-Rutman / Jentzsch existence theorem for a strictly positive eigenvalue $\delta > 0$
and an a.e. strictly positive eigenfunction $k$ of a bounded strictly positive integral operator
$(T_K f)(c) = \int_{\mathbb{R}_+} K(c, c_\ast) f(c_\ast) g(c_\ast)\,\mathrm{d}c_\ast$ on
$L^2(\mathbb{R}_+, \mu)$. -/
theorem exists_pos_eigenfunction_integralOp
    {g : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {B : ℝ}
    (hg : IsConnectivityDensity g) (hg_meas : Measurable g)
    (hK_meas : Measurable (Function.uncurry K))
    (hK_pos : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 < K c c₁)
    (hK_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, K c c₁ ≤ B) :
    ∃ (δ : ℝ) (k : ℝ → ℝ),
      0 < δ ∧ Measurable k ∧ (∀ᵐ c ∂connMeasure g, 0 < k c) ∧
      (∫ c in connDomain, k c * g c = 1) ∧
      (∀ᵐ c ∂connMeasure g,
        (∫ c₁ in connDomain, K c c₁ * k c₁ * g c₁) = δ * k c) := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  have hB_pos : 0 < B := lt_of_lt_of_le (hK_pos 1 zero_lt_one 1 zero_lt_one)
    (hK_bdd 1 zero_lt_one 1 zero_lt_one)
  have hK_abs_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |K c c₁| ≤ B := fun c hc c₁ hc₁ ↦ by
    rw [abs_of_pos (hK_pos c hc c₁ hc₁)]; exact hK_bdd c hc c₁ hc₁
  have hK_flip_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |flip K c c₁| ≤ B :=
    fun c hc c₁ hc₁ ↦ hK_abs_bdd c₁ hc₁ c hc
  obtain ⟨S, α₀, hS_meas, _, hS_pos, hα₀_pos, hK2_lb⟩ :=
    exists_sq_kernel_rect_lower_bound hg hg_meas hK_meas hK_pos hK_bdd
  let δ_lb : ℝ := Real.sqrt (α₀ * (connMeasure g S).toReal)
  have hδ_lb_pos : 0 < δ_lb := Real.sqrt_pos.mpr (mul_pos hα₀_pos hS_pos)
  let R₀ : ℝ := (B + 1) / δ_lb
  have h_unif_lb : ∀ {ε : ℝ} (_ : 0 < ε) (_ : ε ≤ 1) {δ : ℝ} {f : Lp ℝ 2 (connMeasure g)},
      ε ≤ δ → (0 ≤ᵐ[connMeasure g] (f : ℝ → ℝ)) → (∫ c, (f : ℝ → ℝ) c ∂connMeasure g = 1) →
      (∀ᵐ c ∂connMeasure g,
        integralOpFun (fun x y ↦ K x y + ε) g (f : ℝ → ℝ) c = δ * (f : ℝ → ℝ) c) →
      δ_lb ≤ δ ∧ (∀ᵐ c ∂connMeasure g, (f : ℝ → ℝ) c ≤ R₀) := by
    intro ε hε hε1 δ f hδ_ge hf_nn hf_int1 hf_eig
    have hδ_pos : 0 < δ := lt_of_lt_of_le hε hδ_ge
    have hf_int : Integrable (f : ℝ → ℝ) (connMeasure g) := integrable_of_memLp2 hg f
    have hf_meas : Measurable (f : ℝ → ℝ) := (Lp.stronglyMeasurable f).measurable
    have hKε_meas : Measurable (Function.uncurry (fun x y ↦ K x y + ε)) :=
      hK_meas.add measurable_const
    have hKε_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |K c c₁ + ε| ≤ B + 1 :=
      fun c hc c₁ hc₁ ↦ by
        rw [abs_of_pos (by linarith [hK_pos c hc c₁ hc₁])]; linarith [hK_bdd c hc c₁ hc₁]
    have hf_pos_ae : ∀ᵐ c ∂connMeasure g, 0 < (f : ℝ → ℝ) c := by
      filter_upwards [hf_eig, ae_connDomain_connMeasure hg hg_meas] with c hc_eig hc
      have h_int_ge : ε ≤ integralOpFun (fun x y ↦ K x y + ε) g (f : ℝ → ℝ) c := by
        calc ε = ∫ c₁, ε * (f : ℝ → ℝ) c₁ ∂connMeasure g := by
              rw [integral_const_mul, hf_int1, mul_one]
          _ ≤ integralOpFun (fun x y ↦ K x y + ε) g (f : ℝ → ℝ) c := by
              refine integral_mono_ae (hf_int.const_mul ε)
                (integrable_kernel_mul hg hg_meas hKε_meas hKε_bdd hf_meas hf_int hc) ?_
              filter_upwards [ae_connDomain_connMeasure hg hg_meas, hf_nn] with c₁ hc₁ hf1
              exact mul_le_mul_of_nonneg_right (by linarith [hK_pos c hc c₁ hc₁]) hf1
      exact (mul_pos_iff_of_pos_left hδ_pos).mp (by linarith)
    have hS_ne : ((connMeasure g).restrict S) univ ≠ 0 := by
      rw [Measure.restrict_apply_univ]; exact fun h0 ↦ ne_of_gt hS_pos (by simp [h0])
    have hIS_pos : 0 < ∫ c in S, (f : ℝ → ℝ) c ∂connMeasure g :=
      integral_pos_of_ae_pos hS_ne (ae_restrict_of_ae hf_pos_ae) hf_int.integrableOn
    have h_step2_ae : ∀ᵐ c ∂connMeasure g, c ∈ S →
        α₀ * (∫ x in S, (f : ℝ → ℝ) x ∂connMeasure g) ≤ δ ^ 2 * (f : ℝ → ℝ) c := by
      filter_upwards [hf_eig, ae_connDomain_connMeasure hg hg_meas] with c hc_eig hc hcS
      have h_Kε_ge : ∀ x ∈ connDomain, integralOpFun K g (f : ℝ → ℝ) x ≤
          integralOpFun (fun u v ↦ K u v + ε) g (f : ℝ → ℝ) x := fun x hx ↦
        integralOpFun_mono_kernel hg hg_meas hK_meas hK_abs_bdd hKε_meas hKε_bdd
          hf_meas hf_int hf_nn hx fun _ _ ↦ by linarith
      have hKc_meas : Measurable (K c) := hK_meas.comp (measurable_const.prodMk measurable_id)
      have hKc_int : Integrable (K c) (connMeasure g) :=
        (integrable_const B).mono' hKc_meas.aestronglyMeasurable
          ((ae_connDomain_connMeasure hg hg_meas).mono fun x hx ↦ hK_abs_bdd c hc x hx)
      have h_int_adj : Integrable (fun c₁ ↦ integralOpFun (flip K) g (K c) c₁ * (f : ℝ → ℝ) c₁)
          (connMeasure g) :=
        (memLp2_integralOpFun (K := flip K) (B := B) hg hg_meas
          (hK_meas.comp measurable_swap) hK_flip_bdd hKc_meas hKc_int).integrable_mul (Lp.memLp f)
      have h_adj_nn : ∀ᵐ c₁ ∂connMeasure g,
          0 ≤ integralOpFun (flip K) g (K c) c₁ * (f : ℝ → ℝ) c₁ := by
        filter_upwards [ae_connDomain_connMeasure hg hg_meas, hf_nn] with c₁ hc₁ hf1
        refine mul_nonneg (integral_nonneg_of_ae ?_) hf1
        filter_upwards [ae_connDomain_connMeasure hg hg_meas] with x hx
        exact mul_nonneg (le_of_lt (hK_pos x hx c₁ hc₁)) (le_of_lt (hK_pos c hc x hx))
      have h_int_Kcx := integrable_kernel_mul hg hg_meas hK_meas hK_abs_bdd hf_meas hf_int hc
      calc α₀ * (∫ c₁ in S, (f : ℝ → ℝ) c₁ ∂connMeasure g)
          = ∫ c₁ in S, α₀ * (f : ℝ → ℝ) c₁ ∂connMeasure g := by rw [integral_const_mul]
        _ ≤ ∫ c₁ in S, integralOpFun (flip K) g (K c) c₁ * (f : ℝ → ℝ) c₁ ∂connMeasure g := by
            refine setIntegral_mono_ae_restrict (hf_int.integrableOn.const_mul α₀)
              h_int_adj.integrableOn ?_
            filter_upwards [ae_restrict_mem hS_meas, ae_restrict_of_ae hf_nn] with c₁ hc₁S hf1
            refine mul_le_mul_of_nonneg_right ?_ hf1
            rw [integralOpFun_eq_setIntegral hg hg_meas]
            have h_eq_fn : (fun x ↦ flip K c₁ x * K c x * g x) =
                fun x ↦ K c x * K x c₁ * g x := by ext x; dsimp [flip]; ring
            exact h_eq_fn ▸ hK2_lb c hcS c₁ hc₁S
        _ ≤ ∫ c₁, integralOpFun (flip K) g (K c) c₁ * (f : ℝ → ℝ) c₁ ∂connMeasure g :=
            setIntegral_le_integral h_int_adj h_adj_nn
        _ = ∫ x, K c x * integralOpFun K g (f : ℝ → ℝ) x ∂connMeasure g :=
            (fubini_integralOpFun hg hg_meas hK_meas hK_abs_bdd
              hKc_meas hf_meas hKc_int hf_int).symm
        _ ≤ ∫ x, K c x * (δ * (f : ℝ → ℝ) x) ∂connMeasure g := by
            refine integral_mono_ae
              (integrable_mul_integralOpFun hg hg_meas hK_meas hK_abs_bdd
                hKc_meas hf_meas hKc_int hf_int)
              ((h_int_Kcx.const_mul δ).congr (Filter.Eventually.of_forall fun x ↦ by ring)) ?_
            filter_upwards [ae_connDomain_connMeasure hg hg_meas, hf_eig] with x hx hx_eig
            exact mul_le_mul_of_nonneg_left (hx_eig ▸ h_Kε_ge x hx) (le_of_lt (hK_pos c hc x hx))
        _ = δ * ∫ x, K c x * (f : ℝ → ℝ) x ∂connMeasure g := by
            have h_eq : (fun x ↦ K c x * (δ * (f : ℝ → ℝ) x)) =
                fun x ↦ δ * (K c x * (f : ℝ → ℝ) x) := by ext x; ring
            rw [h_eq, integral_const_mul]
        _ ≤ δ * integralOpFun (fun u v ↦ K u v + ε) g (f : ℝ → ℝ) c :=
            mul_le_mul_of_nonneg_left (h_Kε_ge c hc) (le_of_lt hδ_pos)
        _ = δ ^ 2 * (f : ℝ → ℝ) c := by rw [hc_eig]; ring
    have h_int_S_ineq :
        α₀ * (∫ x in S, (f : ℝ → ℝ) x ∂connMeasure g) * (connMeasure g S).toReal ≤
          δ ^ 2 * (∫ c in S, (f : ℝ → ℝ) c ∂connMeasure g) := by
      calc α₀ * (∫ x in S, (f : ℝ → ℝ) x ∂connMeasure g) * (connMeasure g S).toReal
          = ∫ _ in S, α₀ * (∫ x in S, (f : ℝ → ℝ) x ∂connMeasure g) ∂connMeasure g := by
              rw [setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]
        _ ≤ ∫ c in S, δ ^ 2 * (f : ℝ → ℝ) c ∂connMeasure g := by
              refine setIntegral_mono_ae_restrict (integrable_const _).integrableOn
                (hf_int.integrableOn.const_mul (δ ^ 2)) ?_
              filter_upwards [ae_restrict_of_ae h_step2_ae, ae_restrict_mem hS_meas] with c hc hcS
              exact hc hcS
        _ = δ ^ 2 * (∫ c in S, (f : ℝ → ℝ) c ∂connMeasure g) := integral_const_mul _ _
    have hδ_lb_le : δ_lb ≤ δ := by
      rw [← Real.sqrt_sq (le_of_lt hδ_pos)]
      exact Real.sqrt_le_sqrt (le_of_mul_le_mul_right (by linarith) hIS_pos)
    refine ⟨hδ_lb_le, ?_⟩
    filter_upwards [hf_eig, ae_connDomain_connMeasure hg hg_meas, hf_nn] with c hc_eig hc hf_c
    have h_fwd_le : integralOpFun (fun x y ↦ K x y + ε) g (f : ℝ → ℝ) c ≤ B + 1 := by
      calc integralOpFun (fun x y ↦ K x y + ε) g (f : ℝ → ℝ) c
          ≤ ∫ c₁, (B + 1) * (f : ℝ → ℝ) c₁ ∂connMeasure g := by
            refine integral_mono_ae
              (integrable_kernel_mul hg hg_meas hKε_meas hKε_bdd hf_meas hf_int hc)
              (hf_int.const_mul (B + 1)) ?_
            filter_upwards [ae_connDomain_connMeasure hg hg_meas, hf_nn] with c₁ hc₁ hf1
            exact mul_le_mul_of_nonneg_right (by linarith [hK_bdd c hc c₁ hc₁]) hf1
        _ = B + 1 := by rw [integral_const_mul, hf_int1, mul_one]
    exact (le_div_iff₀' hδ_lb_pos).mpr
      ((mul_le_mul_of_nonneg_right hδ_lb_le hf_c).trans (hc_eig.symm ▸ h_fwd_le))
  let ε_seq : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 1)
  have hε_pos : ∀ n, 0 < ε_seq n := fun n ↦ by dsimp [ε_seq]; positivity
  have hε_le1 : ∀ n, ε_seq n ≤ 1 := fun n ↦ div_le_one_of_le₀
    (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) (by positivity)
  choose δ_seq f_seq hδ_ge hδ_le hf_nn hf_int1 hf_eig using
    fun n ↦ exists_reg_eigenpair hg hg_meas hK_meas hK_pos hK_bdd (hε_pos n)
  let H := Lp ℝ 2 (connMeasure g)
  let ℓ_seq : ℕ → WeakDual ℝ H := fun n ↦ StrongDual.toWeakDual (toWD g (f_seq n))
  have h_seq_mem : ∀ n, (δ_seq n, ℓ_seq n) ∈ (Icc δ_lb (B + 1)) ×ˢ (weakPosDensitySet g R₀) :=
    fun n ↦ by
      obtain ⟨hδ_lb_n, hf_le_R₀⟩ := h_unif_lb (hε_pos n) (hε_le1 n) (hδ_ge n)
        (hf_nn n) (hf_int1 n) (hf_eig n)
      exact ⟨⟨hδ_lb_n, (hδ_le n).trans (by linarith [hε_le1 n])⟩,
        norm_toWeakDual_le_of_ae_bounds hg (by positivity) (hf_nn n) hf_le_R₀,
        by rw [fromWD_toWeakDual]; exact hf_nn n, by rw [fromWD_toWeakDual]; exact hf_int1 n⟩
  have h_prod_cpt : IsCompact ((Icc δ_lb (B + 1)) ×ˢ (weakPosDensitySet g R₀)) :=
    isCompact_Icc.prod (isCompact_weakPosDensitySet hg R₀)
  have h_tendsto_prin :
      Filter.map (fun n ↦ (δ_seq n, ℓ_seq n)) Filter.atTop ≤
        𝓟 ((Icc δ_lb (B + 1)) ×ˢ (weakPosDensitySet g R₀)) :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall h_seq_mem)
  obtain ⟨⟨δ_star, ℓ_star⟩, h_mem_star, h_clust⟩ :=
    h_prod_cpt.exists_clusterPt h_tendsto_prin
  have hδ_star_pos : 0 < δ_star := lt_of_lt_of_le hδ_lb_pos h_mem_star.1.1
  set f_star : H := fromWD g ℓ_star
  let adj0 : H → H :=
    fwdOpLp (K := flip K) (B := B) hg hg_meas (hK_meas.comp measurable_swap) hK_flip_bdd
  let fwd0 : H → H := fwdOpLp hg hg_meas hK_meas hK_abs_bdd
  have h_inner_eq : ∀ ψ : H, ⟪ψ, fwd0 f_star⟫_ℝ = ⟪ψ, δ_star • f_star⟫_ℝ := fun ψ ↦ by
    have h_lhs : ⟪ψ, fwd0 f_star⟫_ℝ = ℓ_star (adj0 ψ) :=
      inner_fwdLp_eq_weakDual_adjLp hg hg_meas hK_meas hK_abs_bdd ℓ_star ψ
    have h_rhs : ⟪ψ, δ_star • f_star⟫_ℝ = δ_star * ℓ_star ψ := by
      rw [inner_smul_right, weakDual_apply_eq_inner g ℓ_star ψ]
    let Φ_test : ℝ × WeakDual ℝ H → ℝ := fun p ↦ p.1 * p.2 ψ - p.2 (adj0 ψ)
    have hΦ_cont : Continuous Φ_test :=
      (continuous_fst.mul ((WeakDual.eval_continuous ψ).comp continuous_snd)).sub
        ((WeakDual.eval_continuous (adj0 ψ)).comp continuous_snd)
    have h_eq_n : ∀ n, Φ_test (δ_seq n, ℓ_seq n) =
        ε_seq n * ∫ c, (ψ : ℝ → ℝ) c ∂connMeasure g := fun n ↦ by
      dsimp only [Φ_test]
      have h_lhs_n : δ_seq n * ℓ_seq n ψ =
          ∫ c, (ψ : ℝ → ℝ) c * (δ_seq n * (f_seq n : ℝ → ℝ) c) ∂connMeasure g := by
        dsimp only [ℓ_seq]
        rw [weakDual_toWeakDual_apply, L2.inner_def, ← integral_const_mul]
        congr 1 with c; rw [Real.inner_apply]; ring
      have h_rhs_n : ℓ_seq n (adj0 ψ) =
          ∫ c, (ψ : ℝ → ℝ) c * integralOpFun K g (f_seq n : ℝ → ℝ) c ∂connMeasure g := by
        rw [← inner_fwdLp_eq_weakDual_adjLp hg hg_meas hK_meas hK_abs_bdd (ℓ_seq n) ψ,
          fromWD_toWeakDual, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [fwdOpLp_coeFn hg hg_meas hK_meas hK_abs_bdd (f_seq n)] with c hc
        rw [hc, Real.inner_apply]
      rw [h_lhs_n, h_rhs_n]
      have h_int_a : Integrable (fun c ↦ (ψ : ℝ → ℝ) c * (δ_seq n * (f_seq n : ℝ → ℝ) c))
          (connMeasure g) :=
        (((Lp.memLp ψ).integrable_mul (Lp.memLp (f_seq n))).const_mul (δ_seq n)).congr
          (Filter.Eventually.of_forall fun c ↦ by simp only [Pi.mul_apply]; ring)
      have h_int_b := integrable_mul_integralOpFun hg hg_meas hK_meas hK_abs_bdd
        (Lp.stronglyMeasurable ψ).measurable (Lp.stronglyMeasurable (f_seq n)).measurable
        (integrable_of_memLp2 hg ψ) (integrable_of_memLp2 hg (f_seq n))
      rw [← integral_sub h_int_a h_int_b, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hf_eig n, ae_connDomain_connMeasure hg hg_meas] with c hc_eig hc
      rw [← hc_eig, integralOpFun, integralOpFun]
      have h_add_fn : (fun c₁ ↦ (K c c₁ + ε_seq n) * (f_seq n : ℝ → ℝ) c₁) =
          fun c₁ ↦ K c c₁ * (f_seq n : ℝ → ℝ) c₁ + ε_seq n * (f_seq n : ℝ → ℝ) c₁ := by
        ext c₁; ring
      have h_i1 := integrable_kernel_mul hg hg_meas hK_meas hK_abs_bdd
        (Lp.stronglyMeasurable (f_seq n)).measurable (integrable_of_memLp2 hg (f_seq n)) hc
      rw [h_add_fn, integral_add h_i1 ((integrable_of_memLp2 hg (f_seq n)).const_mul _),
        integral_const_mul, hf_int1 n, mul_one]
      ring
    have h_tendsto_0 : Tendsto (fun n ↦ Φ_test (δ_seq n, ℓ_seq n)) atTop (𝓝 0) := by
      simp_rw [h_eq_n]
      simpa [ε_seq, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
        (∫ c, (ψ : ℝ → ℝ) c ∂connMeasure g)
    have h_tendsto_map : Tendsto Φ_test (map (fun n ↦ (δ_seq n, ℓ_seq n)) atTop) (𝓝 0) :=
      (tendsto_map'_iff (f := Φ_test)).mpr h_tendsto_0
    let ℱ := 𝓝 (δ_star, ℓ_star) ⊓ map (fun n ↦ (δ_seq n, ℓ_seq n)) atTop
    have : NeBot ℱ := h_clust
    have hΦ0 : Φ_test (δ_star, ℓ_star) = 0 := tendsto_nhds_unique
      ((hΦ_cont.tendsto _).mono_left inf_le_left) (h_tendsto_map.mono_left inf_le_right)
    dsimp only [Φ_test] at hΦ0
    rw [h_lhs, h_rhs]; linarith
  have h_lp_eq : fwd0 f_star = δ_star • f_star := ext_inner_left ℝ fun ψ ↦ h_inner_eq ψ
  have h_ae_eig : ∀ᵐ c ∂connMeasure g,
      integralOpFun K g (f_star : ℝ → ℝ) c = δ_star * (f_star : ℝ → ℝ) c := by
    filter_upwards [fwdOpLp_coeFn hg hg_meas hK_meas hK_abs_bdd f_star,
      Lp.coeFn_smul δ_star f_star] with c hc1 hc2
    have hfc : (fwd0 f_star : ℝ → ℝ) c = (δ_star • f_star : H) c := by rw [h_lp_eq]
    rw [← hc1, hfc, hc2, Pi.smul_apply, smul_eq_mul]
  let k : ℝ → ℝ := fun c ↦ δ_star⁻¹ * integralOpFun K g (f_star : ℝ → ℝ) c
  have hk_ae_eq : k =ᵐ[connMeasure g] (f_star : ℝ → ℝ) := by
    filter_upwards [h_ae_eig] with c hc
    dsimp only [k]; rw [hc, inv_mul_cancel_left₀ (ne_of_gt hδ_star_pos)]
  refine ⟨δ_star, k, hδ_star_pos,
    (measurable_integralOpFun hg hK_meas (Lp.stronglyMeasurable f_star).measurable).const_mul _,
    ?_, ?_, ?_⟩
  · filter_upwards [ae_connDomain_connMeasure hg hg_meas] with c hc
    exact mul_pos (inv_pos.mpr hδ_star_pos)
      (integral_mul_pos_of_nonneg_ae_integral_one hg hg_meas (hK_pos c hc)
        h_mem_star.2.2.1 h_mem_star.2.2.2
        (integrable_kernel_mul hg hg_meas hK_meas hK_abs_bdd
          (Lp.stronglyMeasurable f_star).measurable (integrable_of_memLp2 hg f_star) hc))
  · rw [← integral_connMeasure hg hg_meas, integral_congr_ae hk_ae_eq]
    exact h_mem_star.2.2.2
  · filter_upwards [ae_connDomain_connMeasure hg hg_meas] with c _
    rw [← integralOpFun_eq_setIntegral hg hg_meas,
      show integralOpFun K g k c = integralOpFun K g (f_star : ℝ → ℝ) c from
        integral_congr_ae (hk_ae_eq.mono fun _ h ↦ by dsimp only; rw [h])]
    dsimp only [k]; rw [mul_inv_cancel_left₀ (ne_of_gt hδ_star_pos)]

/-! ### 3. Adjoint Comparison and Coupled Eigenvalue Theorem -/

lemma eigenvalue_le_mul_of_kernel_le_mul {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) {K K' : ℝ → ℝ → ℝ} {B B' δ₁ δ₂ α : ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_pos : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 < K c c₁)
    (hK_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, K c c₁ ≤ B)
    (hK'_meas : Measurable (Function.uncurry K'))
    (hK'_pos : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 < K' c c₁)
    (hK'_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, K' c c₁ ≤ B')
    {k₁ k₂ : ℝ → ℝ} (hk₁_meas : Measurable k₁) (hk₂_meas : Measurable k₂)
    (hk₁_pos : ∀ᵐ c ∂connMeasure g, 0 < k₁ c) (hk₂_pos : ∀ᵐ c ∂connMeasure g, 0 < k₂ c)
    (hk₁_int1 : ∫ c in connDomain, k₁ c * g c = 1)
    (hk₂_int1 : ∫ c in connDomain, k₂ c * g c = 1)
    (hk₁_eig : ∀ᵐ c ∂connMeasure g, (∫ c₁ in connDomain, K c c₁ * k₁ c₁ * g c₁) = δ₁ * k₁ c)
    (hk₂_eig : ∀ᵐ c ∂connMeasure g, (∫ c₁ in connDomain, K' c c₁ * k₂ c₁ * g c₁) = δ₂ * k₂ c)
    (hα : 0 ≤ α)
    (h_le : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, K c c₁ ≤ α * K' c c₁) :
    δ₁ ≤ α * δ₂ := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  have hK_abs_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |K c c₁| ≤ B := fun c hc c₁ hc₁ ↦
    (abs_of_pos (hK_pos c hc c₁ hc₁)).symm ▸ hK_bdd c hc c₁ hc₁
  have hK'_abs_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |K' c c₁| ≤ B' := fun c hc c₁ hc₁ ↦
    (abs_of_pos (hK'_pos c hc c₁ hc₁)).symm ▸ hK'_bdd c hc c₁ hc₁
  obtain ⟨δ_adj, ψ, hδ_adj_pos, hψ_meas, hψ_pos, hψ_int1, hψ_eig⟩ :=
    exists_pos_eigenfunction_integralOp (K := flip K) hg hg_meas
      (hK_meas.comp measurable_swap) (fun c hc c₁ hc₁ ↦ hK_pos c₁ hc₁ c hc)
      (fun c hc c₁ hc₁ ↦ hK_bdd c₁ hc₁ c hc)
  have hk₁_int := integrable_of_integral_eq_one
    (by rw [integral_connMeasure hg hg_meas]; exact hk₁_int1)
  have hk₂_int := integrable_of_integral_eq_one
    (by rw [integral_connMeasure hg hg_meas]; exact hk₂_int1)
  have hψ_int := integrable_of_integral_eq_one
    (by rw [integral_connMeasure hg hg_meas]; exact hψ_int1)
  have hψ_nn : 0 ≤ᵐ[connMeasure g] ψ := hψ_pos.mono fun _ h ↦ le_of_lt h
  have hψ_bdd : ∀ᵐ c ∂connMeasure g, |ψ c| ≤ B / δ_adj := by
    filter_upwards [hψ_eig, hψ_pos, ae_connDomain_connMeasure hg hg_meas] with c hce hpc hc
    have h1 : integralOpFun (flip K) g ψ c = δ_adj * ψ c :=
      (integralOpFun_eq_setIntegral hg hg_meas _ _ _).trans hce
    have h2 : |integralOpFun (flip K) g ψ c| ≤ B := by
      have h := integralOpFun_abs_le hg hg_meas (fun u hu v hv ↦ hK_abs_bdd v hv u hu) hψ_int hc
      have habs : (∫ c₁, |ψ c₁| ∂connMeasure g) = 1 := by
        rw [integral_congr_ae (hψ_nn.mono fun _ h ↦ abs_of_nonneg h),
          integral_connMeasure hg hg_meas]
        exact hψ_int1
      rwa [habs, mul_one] at h
    rw [h1, abs_mul, abs_of_pos hδ_adj_pos] at h2
    exact (le_div_iff₀' hδ_adj_pos).mpr ((abs_of_pos hpc).symm ▸ h2)
  have h_pair1_pos : 0 < ∫ c, ψ c * k₁ c ∂connMeasure g := by
    refine integral_pos_of_ae_pos (by simp) (hψ_pos.mp (hk₁_pos.mono fun _ h2 h1 ↦ mul_pos h1 h2))
      ((hk₁_int.norm.const_mul (B / δ_adj)).mono' (hψ_meas.mul hk₁_meas).aestronglyMeasurable ?_)
    filter_upwards [hψ_bdd] with c hc
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg (k₁ c))
  have h_pair2_pos : 0 < ∫ c, ψ c * k₂ c ∂connMeasure g := by
    refine integral_pos_of_ae_pos (by simp) (hψ_pos.mp (hk₂_pos.mono fun _ h2 h1 ↦ mul_pos h1 h2))
      ((hk₂_int.norm.const_mul (B / δ_adj)).mono' (hψ_meas.mul hk₂_meas).aestronglyMeasurable ?_)
    filter_upwards [hψ_bdd] with c hc
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg (k₂ c))
  have hδ_eq : δ₁ = δ_adj := by
    refine mul_right_cancel₀ (ne_of_gt h_pair1_pos) ?_
    calc δ₁ * ∫ c, ψ c * k₁ c ∂connMeasure g
        = ∫ c, ψ c * (δ₁ * k₁ c) ∂connMeasure g := by
            rw [← integral_const_mul]; congr 1 with c; ring
      _ = ∫ c, ψ c * integralOpFun K g k₁ c ∂connMeasure g :=
            integral_congr_ae (hk₁_eig.mono fun c hc ↦ by
              dsimp only; rw [integralOpFun_eq_setIntegral hg hg_meas, hc])
      _ = ∫ c₁, integralOpFun (flip K) g ψ c₁ * k₁ c₁ ∂connMeasure g :=
            fubini_integralOpFun hg hg_meas hK_meas hK_abs_bdd hψ_meas hk₁_meas hψ_int hk₁_int
      _ = δ_adj * ∫ c, ψ c * k₁ c ∂connMeasure g := by
            rw [← integral_const_mul]
            refine integral_congr_ae (hψ_eig.mono fun c₁ hc₁ ↦ ?_)
            dsimp only; rw [integralOpFun_eq_setIntegral hg hg_meas, hc₁]; ring
  have hαK'_meas : Measurable (Function.uncurry fun u v ↦ α * K' u v) :=
    measurable_const.mul hK'_meas
  have h_ineq : δ₁ * ∫ c, ψ c * k₂ c ∂connMeasure g ≤
      (α * δ₂) * ∫ c, ψ c * k₂ c ∂connMeasure g := by
    calc δ₁ * ∫ c, ψ c * k₂ c ∂connMeasure g
        = δ_adj * ∫ c, ψ c * k₂ c ∂connMeasure g := by rw [hδ_eq]
      _ = ∫ c₁, integralOpFun (flip K) g ψ c₁ * k₂ c₁ ∂connMeasure g := by
            rw [← integral_const_mul]
            refine integral_congr_ae (hψ_eig.mono fun c₁ hc₁ ↦ ?_)
            dsimp only; rw [integralOpFun_eq_setIntegral hg hg_meas, hc₁]; ring
      _ = ∫ c, ψ c * integralOpFun K g k₂ c ∂connMeasure g :=
            (fubini_integralOpFun hg hg_meas hK_meas hK_abs_bdd
              hψ_meas hk₂_meas hψ_int hk₂_int).symm
      _ ≤ ∫ c, ψ c * (α * integralOpFun K' g k₂ c) ∂connMeasure g := by
            refine integral_mono_ae
              (integrable_mul_integralOpFun hg hg_meas hK_meas hK_abs_bdd
                hψ_meas hk₂_meas hψ_int hk₂_int)
              ((integrable_mul_integralOpFun hg hg_meas hK'_meas hK'_abs_bdd
                hψ_meas hk₂_meas hψ_int hk₂_int).const_mul α |>.congr
                (Filter.Eventually.of_forall fun c ↦ by ring)) ?_
            filter_upwards [ae_connDomain_connMeasure hg hg_meas, hψ_nn] with c hc hψc
            refine mul_le_mul_of_nonneg_left ?_ hψc
            calc integralOpFun K g k₂ c
                ≤ integralOpFun (fun u v ↦ α * K' u v) g k₂ c :=
                  integralOpFun_mono_kernel hg hg_meas hK_meas hK_abs_bdd hαK'_meas
                    (fun u hu v hv ↦ by
                      rw [abs_mul, abs_of_nonneg hα]
                      exact mul_le_mul_of_nonneg_left (hK'_abs_bdd u hu v hv) hα)
                    hk₂_meas hk₂_int (hk₂_pos.mono fun _ h ↦ le_of_lt h) hc (h_le c hc)
              _ = α * integralOpFun K' g k₂ c := by
                  rw [integralOpFun, integralOpFun, ← integral_const_mul]
                  congr 1 with c₁; ring
      _ = (α * δ₂) * ∫ c, ψ c * k₂ c ∂connMeasure g := by
            rw [← integral_const_mul]
            refine integral_congr_ae (hk₂_eig.mono fun c hc ↦ ?_)
            dsimp only; rw [integralOpFun_eq_setIntegral hg hg_meas, hc]; ring
  exact le_of_mul_le_mul_right h_ineq h_pair2_pos

lemma eigenvalue_eq_of_adjoint_and_bounds {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hg_meas : Measurable g) {K : ℝ → ℝ → ℝ} {B δ r_min r_max : ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_pos : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 < K c c₁)
    (hK_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, K c c₁ ≤ B)
    {k : ℝ → ℝ} (hk_meas : Measurable k) (hk_pos : ∀ᵐ c ∂connMeasure g, 0 < k c)
    (hk_int1 : ∫ c in connDomain, k c * g c = 1)
    (hk_eig : ∀ᵐ c ∂connMeasure g, (∫ c₁ in connDomain, K c c₁ * k c₁ * g c₁) = δ * k c)
    (hr_min : ∀ c ∈ connDomain, r_min ≤ ∫ c₁ in connDomain, K c c₁ * g c₁)
    (hr_max : ∀ c ∈ connDomain, (∫ c₁ in connDomain, K c c₁ * g c₁) ≤ r_max) :
    r_min ≤ δ ∧ δ ≤ r_max := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  have hK_abs_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |K c c₁| ≤ B := fun c hc c₁ hc₁ ↦
    (abs_of_pos (hK_pos c hc c₁ hc₁)).symm ▸ hK_bdd c hc c₁ hc₁
  obtain ⟨δ_adj, ψ, hδ_adj_pos, hψ_meas, hψ_pos, hψ_int1, hψ_eig⟩ :=
    exists_pos_eigenfunction_integralOp (K := flip K) hg hg_meas
      (hK_meas.comp measurable_swap) (fun c hc c₁ hc₁ ↦ hK_pos c₁ hc₁ c hc)
      (fun c hc c₁ hc₁ ↦ hK_bdd c₁ hc₁ c hc)
  have hk_int := integrable_of_integral_eq_one
    (by rw [integral_connMeasure hg hg_meas]; exact hk_int1)
  have hψ_int := integrable_of_integral_eq_one
    (by rw [integral_connMeasure hg hg_meas]; exact hψ_int1)
  have hψ_nn : 0 ≤ᵐ[connMeasure g] ψ := hψ_pos.mono fun _ h ↦ le_of_lt h
  have hψ_bdd : ∀ᵐ c ∂connMeasure g, |ψ c| ≤ B / δ_adj := by
    filter_upwards [hψ_eig, hψ_pos, ae_connDomain_connMeasure hg hg_meas] with c hce hpc hc
    have h1 : integralOpFun (flip K) g ψ c = δ_adj * ψ c :=
      (integralOpFun_eq_setIntegral hg hg_meas _ _ _).trans hce
    have h2 : |integralOpFun (flip K) g ψ c| ≤ B := by
      have h := integralOpFun_abs_le hg hg_meas (fun u hu v hv ↦ hK_abs_bdd v hv u hu) hψ_int hc
      have habs : (∫ c₁, |ψ c₁| ∂connMeasure g) = 1 := by
        rw [integral_congr_ae (hψ_nn.mono fun _ h ↦ abs_of_nonneg h),
          integral_connMeasure hg hg_meas]
        exact hψ_int1
      rwa [habs, mul_one] at h
    rw [h1, abs_mul, abs_of_pos hδ_adj_pos] at h2
    exact (le_div_iff₀' hδ_adj_pos).mpr ((abs_of_pos hpc).symm ▸ h2)
  have h_pair_pos : 0 < ∫ c, ψ c * k c ∂connMeasure g := by
    refine integral_pos_of_ae_pos (by simp) (hψ_pos.mp (hk_pos.mono fun _ h2 h1 ↦ mul_pos h1 h2))
      ((hk_int.const_mul (B / δ_adj)).mono' (hψ_meas.mul hk_meas).aestronglyMeasurable ?_)
    filter_upwards [hψ_bdd, hk_pos] with c hc hkc
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hkc]
    exact mul_le_mul_of_nonneg_right hc (le_of_lt hkc)
  have hδ_eq : δ = δ_adj := by
    refine mul_right_cancel₀ (ne_of_gt h_pair_pos) ?_
    calc δ * ∫ c, ψ c * k c ∂connMeasure g
        = ∫ c, ψ c * (δ * k c) ∂connMeasure g := by
            rw [← integral_const_mul]; congr 1 with c; ring
      _ = ∫ c, ψ c * integralOpFun K g k c ∂connMeasure g :=
            integral_congr_ae (hk_eig.mono fun c hc ↦ by
              dsimp only; rw [integralOpFun_eq_setIntegral hg hg_meas, hc])
      _ = ∫ c₁, integralOpFun (flip K) g ψ c₁ * k c₁ ∂connMeasure g :=
            fubini_integralOpFun hg hg_meas hK_meas hK_abs_bdd hψ_meas hk_meas hψ_int hk_int
      _ = δ_adj * ∫ c, ψ c * k c ∂connMeasure g := by
            rw [← integral_const_mul]
            refine integral_congr_ae (hψ_eig.mono fun c₁ hc₁ ↦ ?_)
            dsimp only; rw [integralOpFun_eq_setIntegral hg hg_meas, hc₁]; ring
  have h1_meas : Measurable (fun _ : ℝ ↦ (1 : ℝ)) := measurable_const
  have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (connMeasure g) := integrable_const 1
  have hδ_adj_eq : δ_adj = ∫ c₁, integralOpFun K g (fun _ ↦ 1) c₁ * ψ c₁ ∂connMeasure g := by
    calc δ_adj = δ_adj * ∫ c, ψ c ∂connMeasure g := by
            rw [integral_connMeasure hg hg_meas, hψ_int1, mul_one]
      _ = ∫ c, integralOpFun (flip K) g ψ c * (1 : ℝ) ∂connMeasure g := by
            rw [← integral_const_mul]
            refine integral_congr_ae (hψ_eig.mono fun c hc ↦ ?_)
            dsimp only; rw [integralOpFun_eq_setIntegral hg hg_meas, hc]; ring
      _ = ∫ c₁, ψ c₁ * integralOpFun K g (fun _ ↦ 1) c₁ ∂connMeasure g :=
            (fubini_integralOpFun hg hg_meas hK_meas hK_abs_bdd hψ_meas h1_meas hψ_int h1_int).symm
      _ = ∫ c₁, integralOpFun K g (fun _ ↦ 1) c₁ * ψ c₁ ∂connMeasure g := by
            congr 1 with c₁; ring
  have h_prod_int : Integrable (fun c₁ ↦ integralOpFun K g (fun _ ↦ 1) c₁ * ψ c₁)
      (connMeasure g) :=
    (integrable_mul_integralOpFun hg hg_meas hK_meas hK_abs_bdd hψ_meas h1_meas hψ_int h1_int).congr
      (Filter.Eventually.of_forall fun c₁ ↦ mul_comm _ _)
  have hr_min_le : r_min ≤ δ_adj := by
    rw [hδ_adj_eq]
    calc r_min = ∫ c₁, r_min * ψ c₁ ∂connMeasure g := by
            rw [integral_const_mul, integral_connMeasure hg hg_meas, hψ_int1, mul_one]
      _ ≤ ∫ c₁, integralOpFun K g (fun _ ↦ 1) c₁ * ψ c₁ ∂connMeasure g := by
            refine integral_mono_ae (hψ_int.const_mul r_min) h_prod_int ?_
            filter_upwards [ae_connDomain_connMeasure hg hg_meas, hψ_nn] with c₁ hc₁ hψc₁
            refine mul_le_mul_of_nonneg_right ?_ hψc₁
            rw [integralOpFun_eq_setIntegral hg hg_meas]
            simpa only [mul_one] using hr_min c₁ hc₁
  have hr_max_ge : δ_adj ≤ r_max := by
    rw [hδ_adj_eq]
    calc ∫ c₁, integralOpFun K g (fun _ ↦ 1) c₁ * ψ c₁ ∂connMeasure g
        ≤ ∫ c₁, r_max * ψ c₁ ∂connMeasure g := by
            refine integral_mono_ae h_prod_int (hψ_int.const_mul r_max) ?_
            filter_upwards [ae_connDomain_connMeasure hg hg_meas, hψ_nn] with c₁ hc₁ hψc₁
            refine mul_le_mul_of_nonneg_right ?_ hψc₁
            rw [integralOpFun_eq_setIntegral hg hg_meas]
            simpa only [mul_one] using hr_max c₁ hc₁
      _ = r_max := by
            rw [integral_const_mul, integral_connMeasure hg hg_meas, hψ_int1, mul_one]
  exact ⟨hδ_eq.symm ▸ hr_min_le, hδ_eq.symm ▸ hr_max_ge⟩

end Papers.arxiv_2407_03375
