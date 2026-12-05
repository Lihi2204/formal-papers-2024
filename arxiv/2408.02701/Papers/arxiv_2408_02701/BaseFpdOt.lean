module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Boufelja Y., Anthony Quinn, Robert
   Shorten, "Randomized Transport Plans via Hierarchical Fully Probabilistic Design",
   arXiv:2408.02701 (v1), https://arxiv.org/abs/2408.02701. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02701.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.ZeroTemperature

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Base-Level FPD-OT, Feasibility, and Asymptotic Marginal Regimes

Measure-theoretic foundations of base-level Fully Probabilistic Design for Optimal Transport
(FPD-OT), Dirac product-coupling feasibility of the hierarchical marginal Kullback–Leibler ball,
and asymptotic extremal regimes of the optimal Hierarchical FPD-OT (HFPD-OT) Gibbs hyperprior
under unbounded marginal uncertainty, vanishing marginal uncertainty, and zero-temperature
conjugate ideal annealing, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_02701.isProbabilityMeasure_gibbsIdealMeasure`,
  `Papers.arxiv_2408_02701.existsUnique_isBaseFpdOtPlan`,
  `Papers.arxiv_2408_02701.gibbsIdealMeasure_klDiv_eq_entropicTransportCost_iff`,
  `Papers.arxiv_2408_02701.isBaseFpdOtPlan_gibbsIdealMeasure_iff`: base-level FPD-OT well-
  posedness and equivalence with entropic optimal transport (EOT).
* `Papers.arxiv_2408_02701.tendsto_entropicTransportCost_of_continuous`,
  `Papers.arxiv_2408_02701.isOptimalCoupling_of_tendsto_isBaseFpdOtPlan_gibbsIdealMeasure`:
  zero-temperature value and cluster-point convergence to Monge–Kantorovich optimal couplings.
* `Papers.arxiv_2408_02701.isFeasibleHyperprior_dirac_prod`,
  `Papers.arxiv_2408_02701.isStrictlyFeasibleHyperprior_dirac_prod`: feasibility and Slater
  strict feasibility of `Measure.dirac (μ₀.prod ν₀)`.
* `Papers.arxiv_2408_02701.gibbsHyperprior_zero_eq_normalizedAdaptedHyperprior`,
  `Papers.arxiv_2408_02701.eventually_isFeasibleHyperprior_normalizedAdaptedHyperprior`,
  `Papers.arxiv_2408_02701.marginalKLRiskExtended_eq_zero_iff_isCoupling`,
  `Papers.arxiv_2408_02701.tendsto_gibbsHyperprior_outside_klBall_zero`,
  `Papers.arxiv_2408_02701.tendsto_gibbsHyperprior_restrict_isCoupling`: unbounded-uncertainty
  and Laplace coupling-concentration regimes of `gibbsHyperprior`.
* `Papers.arxiv_2408_02701.conjugateIdealHyperprior`,
  `Papers.arxiv_2408_02701.adaptedHyperpriorMeasure_conjugateIdeal`,
  `Papers.arxiv_2408_02701.tendsto_conjugateIdealHyperprior_suboptimal_zero`,
  `Papers.arxiv_2408_02701.tendsto_conjugateIdealHyperprior_dirac_of_isBaseFpdOtPlan`:
  conjugate inverse-temperature ideal hyperprior and zero-temperature recovery of `δ_{π^o}`.

## Source correspondence

Read against `main.tex` (`arXiv:2408.02701v1`):
* Eqs. (3)–(5): base-level FPD-OT, EOT equivalence, and `ε → 0⁺` convergence.
* Section 3.1 (primal nonemptiness via `δ_{μ₀ ⊗ ν₀}`): `isFeasibleHyperprior_dirac_prod`,
  `isStrictlyFeasibleHyperprior_dirac_prod`.
* Remark 1 and eqs. (23)–(24): extremal marginal-uncertainty limits.
* Remark 2 and eq. (25): conjugate ideal annealing onto `δ_{π^o}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_02701

open MeasureTheory InformationTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Auxiliary Boltzmann concentration lemmas -/

private lemma boltzmannWeight_anti : Antitone boltzmannWeight := fun x y hxy ↦ by
  by_cases hy : y = ∞
  · exact hy ▸ boltzmannWeight_top.symm ▸ boltzmannWeight_nonneg x
  · have hx : x ≠ ∞ := ne_top_of_le_ne_top hy hxy
    rw [boltzmannWeight_of_ne_top hx, boltzmannWeight_of_ne_top hy]
    exact Real.exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_mono hy hxy))

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ≥0 ↦ Real.exp (-((t : ℝ) * c))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp <|
    Tendsto.atTop_mul_const hc (NNReal.tendsto_coe_atTop.mpr tendsto_id)

private def boltzmannRatio {α : Type*} [MeasurableSpace α] (μ : Measure α) (E : α → ℝ≥0∞)
    (β : ℝ≥0) (B : Set α) : ℝ≥0∞ :=
  ENNReal.ofReal ((∫ x, boltzmannWeight ((β : ℝ≥0∞) * E x) ∂μ)⁻¹ *
    ∫ x in B, boltzmannWeight ((β : ℝ≥0∞) * E x) ∂μ)

private lemma integrable_boltzmannWeight_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {E : α → ℝ≥0∞} (hE : Measurable E) (β : ℝ≥0) :
    Integrable (fun x ↦ boltzmannWeight ((β : ℝ≥0∞) * E x)) μ :=
  Integrable.of_bound
    (measurable_boltzmannWeight.comp (measurable_const.mul hE)).aestronglyMeasurable 1
    (Eventually.of_forall fun _ ↦ (Real.norm_of_nonneg (boltzmannWeight_nonneg _)).trans_le
      (boltzmannWeight_le_one _))

private lemma withDensity_boltzmann_apply {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {E : α → ℝ≥0∞} (hE : Measurable E) (β : ℝ≥0) {Z : ℝ}
    (hZ : Z = ∫ x, boltzmannWeight ((β : ℝ≥0∞) * E x) ∂μ) {B : Set α} (hB : MeasurableSet B) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (Z⁻¹ * boltzmannWeight ((β : ℝ≥0∞) * E x))) B =
      boltzmannRatio μ E β B := by
  have hint := integrable_boltzmannWeight_mul (μ := μ) hE β
  have hZ0 : 0 ≤ Z := hZ ▸ integral_nonneg fun _ ↦ boltzmannWeight_nonneg _
  rw [withDensity_apply _ hB, ← ofReal_integral_eq_lintegral_ofReal (hint.integrableOn.const_mul _)
    (Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr hZ0) (boltzmannWeight_nonneg _)),
    integral_const_mul, hZ, boltzmannRatio]

private lemma tendsto_boltzmannRatio_ge_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {E : α → ℝ≥0∞} (hE : Measurable E) {v₀ : ℝ≥0∞} (hv₀ : v₀ ≠ ∞)
    {γ : ℝ} (hγ : 0 < γ) (hnear : μ {x | E x ≤ v₀ + ENNReal.ofReal (γ / 2)} ≠ 0) :
    Tendsto (fun β : ℝ≥0 ↦ boltzmannRatio μ E β {x | v₀ + ENNReal.ofReal γ ≤ E x})
      atTop (𝓝 0) := by
  set A_in := {x | E x ≤ v₀ + ENNReal.ofReal (γ / 2)}
  set A_out := {x | v₀ + ENNReal.ofReal γ ≤ E x}
  have hm_in : MeasurableSet A_in := hE measurableSet_Iic
  have hm_out : MeasurableSet A_out := hE measurableSet_Ici
  have hmass_in : 0 < μ.real A_in := ENNReal.toReal_pos hnear (measure_ne_top μ A_in)
  have hbound (β : ℝ≥0) : boltzmannRatio μ E β A_out ≤
      ENNReal.ofReal ((μ.real Set.univ / μ.real A_in) * Real.exp (-((β : ℝ) * (γ / 2)))) := by
    have hint := integrable_boltzmannWeight_mul (μ := μ) hE β
    have hval {r : ℝ} (hr : 0 ≤ r) : boltzmannWeight ((β : ℝ≥0∞) * (v₀ + ENNReal.ofReal r)) =
        Real.exp (-((β : ℝ) * (v₀.toReal + r))) := by
      have hne : (β : ℝ≥0∞) * (v₀ + ENNReal.ofReal r) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨hv₀, ENNReal.ofReal_ne_top⟩)
      rw [boltzmannWeight_of_ne_top hne, ENNReal.toReal_mul, ENNReal.coe_toReal,
        ENNReal.toReal_add hv₀ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]
    have hZ_lower : Real.exp (-((β : ℝ) * (v₀.toReal + γ / 2))) * μ.real A_in ≤
        ∫ x, boltzmannWeight ((β : ℝ≥0∞) * E x) ∂μ := by
      calc Real.exp (-((β : ℝ) * (v₀.toReal + γ / 2))) * μ.real A_in
          = ∫ _ in A_in, Real.exp (-((β : ℝ) * (v₀.toReal + γ / 2))) ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in A_in, boltzmannWeight ((β : ℝ≥0∞) * E x) ∂μ :=
            setIntegral_mono_on (integrable_const _) hint.integrableOn hm_in fun x hx ↦ by
              have hx' : E x ≤ v₀ + ENNReal.ofReal (γ / 2) := hx
              exact hval (half_pos hγ).le ▸ boltzmannWeight_anti (by gcongr)
        _ ≤ ∫ x, boltzmannWeight ((β : ℝ≥0∞) * E x) ∂μ :=
            setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ boltzmannWeight_nonneg _)
    have hnum_upper : ∫ x in A_out, boltzmannWeight ((β : ℝ≥0∞) * E x) ∂μ ≤
        Real.exp (-((β : ℝ) * (v₀.toReal + γ))) * μ.real Set.univ := by
      calc ∫ x in A_out, boltzmannWeight ((β : ℝ≥0∞) * E x) ∂μ
          ≤ ∫ _ in A_out, Real.exp (-((β : ℝ) * (v₀.toReal + γ))) ∂μ :=
            setIntegral_mono_on hint.integrableOn (integrable_const _) hm_out fun x hx ↦ by
              have hx' : v₀ + ENNReal.ofReal γ ≤ E x := hx
              exact hval hγ.le ▸ boltzmannWeight_anti (by gcongr)
        _ = μ.real A_out * Real.exp (-((β : ℝ) * (v₀.toReal + γ))) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ Real.exp (-((β : ℝ) * (v₀.toReal + γ))) * μ.real Set.univ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left
              (ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (subset_univ _)))
              (Real.exp_pos _).le
    refine ENNReal.ofReal_le_ofReal ?_
    calc (∫ x, boltzmannWeight ((β : ℝ≥0∞) * E x) ∂μ)⁻¹ *
          ∫ x in A_out, boltzmannWeight ((β : ℝ≥0∞) * E x) ∂μ
        ≤ (Real.exp (-((β : ℝ) * (v₀.toReal + γ / 2))) * μ.real A_in)⁻¹ *
            (Real.exp (-((β : ℝ) * (v₀.toReal + γ))) * μ.real Set.univ) :=
          mul_le_mul (inv_anti₀ (mul_pos (Real.exp_pos _) hmass_in) hZ_lower) hnum_upper
            (setIntegral_nonneg hm_out fun _ _ ↦ boltzmannWeight_nonneg _)
            (inv_nonneg.mpr (mul_pos (Real.exp_pos _) hmass_in).le)
      _ = (μ.real Set.univ / μ.real A_in) * (Real.exp (-((β : ℝ) * (v₀.toReal + γ))) /
            Real.exp (-((β : ℝ) * (v₀.toReal + γ / 2)))) := by
          field_simp [hmass_in.ne', (Real.exp_pos (-((β : ℝ) * (v₀.toReal + γ / 2)))).ne']
      _ = (μ.real Set.univ / μ.real A_in) * Real.exp (-((β : ℝ) * (γ / 2))) := by
          rw [← Real.exp_sub]; congr 2; ring
  have hlim : Tendsto (fun β : ℝ≥0 ↦ ENNReal.ofReal
      ((μ.real Set.univ / μ.real A_in) * Real.exp (-((β : ℝ) * (γ / 2))))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal <| by
      simpa only [mul_zero] using
        (tendsto_exp_neg_mul_atTop (half_pos hγ)).const_mul (μ.real Set.univ / μ.real A_in)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hbound

private lemma tendsto_boltzmannRatio_groundSet {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {E : α → ℝ≥0∞} (hE : Measurable E) {v₀ : ℝ≥0∞} (hv₀ : v₀ ≠ ∞)
    {S₀ : Set α} (hS₀ : MeasurableSet S₀)
    (hground : ∀ᵐ x ∂μ, (x ∈ S₀ → E x = v₀) ∧ (x ∉ S₀ → v₀ < E x))
    (hpos : μ S₀ ≠ 0) {B : Set α} (hB : MeasurableSet B) :
    Tendsto (fun β : ℝ≥0 ↦ boltzmannRatio μ E β B) atTop (𝓝 ((μ.restrict S₀ B) / (μ S₀))) := by
  set u : ℝ≥0 → α → ℝ := fun β x ↦
    Real.exp ((β : ℝ) * v₀.toReal) * boltzmannWeight ((β : ℝ≥0∞) * E x)
  have hu_meas : ∀ β, Measurable (u β) := fun β ↦
    (measurable_boltzmannWeight.comp (measurable_const.mul hE)).const_mul _
  have hu_bound : ∀ β, ∀ᵐ x ∂μ, ‖u β x‖ ≤ 1 := fun β ↦ by
    filter_upwards [hground] with x ⟨hin, hout⟩
    have hv_le : v₀ ≤ E x := by by_cases hx : x ∈ S₀; exacts [(hin hx).ge, (hout hx).le]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (boltzmannWeight_nonneg _))]
    by_cases htop : E x = ∞
    · by_cases hβ : β = 0
      · simp [hβ]
      · simp [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hβ)]
    · have hne : (β : ℝ≥0∞) * E x ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top htop
      have hle : v₀.toReal ≤ (E x).toReal := ENNReal.toReal_mono htop hv_le
      simp only [boltzmannWeight_of_ne_top hne, ENNReal.toReal_mul, ENNReal.coe_toReal,
        ← Real.exp_add]
      have hβ0 : 0 ≤ (β : ℝ) := NNReal.coe_nonneg β
      exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hu_lim : ∀ᵐ x ∂μ,
      Tendsto (fun β : ℝ≥0 ↦ u β x) atTop (𝓝 (S₀.indicator (fun _ ↦ (1 : ℝ)) x)) := by
    filter_upwards [hground] with x ⟨hin, hout⟩
    by_cases hx : x ∈ S₀
    · rw [indicator_of_mem hx]
      refine tendsto_const_nhds.congr fun β ↦ ?_
      have hne : (β : ℝ≥0∞) * v₀ ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hv₀
      dsimp only [u]
      simp only [hin hx, boltzmannWeight_of_ne_top hne, ENNReal.toReal_mul, ENNReal.coe_toReal,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · rw [indicator_of_notMem hx]
      by_cases htop : E x = ∞
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with β hβ
        dsimp only [u]
        simp [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hβ.ne')]
      · have hgap : 0 < (E x).toReal - v₀.toReal :=
          sub_pos.mpr ((ENNReal.toReal_lt_toReal hv₀ htop).mpr (hout hx))
        have heq_u : (fun β : ℝ≥0 ↦ u β x) =
            fun β : ℝ≥0 ↦ Real.exp (-((β : ℝ) * ((E x).toReal - v₀.toReal))) := by
          ext β
          have hne : (β : ℝ≥0∞) * E x ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top htop
          dsimp only [u]
          rw [boltzmannWeight_of_ne_top hne, ENNReal.toReal_mul, ENNReal.coe_toReal, ← Real.exp_add]
          congr 1; ring
        exact heq_u ▸ tendsto_exp_neg_mul_atTop hgap
  have hint_u {G : Set α} (hG : MeasurableSet G) :
      Tendsto (fun β : ℝ≥0 ↦ ∫ x in G, u β x ∂μ) atTop (𝓝 ((μ.restrict S₀ G).toReal)) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence (F := u) (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun β ↦ (hu_meas β).aestronglyMeasurable)
      (Eventually.of_forall fun β ↦ ae_restrict_of_ae (hu_bound β))
      (integrable_const (1 : ℝ) (μ := μ.restrict G)) (ae_restrict_of_ae hu_lim)
    rwa [integral_indicator hS₀, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      Measure.restrict_apply hS₀, inter_comm, ← Measure.restrict_apply hG] at hdom
  have hden_lim : Tendsto (fun β : ℝ≥0 ↦ ∫ x, u β x ∂μ) atTop (𝓝 ((μ S₀).toReal)) := by
    simpa only [setIntegral_univ, Measure.restrict_apply_univ] using hint_u MeasurableSet.univ
  have hden_pos : 0 < (μ S₀).toReal := ENNReal.toReal_pos hpos (measure_ne_top μ S₀)
  have hratio_eq (β : ℝ≥0) :
      boltzmannRatio μ E β B = ENNReal.ofReal ((∫ x, u β x ∂μ)⁻¹ * ∫ x in B, u β x ∂μ) := by
    set c := Real.exp ((β : ℝ) * v₀.toReal)
    have hc_pos : 0 < c := Real.exp_pos _
    have hu_univ : ∫ x, u β x ∂μ = c * ∫ x, boltzmannWeight ((β : ℝ≥0∞) * E x) ∂μ :=
      integral_const_mul c _
    have hu_B : ∫ x in B, u β x ∂μ = c * ∫ x in B, boltzmannWeight ((β : ℝ≥0∞) * E x) ∂μ :=
      integral_const_mul c _
    rw [boltzmannRatio, hu_univ, hu_B, mul_inv, mul_comm c⁻¹, mul_assoc,
      inv_mul_cancel_left₀ hc_pos.ne']
  have htarget : ENNReal.ofReal (((μ S₀).toReal)⁻¹ * (μ.restrict S₀ B).toReal) =
      (μ.restrict S₀ B) / (μ S₀) := by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le), ENNReal.ofReal_inv_of_pos hden_pos,
      ENNReal.ofReal_toReal (measure_ne_top μ S₀),
      ENNReal.ofReal_toReal (measure_ne_top (μ.restrict S₀) B), div_eq_mul_inv, mul_comm]
  simp_rw [hratio_eq, ← htarget]
  exact ENNReal.tendsto_ofReal ((hden_lim.inv₀ hden_pos.ne').mul (hint_u hB))

/-! ### Base-level FPD-OT, extended Gibbs kernel, and zero-temperature convergence -/

section BaseLevel

variable {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
  {π_I : Measure (ΩX × ΩY)} {μ₀ : Measure ΩX} {ν₀ : Measure ΩY}

/-- Whenever `φ` is nonzero and `exp(-C / ε)` is `φ`-integrable, `gibbsIdealMeasure C ε φ` is a
probability measure on `ΩX × ΩY`. -/
theorem isProbabilityMeasure_gibbsIdealMeasure {C : ΩX × ΩY → ℝ} {ε : ℝ}
    {φ : Measure (ΩX × ΩY)} [NeZero φ] (hC : Integrable (fun z ↦ Real.exp (-C z / ε)) φ) :
    IsProbabilityMeasure (gibbsIdealMeasure C ε φ) :=
  gibbsIdealMeasure_def C ε φ ▸ MeasureTheory.isProbabilityMeasure_tilted hC

/-- When `TauCeti.schroedingerValue π_I μ₀ ν₀` is finite, a coupling `π` is a base-level FPD-OT
plan if and only if it attains `TauCeti.schroedingerValue π_I μ₀ ν₀`. -/
theorem isBaseFpdOtPlan_iff_of_schroedingerValue_ne_top {π : Measure (ΩX × ΩY)}
    (hfin : TauCeti.schroedingerValue π_I μ₀ ν₀ ≠ ∞) :
    IsBaseFpdOtPlan π_I μ₀ ν₀ π ↔
      TauCeti.IsCoupling π μ₀ ν₀ ∧ klDiv π π_I = TauCeti.schroedingerValue π_I μ₀ ν₀ := by
  rw [isBaseFpdOtPlan_iff]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h2.symm ▸ hfin⟩⟩

/-- Existence and uniqueness of the base-level FPD-OT optimal transport plan whenever `μ₀` and
`π_I` are finite measures and the Schrödinger value is finite. -/
theorem existsUnique_isBaseFpdOtPlan [IsFiniteMeasure μ₀] [IsFiniteMeasure π_I]
    (hfin : TauCeti.schroedingerValue π_I μ₀ ν₀ ≠ ∞) :
    ∃! π : Measure (ΩX × ΩY), IsBaseFpdOtPlan π_I μ₀ ν₀ π := by
  simp_rw [isBaseFpdOtPlan_iff_of_schroedingerValue_ne_top hfin]
  exact TauCeti.existsUnique_isCoupling_klDiv_eq_schroedingerValue hfin

/-- Every base-level FPD-OT plan minimizes `klDiv · π_I` over all couplings of `(μ₀, ν₀)`. -/
theorem IsBaseFpdOtPlan.klDiv_le {π₀ π : Measure (ΩX × ΩY)} (h₀ : IsBaseFpdOtPlan π_I μ₀ ν₀ π₀)
    (hπ : TauCeti.IsCoupling π μ₀ ν₀) : klDiv π₀ π_I ≤ klDiv π π_I :=
  ((isBaseFpdOtPlan_iff _ _ _ _).mp h₀).2.1.trans_le (TauCeti.schroedingerValue_le_klDiv hπ π_I)

/-- Strict optimality of the unique base-level FPD-OT plan: any distinct coupling has strictly
larger relative entropy against `π_I`. -/
theorem IsBaseFpdOtPlan.klDiv_lt_of_ne [IsFiniteMeasure μ₀] [IsFiniteMeasure π_I]
    {π₀ π : Measure (ΩX × ΩY)} (h₀ : IsBaseFpdOtPlan π_I μ₀ ν₀ π₀)
    (hπ : TauCeti.IsCoupling π μ₀ ν₀) (hne : π ≠ π₀) : klDiv π₀ π_I < klDiv π π_I := by
  refine lt_of_le_of_ne (h₀.klDiv_le hπ) fun heq ↦ hne ?_
  obtain ⟨hc₀, hval₀, hfin₀⟩ := (isBaseFpdOtPlan_iff _ _ _ _).mp h₀
  exact TauCeti.IsCoupling.eq_of_klDiv_eq_schroedingerValue hπ hc₀ (heq.symm.trans hval₀) hval₀
    (hval₀ ▸ hfin₀)

/-- For a nonnegative cost `c : ΩX × ΩY → ℝ≥0` and temperature `ε : ℝ≥0`, `gibbsIdealMeasure`
matches the exponentially tilted measure used in entropic optimal transport. -/
theorem gibbsIdealMeasure_coe_nnreal_eq_tilted (c : ΩX × ΩY → ℝ≥0) (ε : ℝ≥0)
    (φ : Measure (ΩX × ΩY)) :
    gibbsIdealMeasure (fun z ↦ (c z : ℝ)) (ε : ℝ) φ =
      φ.tilted (fun z ↦ -(((c z : ℝ≥0∞)).toReal / (ε : ℝ))) := by
  rw [gibbsIdealMeasure_def]; congr 1; ext z; rw [ENNReal.coe_toReal, neg_div]

/-- Quantitative Gibbs decomposition of entropic transport cost into `ε` times the Schrödinger
value against `gibbsIdealMeasure` plus the log-partition free energy. -/
theorem entropicTransportCost_eq_mul_schroedingerValue_gibbsIdealMeasure_add
    [IsProbabilityMeasure μ₀] {c : ΩX × ΩY → ℝ≥0} (hc : AEMeasurable c (μ₀.prod ν₀))
    {ε : ℝ≥0} (hε : ε ≠ 0) :
    TauCeti.entropicTransportCost (fun z ↦ (c z : ℝ≥0∞)) ε μ₀ ν₀ =
      (ε : ℝ≥0∞) *
          TauCeti.schroedingerValue (gibbsIdealMeasure (fun z ↦ (c z : ℝ)) ε (μ₀.prod ν₀)) μ₀ ν₀ +
        (ε : ℝ≥0∞) *
          ENNReal.ofReal (-Real.log (∫ z, Real.exp (-(c z : ℝ) / (ε : ℝ)) ∂μ₀.prod ν₀)) := by
  rw [gibbsIdealMeasure_coe_nnreal_eq_tilted,
    TauCeti.entropicTransportCost_eq_mul_schroedingerValue_add hc.coe_nnreal_ennreal
      (Eventually.of_forall fun _ ↦ ENNReal.coe_ne_top) hε]
  simp_rw [ENNReal.coe_toReal, neg_div]

/-- Equivalence between entropic optimal transport (EOT) and Schrödinger KL minimization against
`gibbsIdealMeasure` with product reference `φ = μ₀.prod ν₀` at positive temperature `ε ≠ 0`. -/
theorem gibbsIdealMeasure_klDiv_eq_entropicTransportCost_iff [IsProbabilityMeasure μ₀]
    {π : Measure (ΩX × ΩY)} (hπ : TauCeti.IsCoupling π μ₀ ν₀) {c : ΩX × ΩY → ℝ≥0}
    (hc : AEMeasurable c (μ₀.prod ν₀)) {ε : ℝ≥0} (hε : ε ≠ 0) :
    ∫⁻ z, (c z : ℝ≥0∞) ∂π + (ε : ℝ≥0∞) * klDiv π (μ₀.prod ν₀) =
        TauCeti.entropicTransportCost (fun z ↦ (c z : ℝ≥0∞)) ε μ₀ ν₀ ↔
      klDiv π (gibbsIdealMeasure (fun z ↦ (c z : ℝ)) ε (μ₀.prod ν₀)) =
        TauCeti.schroedingerValue (gibbsIdealMeasure (fun z ↦ (c z : ℝ)) ε (μ₀.prod ν₀)) μ₀ ν₀ := by
  rw [gibbsIdealMeasure_coe_nnreal_eq_tilted]
  exact TauCeti.lintegral_add_mul_klDiv_eq_entropicTransportCost_iff hπ hc.coe_nnreal_ennreal
    (Eventually.of_forall fun _ ↦ ENNReal.coe_ne_top) hε

/-- When `c` has finite expectation under `μ₀.prod ν₀`, `IsBaseFpdOtPlan` against
`gibbsIdealMeasure` is equivalent to attaining `entropicTransportCost`. -/
theorem isBaseFpdOtPlan_gibbsIdealMeasure_iff [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    {π : Measure (ΩX × ΩY)} {c : ΩX × ΩY → ℝ≥0} (hc : AEMeasurable c (μ₀.prod ν₀))
    (hc_int : ∫⁻ z, (c z : ℝ≥0∞) ∂μ₀.prod ν₀ ≠ ∞) {ε : ℝ≥0} (hε : ε ≠ 0) :
    IsBaseFpdOtPlan (gibbsIdealMeasure (fun z ↦ (c z : ℝ)) ε (μ₀.prod ν₀)) μ₀ ν₀ π ↔
      TauCeti.IsCoupling π μ₀ ν₀ ∧ ∫⁻ z, (c z : ℝ≥0∞) ∂π + (ε : ℝ≥0∞) * klDiv π (μ₀.prod ν₀) =
        TauCeti.entropicTransportCost (fun z ↦ (c z : ℝ≥0∞)) ε μ₀ ν₀ := by
  have hent_fin := TauCeti.entropicTransportCost_ne_top_of_lintegral_ne_top hc_int ε
  have hsch_fin : TauCeti.schroedingerValue
      (gibbsIdealMeasure (fun z ↦ (c z : ℝ)) ε (μ₀.prod ν₀)) μ₀ ν₀ ≠ ∞ := fun htop ↦ by
    rw [entropicTransportCost_eq_mul_schroedingerValue_gibbsIdealMeasure_add hc hε, htop,
      ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hε), top_add] at hent_fin
    exact hent_fin rfl
  rw [isBaseFpdOtPlan_iff_of_schroedingerValue_ne_top hsch_fin]
  exact and_congr_right fun hπ ↦
    (gibbsIdealMeasure_klDiv_eq_entropicTransportCost_iff hπ hc hε).symm

end BaseLevel

section ZeroTemperature

variable {ΩX ΩY : Type*} [TopologicalSpace ΩX] [TopologicalSpace.PseudoMetrizableSpace ΩX]
  [CompactSpace ΩX] [MeasurableSpace ΩX] [BorelSpace ΩX] [TopologicalSpace ΩY]
  [TopologicalSpace.PseudoMetrizableSpace ΩY] [CompactSpace ΩY] [MeasurableSpace ΩY] [BorelSpace ΩY]

/-- Zero-temperature value convergence on compact pseudometrizable Borel spaces: as `ε → 0⁺`, the
entropic transport cost of continuous `c` converges to the Monge–Kantorovich transport cost. -/
theorem tendsto_entropicTransportCost_of_continuous {c : ΩX × ΩY → ℝ≥0} (hc : Continuous c)
    (μ₀ : Measure ΩX) [IsFiniteMeasure μ₀] (ν₀ : Measure ΩY) :
    Tendsto (fun ε : ℝ≥0 ↦ TauCeti.entropicTransportCost (fun z ↦ (c z : ℝ≥0∞)) ε μ₀ ν₀)
      (𝓝[>] 0) (𝓝 (TauCeti.transportCost (fun z ↦ (c z : ℝ≥0∞)) μ₀ ν₀)) := by
  let : PseudoMetricSpace ΩX := TopologicalSpace.pseudoMetrizableSpacePseudoMetric ΩX
  let : PseudoMetricSpace ΩY := TopologicalSpace.pseudoMetrizableSpacePseudoMetric ΩY
  exact TauCeti.tendsto_entropicTransportCost_transportCost_of_continuous hc μ₀ ν₀

/-- Zero-temperature plan convergence on compact pseudometrizable Borel spaces: any weak limit `π`
of base-level FPD-OT plans along temperatures `εs i → 0⁺` is an optimal Monge–Kantorovich plan. -/
theorem isOptimalCoupling_of_tendsto_isBaseFpdOtPlan_gibbsIdealMeasure
    {ι : Type*} {l : Filter ι} [l.NeBot] {c : ΩX × ΩY → ℝ≥0} (hc : Continuous c)
    {μ₀ : ProbabilityMeasure ΩX} {ν₀ : ProbabilityMeasure ΩY} {εs : ι → ℝ≥0}
    (hεs : Tendsto εs l (𝓝[>] 0)) {πs : ι → ProbabilityMeasure (ΩX × ΩY)}
    {π : ProbabilityMeasure (ΩX × ΩY)} (hopt : ∀ᶠ i in l, IsBaseFpdOtPlan
      (gibbsIdealMeasure (fun z ↦ (c z : ℝ)) (εs i) (μ₀.toMeasure.prod ν₀.toMeasure))
      μ₀.toMeasure ν₀.toMeasure (πs i).toMeasure) (hπ : Tendsto πs l (𝓝 π)) :
    TauCeti.IsOptimalCoupling (fun z ↦ (c z : ℝ≥0∞)) π.toMeasure μ₀.toMeasure ν₀.toMeasure := by
  have hc_int : ∫⁻ z, (c z : ℝ≥0∞) ∂(μ₀.toMeasure.prod ν₀.toMeasure) ≠ ∞ := by
    obtain ⟨B, hB⟩ := (isCompact_univ.image hc).bddAbove
    refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.coe_lt_top (r := B)))
    calc ∫⁻ z, (c z : ℝ≥0∞) ∂(μ₀.toMeasure.prod ν₀.toMeasure)
        ≤ ∫⁻ _, (B : ℝ≥0∞) ∂(μ₀.toMeasure.prod ν₀.toMeasure) :=
          lintegral_mono fun z ↦ ENNReal.coe_le_coe.mpr (hB (mem_image_of_mem c (mem_univ z)))
      _ = (B : ℝ≥0∞) := by simp
  have hε_pos : ∀ᶠ i in l, εs i ≠ 0 :=
    (hεs.eventually (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ≥0)))).mono fun _ ↦ ne_of_gt
  refine TauCeti.isOptimalCoupling_of_tendsto_of_entropicTransportCost
    (ENNReal.continuous_coe.comp hc).lowerSemicontinuous
    (tendsto_entropicTransportCost_of_continuous hc μ₀.toMeasure ν₀.toMeasure) hεs ?_ hπ
  filter_upwards [hopt, hε_pos] with i hi hεi
  exact (isBaseFpdOtPlan_gibbsIdealMeasure_iff hc.measurable.aemeasurable hc_int hεi).mp hi

end ZeroTemperature

/-! ### Product-coupling Dirac feasibility -/

section DiracFeasibility

variable {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]

private lemma lintegral_dirac_le {α : Type*} [MeasurableSpace α] (a : α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂Measure.dirac a ≤ f a :=
  lintegral_def _ _ ▸ iSup₂_le fun g hg ↦ by
    rw [← SimpleFunc.lintegral_eq_lintegral, lintegral_dirac' a g.measurable]; exact hg a

/-- Both marginal KL divergences of `μ₀.prod ν₀` against `(μ₀, ν₀)` vanish identically. -/
@[simp]
theorem marginalKLRiskExtended_prod (μ₀ : ProbabilityMeasure ΩX) (ν₀ : ProbabilityMeasure ΩY)
    (i : Fin 2) : marginalKLRiskExtended μ₀.toMeasure ν₀.toMeasure (μ₀.prod ν₀) i = 0 := by
  have hprod := ProbabilityMeasure.toMeasure_prod μ₀ ν₀
  fin_cases i
  · change marginalKLRiskExtended μ₀.toMeasure ν₀.toMeasure (μ₀.prod ν₀) 0 = 0
    rw [marginalKLRiskExtended_zero, hprod, ← Measure.fst, Measure.fst_prod, klDiv_self]
  · change marginalKLRiskExtended μ₀.toMeasure ν₀.toMeasure (μ₀.prod ν₀) 1 = 0
    rw [marginalKLRiskExtended_one, hprod, ← Measure.snd, Measure.snd_prod, klDiv_self]

/-- Under `Measure.dirac (μ₀.prod ν₀)`, the expected plan is `μ₀ ⊗ ν₀` with zero KL risk. -/
theorem lintegral_marginalKLRiskExtended_dirac_prod (μ₀ : ProbabilityMeasure ΩX)
    (ν₀ : ProbabilityMeasure ΩY) :
    expectedPlan (Measure.dirac (μ₀.prod ν₀)) = μ₀.toMeasure.prod ν₀.toMeasure ∧
      (∫⁻ π, marginalKLRiskExtended μ₀.toMeasure ν₀.toMeasure π 0
        ∂Measure.dirac (μ₀.prod ν₀)) = 0 ∧
      (∫⁻ π, marginalKLRiskExtended μ₀.toMeasure ν₀.toMeasure π 1
        ∂Measure.dirac (μ₀.prod ν₀)) = 0 :=
  ⟨by rw [expectedPlan_dirac, ProbabilityMeasure.toMeasure_prod],
   nonpos_iff_eq_zero.mp ((lintegral_dirac_le (μ₀.prod ν₀) _).trans_eq
     (marginalKLRiskExtended_prod μ₀ ν₀ 0)),
   nonpos_iff_eq_zero.mp ((lintegral_dirac_le (μ₀.prod ν₀) _).trans_eq
     (marginalKLRiskExtended_prod μ₀ ν₀ 1))⟩

/-- For `0 ≤ η` and `0 ≤ ζ`, `Measure.dirac (μ₀.prod ν₀)` is a feasible HFPD-OT hyperprior. -/
theorem isFeasibleHyperprior_dirac_prod (μ₀ : ProbabilityMeasure ΩX) (ν₀ : ProbabilityMeasure ΩY)
    {η ζ : ℝ} (hη : 0 ≤ η) (hζ : 0 ≤ ζ) :
    IsFeasibleHyperprior (Measure.dirac (μ₀.prod ν₀)) μ₀.toMeasure ν₀.toMeasure η ζ := by
  obtain ⟨_, h0, h1⟩ := lintegral_marginalKLRiskExtended_dirac_prod μ₀ ν₀
  rw [isFeasibleHyperprior_iff, h0, h1]
  exact ⟨Measure.dirac.isProbabilityMeasure, hη, hζ, zero_le, zero_le⟩

/-- For `0 < η` and `0 < ζ`, `Measure.dirac (μ₀.prod ν₀)` satisfies Slater strict feasibility. -/
theorem isStrictlyFeasibleHyperprior_dirac_prod (μ₀ : ProbabilityMeasure ΩX)
    (ν₀ : ProbabilityMeasure ΩY) {η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) :
    IsStrictlyFeasibleHyperprior (Measure.dirac (μ₀.prod ν₀)) μ₀.toMeasure ν₀.toMeasure η ζ := by
  obtain ⟨_, h0, h1⟩ := lintegral_marginalKLRiskExtended_dirac_prod μ₀ ν₀
  rw [isStrictlyFeasibleHyperprior_def, h0, h1]
  exact ⟨Measure.dirac.isProbabilityMeasure, hη, hζ, ENNReal.ofReal_pos.mpr hη,
    ENNReal.ofReal_pos.mpr hζ⟩

end DiracFeasibility

/-! ### Extremal regimes of marginal uncertainty -/

section ExtremalRegimes

variable {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
  {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} {π_I : Measure (ΩX × ΩY)}
  {μ₀ : Measure ΩX} {ν₀ : Measure ΩY}

/-- Exact characterization of couplings via marginal Kullback–Leibler divergences: a probability
measure `π` on `ΩX × ΩY` is a coupling of probability measures `(μ₀, ν₀)` if and only if both
components of `marginalKLRiskExtended μ₀ ν₀ π` vanish. -/
theorem marginalKLRiskExtended_eq_zero_iff_isCoupling
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀] (π : ProbabilityMeasure (ΩX × ΩY)) :
    marginalKLRiskExtended μ₀ ν₀ π 0 = 0 ∧ marginalKLRiskExtended μ₀ ν₀ π 1 = 0 ↔
      TauCeti.IsCoupling (π : Measure (ΩX × ΩY)) μ₀ ν₀ := by
  rw [marginalKLRiskExtended_zero, marginalKLRiskExtended_one, ← fstMarginalKernel_apply,
    ← sndMarginalKernel_apply, InformationTheory.klDiv_eq_zero_iff,
    InformationTheory.klDiv_eq_zero_iff, fstMarginalKernel_apply, sndMarginalKernel_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun h ↦ ⟨h.fst_eq, h.snd_eq⟩⟩

private instance instIsFiniteMeasureAdaptedHyperprior
    (S_I : Measure (ProbabilityMeasure (ΩX × ΩY))) [IsFiniteMeasure S_I]
    (π_I : Measure (ΩX × ΩY)) : IsFiniteMeasure (adaptedHyperpriorMeasure S_I π_I) := ⟨by
  rw [adaptedHyperpriorMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ π, ENNReal.ofReal (boltzmannWeight (klDiv (evalPlanKernel π) π_I)) ∂S_I
      ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂S_I := lintegral_mono fun _ ↦ by
        simpa using ENNReal.ofReal_le_ofReal (boltzmannWeight_le_one _)
    _ = S_I Set.univ := by simp
    _ < ∞ := measure_lt_top S_I Set.univ⟩

variable [MeasurableSpace.CountablyGenerated ΩX] [MeasurableSpace.CountablyGenerated ΩY]

/-- Measurability of `π ↦ klDiv (evalPlanKernel π) π_I` on countably generated factor spaces. -/
@[fun_prop]
theorem measurable_klDiv_evalPlanKernel (π_I : Measure (ΩX × ΩY)) [IsFiniteMeasure π_I] :
    Measurable (fun π : ProbabilityMeasure (ΩX × ΩY) ↦ klDiv (evalPlanKernel π) π_I) := by
  simpa only [Kernel.const_apply] using ProbabilityTheory.Kernel.measurable_klDiv evalPlanKernel
    (Kernel.const (ProbabilityMeasure (ΩX × ΩY)) π_I)

/-- Measurability of `π ↦ marginalKLRiskExtended μ₀ ν₀ π i` on countably generated spaces. -/
@[fun_prop]
theorem measurable_marginalKLRiskExtended (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure ν₀] (i : Fin 2) :
    Measurable (fun π : ProbabilityMeasure (ΩX × ΩY) ↦ marginalKLRiskExtended μ₀ ν₀ π i) := by
  fin_cases i
  · change Measurable (fun π : ProbabilityMeasure (ΩX × ΩY) ↦ marginalKLRiskExtended μ₀ ν₀ π 0)
    simpa only [marginalKLRiskExtended_zero, fstMarginalKernel_apply, Kernel.const_apply] using
      ProbabilityTheory.Kernel.measurable_klDiv fstMarginalKernel
        (Kernel.const (ProbabilityMeasure (ΩX × ΩY)) μ₀)
  · change Measurable (fun π : ProbabilityMeasure (ΩX × ΩY) ↦ marginalKLRiskExtended μ₀ ν₀ π 1)
    simpa only [marginalKLRiskExtended_one, sndMarginalKernel_apply, Kernel.const_apply] using
      ProbabilityTheory.Kernel.measurable_klDiv sndMarginalKernel
        (Kernel.const (ProbabilityMeasure (ΩX × ΩY)) ν₀)

/-- Measurability of `gibbsEnergyExtended π_I μ₀ ν₀ lam` on countably generated factor spaces. -/
@[fun_prop]
theorem measurable_gibbsEnergyExtended (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX)
    (ν₀ : Measure ΩY) [IsFiniteMeasure π_I] [IsFiniteMeasure μ₀] [IsFiniteMeasure ν₀]
    (lam : Fin 2 → ℝ≥0) : Measurable (gibbsEnergyExtended π_I μ₀ ν₀ lam) := by
  have hm0 := measurable_marginalKLRiskExtended μ₀ ν₀ 0
  have hm1 := measurable_marginalKLRiskExtended μ₀ ν₀ 1
  have hmk := measurable_klDiv_evalPlanKernel π_I
  have heq : gibbsEnergyExtended π_I μ₀ ν₀ lam = fun π ↦ klDiv (evalPlanKernel π) π_I +
      (lam 0 : ℝ≥0∞) * marginalKLRiskExtended μ₀ ν₀ π 0 +
      (lam 1 : ℝ≥0∞) * marginalKLRiskExtended μ₀ ν₀ π 1 := funext (gibbsEnergyExtended_def _ _ _ _)
  rw [heq]; fun_prop

private lemma integrable_boltzmannWeight_klDiv [IsFiniteMeasure S_I]
    (π_I : Measure (ΩX × ΩY)) [IsFiniteMeasure π_I] :
    Integrable (fun π ↦ boltzmannWeight (klDiv (evalPlanKernel π) π_I)) S_I := by
  simpa only [ENNReal.coe_one, one_mul] using
    integrable_boltzmannWeight_mul (μ := S_I) (measurable_klDiv_evalPlanKernel π_I) 1

/-- Total mass of `adaptedHyperpriorMeasure S_I π_I` equals `ENNReal.ofReal` of
`gibbsPartitionIntegral S_I π_I μ₀ ν₀ 0`. -/
theorem adaptedHyperpriorMeasure_univ_eq_ofReal_gibbsPartitionIntegral_zero
    (S_I : Measure (ProbabilityMeasure (ΩX × ΩY))) [IsFiniteMeasure S_I]
    (π_I : Measure (ΩX × ΩY)) [IsFiniteMeasure π_I] (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) :
    adaptedHyperpriorMeasure S_I π_I Set.univ =
      ENNReal.ofReal (gibbsPartitionIntegral S_I π_I μ₀ ν₀ 0) := by
  rw [adaptedHyperpriorMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    gibbsPartitionIntegral_def]
  simp_rw [gibbsEnergyExtended_zero_potentials]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_boltzmannWeight_klDiv π_I)
    (Eventually.of_forall fun _ ↦ boltzmannWeight_nonneg _)).symm

/-- Whenever `0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ 0`, `normalizedAdaptedHyperprior S_I π_I`
is a probability measure. -/
theorem isProbabilityMeasure_normalizedAdaptedHyperprior [IsFiniteMeasure S_I] [IsFiniteMeasure π_I]
    (hZ : 0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ 0) :
    IsProbabilityMeasure (normalizedAdaptedHyperprior S_I π_I) := ⟨by
  rw [normalizedAdaptedHyperprior_def, smul_apply, smul_eq_mul,
    adaptedHyperpriorMeasure_univ_eq_ofReal_gibbsPartitionIntegral_zero S_I π_I μ₀ ν₀]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top⟩

/-- Unbounded marginal-uncertainty regime: at zero Kantorovich potentials `lam = 0`,
`gibbsHyperprior S_I π_I μ₀ ν₀ 0` reduces to `normalizedAdaptedHyperprior S_I π_I`. -/
theorem gibbsHyperprior_zero_eq_normalizedAdaptedHyperprior [IsFiniteMeasure S_I]
    [IsFiniteMeasure π_I] (hZ : 0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ 0) :
    gibbsHyperprior S_I π_I μ₀ ν₀ 0 = normalizedAdaptedHyperprior S_I π_I := by
  rw [normalizedAdaptedHyperprior_def,
    adaptedHyperpriorMeasure_univ_eq_ofReal_gibbsPartitionIntegral_zero S_I π_I μ₀ ν₀,
    ← ENNReal.ofReal_inv_of_pos hZ, adaptedHyperpriorMeasure_def, gibbsHyperprior_def]
  ext B hB
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hB, withDensity_apply _ hB,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun _ ↦ by
    rw [gibbsEnergyExtended_zero_potentials, ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]

/-- Eventual feasibility under diverging marginal uncertainty radii: whenever
`normalizedAdaptedHyperprior S_I π_I` has positive partition integral and finite marginal KL
expectations, it eventually satisfies `IsFeasibleHyperprior` as `(η, ζ) → (∞, ∞)`. -/
theorem eventually_isFeasibleHyperprior_normalizedAdaptedHyperprior [IsFiniteMeasure S_I]
    [IsFiniteMeasure π_I] (hZ : 0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ 0)
    (h0 : (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂normalizedAdaptedHyperprior S_I π_I) ≠ ∞)
    (h1 : (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂normalizedAdaptedHyperprior S_I π_I) ≠ ∞) :
    ∀ᶠ p : ℝ × ℝ in atTop ×ˢ atTop,
      IsFeasibleHyperprior (normalizedAdaptedHyperprior S_I π_I) μ₀ ν₀ p.1 p.2 := by
  have hev {m : ℝ≥0∞} (hm : m ≠ ∞) : ∀ᶠ x : ℝ in atTop, 0 ≤ x ∧ m ≤ ENNReal.ofReal x :=
    (eventually_ge_atTop m.toReal).mono fun x hx ↦
      ⟨ENNReal.toReal_nonneg.trans hx, ENNReal.ofReal_toReal hm ▸ ENNReal.ofReal_le_ofReal hx⟩
  filter_upwards [(hev h0).prod_mk (hev h1)] with p ⟨⟨hη0, hm0⟩, ⟨hζ0, hm1⟩⟩
  exact (isFeasibleHyperprior_iff _ _ _ _ _).mpr
    ⟨isProbabilityMeasure_normalizedAdaptedHyperprior hZ, hη0, hζ0, hm0, hm1⟩

private lemma gibbsHyperprior_diag_eq_boltzmannRatio [IsFiniteMeasure S_I] [IsFiniteMeasure π_I]
    [IsFiniteMeasure μ₀] [IsFiniteMeasure ν₀] (t : ℝ≥0)
    {B : Set (ProbabilityMeasure (ΩX × ΩY))} (hB : MeasurableSet B) :
    gibbsHyperprior S_I π_I μ₀ ν₀ ![t, t] B = boltzmannRatio (adaptedHyperpriorMeasure S_I π_I)
      (fun π ↦ marginalKLRiskExtended μ₀ ν₀ π 0 + marginalKLRiskExtended μ₀ ν₀ π 1) t B := by
  set R_tot := fun π : ProbabilityMeasure (ΩX × ΩY) ↦
    marginalKLRiskExtended μ₀ ν₀ π 0 + marginalKLRiskExtended μ₀ ν₀ π 1
  have hmR : Measurable R_tot :=
    (measurable_marginalKLRiskExtended μ₀ ν₀ 0).add (measurable_marginalKLRiskExtended μ₀ ν₀ 1)
  have hm_base :
      Measurable (fun π ↦ ENNReal.ofReal (boltzmannWeight (klDiv (evalPlanKernel π) π_I))) :=
    (measurable_boltzmannWeight.comp (measurable_klDiv_evalPlanKernel π_I)).ennreal_ofReal
  have hm_wt : Measurable (fun π ↦ ENNReal.ofReal ((gibbsPartitionIntegral S_I π_I μ₀ ν₀ ![t, t])⁻¹
      * boltzmannWeight ((t : ℝ≥0∞) * R_tot π))) :=
    ((measurable_boltzmannWeight.comp (measurable_const.mul hmR)).const_mul _).ennreal_ofReal
  have hfactor (π : ProbabilityMeasure (ΩX × ΩY)) :
      boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ ![t, t] π) = boltzmannWeight
        (klDiv (evalPlanKernel π) π_I) * boltzmannWeight ((t : ℝ≥0∞) * R_tot π) := by
    rw [gibbsEnergyExtended_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      add_assoc, ← mul_add, boltzmannWeight_add]
  have hZ_eq : gibbsPartitionIntegral S_I π_I μ₀ ν₀ ![t, t] =
      ∫ π, boltzmannWeight ((t : ℝ≥0∞) * R_tot π) ∂adaptedHyperpriorMeasure S_I π_I := by
    rw [adaptedHyperpriorMeasure_def, integral_withDensity_eq_integral_toReal_smul hm_base
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), gibbsPartitionIntegral_def]
    refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (boltzmannWeight_nonneg _), ← hfactor]
  have heq_meas : gibbsHyperprior S_I π_I μ₀ ν₀ ![t, t] =
      (adaptedHyperpriorMeasure S_I π_I).withDensity (fun π ↦ ENNReal.ofReal
        ((gibbsPartitionIntegral S_I π_I μ₀ ν₀ ![t, t])⁻¹ *
          boltzmannWeight ((t : ℝ≥0∞) * R_tot π))) := by
    rw [adaptedHyperpriorMeasure_def, ← withDensity_mul S_I hm_base hm_wt, gibbsHyperprior_def]
    congr 1; ext π; rw [Pi.mul_apply, ← ENNReal.ofReal_mul (boltzmannWeight_nonneg _), hfactor,
      mul_left_comm]
  rw [heq_meas, withDensity_boltzmann_apply hmR t hZ_eq hB]

/-- Exponential mass decay outside any positive marginal KL ball as `t → ∞` whenever
`adaptedHyperpriorMeasure S_I π_I` assigns nonzero mass to total marginal KL risk `≤ δ / 2`. -/
theorem tendsto_gibbsHyperprior_outside_klBall_zero [IsFiniteMeasure S_I] [IsFiniteMeasure π_I]
    [IsFiniteMeasure μ₀] [IsFiniteMeasure ν₀] {δ : ℝ} (hδ : 0 < δ)
    (hpos : adaptedHyperpriorMeasure S_I π_I {π | marginalKLRiskExtended μ₀ ν₀ π 0 +
      marginalKLRiskExtended μ₀ ν₀ π 1 ≤ ENNReal.ofReal (δ / 2)} ≠ 0) :
    Tendsto (fun t : ℝ≥0 ↦ gibbsHyperprior S_I π_I μ₀ ν₀ ![t, t] {π | ENNReal.ofReal δ ≤
      marginalKLRiskExtended μ₀ ν₀ π 0 + marginalKLRiskExtended μ₀ ν₀ π 1}) atTop (𝓝 0) := by
  have hmR : Measurable (fun π : ProbabilityMeasure (ΩX × ΩY) ↦
      marginalKLRiskExtended μ₀ ν₀ π 0 + marginalKLRiskExtended μ₀ ν₀ π 1) :=
    (measurable_marginalKLRiskExtended μ₀ ν₀ 0).add (measurable_marginalKLRiskExtended μ₀ ν₀ 1)
  have hm_out : MeasurableSet {π | ENNReal.ofReal δ ≤
      marginalKLRiskExtended μ₀ ν₀ π 0 + marginalKLRiskExtended μ₀ ν₀ π 1} := hmR measurableSet_Ici
  simp_rw [gibbsHyperprior_diag_eq_boltzmannRatio (S_I := S_I) (π_I := π_I) _ hm_out]
  simpa only [zero_add] using tendsto_boltzmannRatio_ge_zero (μ := adaptedHyperpriorMeasure S_I π_I)
    hmR (v₀ := 0) ENNReal.zero_ne_top hδ (by simpa only [zero_add] using hpos)

/-- Laplace concentration onto the coupling set `Π(μ₀, ν₀)` as `t → ∞`: for every measurable set
`B`, `gibbsHyperprior S_I π_I μ₀ ν₀ ![t, t] B` converges to the conditioned adapted hyperprior. -/
theorem tendsto_gibbsHyperprior_restrict_isCoupling [IsFiniteMeasure S_I] [IsFiniteMeasure π_I]
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    (hcoup : adaptedHyperpriorMeasure S_I π_I
      {π : ProbabilityMeasure (ΩX × ΩY) | TauCeti.IsCoupling (π : Measure (ΩX × ΩY)) μ₀ ν₀} ≠ 0)
    {B : Set (ProbabilityMeasure (ΩX × ΩY))} (hB : MeasurableSet B) :
    Tendsto (fun t : ℝ≥0 ↦ gibbsHyperprior S_I π_I μ₀ ν₀ ![t, t] B) atTop
      (𝓝 (((adaptedHyperpriorMeasure S_I π_I).restrict {π : ProbabilityMeasure (ΩX × ΩY) |
          TauCeti.IsCoupling (π : Measure (ΩX × ΩY)) μ₀ ν₀} B) /
        adaptedHyperpriorMeasure S_I π_I {π : ProbabilityMeasure (ΩX × ΩY) |
          TauCeti.IsCoupling (π : Measure (ΩX × ΩY)) μ₀ ν₀})) := by
  set R_tot := fun π : ProbabilityMeasure (ΩX × ΩY) ↦
    marginalKLRiskExtended μ₀ ν₀ π 0 + marginalKLRiskExtended μ₀ ν₀ π 1
  set C_set := {π : ProbabilityMeasure (ΩX × ΩY) | TauCeti.IsCoupling (π : Measure (ΩX × ΩY)) μ₀ ν₀}
  have hmR : Measurable R_tot :=
    (measurable_marginalKLRiskExtended μ₀ ν₀ 0).add (measurable_marginalKLRiskExtended μ₀ ν₀ 1)
  have hC_iff (π : ProbabilityMeasure (ΩX × ΩY)) : π ∈ C_set ↔ R_tot π = 0 := by
    simp only [C_set, R_tot, Set.mem_ofPred_eq, add_eq_zero,
      marginalKLRiskExtended_eq_zero_iff_isCoupling]
  have hmC : MeasurableSet C_set := by
    have heq : C_set = {π | R_tot π = 0} := by ext π; exact hC_iff π
    exact heq ▸ hmR (measurableSet_singleton 0)
  simp_rw [gibbsHyperprior_diag_eq_boltzmannRatio (S_I := S_I) (π_I := π_I) _ hB]
  exact tendsto_boltzmannRatio_groundSet hmR ENNReal.zero_ne_top hmC (Eventually.of_forall fun π ↦
    ⟨(hC_iff π).mp, fun h ↦ pos_iff_ne_zero.mpr (mt (hC_iff π).mpr h)⟩) hcoup hB

end ExtremalRegimes

/-! ### Conventional base-level OT recovery via conjugate inverse-temperature ideal -/

section ConjugateIdeal

variable {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
  {R_ref P_couple : Measure (ProbabilityMeasure (ΩX × ΩY))} {π_I : Measure (ΩX × ΩY)}
  {μ₀ : Measure ΩX} {ν₀ : Measure ΩY}

/-- Partition integral `∫ boltzmannWeight (α * D_KL(π ‖ π_I)) dR_ref(π)`. -/
def conjugateIdealPartition (R_ref : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (α : ℝ≥0) : ℝ :=
  ∫ π, boltzmannWeight ((α : ℝ≥0∞) * klDiv (evalPlanKernel π) π_I) ∂R_ref

theorem conjugateIdealPartition_def (R_ref : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (α : ℝ≥0) : conjugateIdealPartition R_ref π_I α =
      ∫ π, boltzmannWeight ((α : ℝ≥0∞) * klDiv (evalPlanKernel π) π_I) ∂R_ref := by rfl

/-- Conjugate inverse-temperature ideal hyperprior `S_I(dπ) ∝ exp(-α D_KL(π ‖ π_I)) R_ref(dπ)`. -/
def conjugateIdealHyperprior (R_ref : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (α : ℝ≥0) : Measure (ProbabilityMeasure (ΩX × ΩY)) :=
  R_ref.withDensity (fun π ↦ ENNReal.ofReal ((conjugateIdealPartition R_ref π_I α)⁻¹ *
    boltzmannWeight ((α : ℝ≥0∞) * klDiv (evalPlanKernel π) π_I)))

theorem conjugateIdealHyperprior_def (R_ref : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (α : ℝ≥0) : conjugateIdealHyperprior R_ref π_I α =
      R_ref.withDensity (fun π ↦ ENNReal.ofReal ((conjugateIdealPartition R_ref π_I α)⁻¹ *
        boltzmannWeight ((α : ℝ≥0∞) * klDiv (evalPlanKernel π) π_I))) := by rfl

variable [MeasurableSpace.CountablyGenerated ΩX] [MeasurableSpace.CountablyGenerated ΩY]

private lemma conjugateIdealHyperprior_apply_eq_boltzmannRatio [IsFiniteMeasure R_ref]
    [IsFiniteMeasure π_I] (α : ℝ≥0) {B : Set (ProbabilityMeasure (ΩX × ΩY))}
    (hB : MeasurableSet B) : conjugateIdealHyperprior R_ref π_I α B =
      boltzmannRatio R_ref (fun π ↦ klDiv (evalPlanKernel π) π_I) α B := by
  rw [conjugateIdealHyperprior_def,
    withDensity_boltzmann_apply (measurable_klDiv_evalPlanKernel π_I) α
      (conjugateIdealPartition_def R_ref π_I α) hB]

/-- Whenever `0 < conjugateIdealPartition R_ref π_I α`, `conjugateIdealHyperprior R_ref π_I α` is
a probability measure. -/
theorem isProbabilityMeasure_conjugateIdealHyperprior [IsFiniteMeasure R_ref]
    [IsFiniteMeasure π_I] {α : ℝ≥0} (hZ : 0 < conjugateIdealPartition R_ref π_I α) :
    IsProbabilityMeasure (conjugateIdealHyperprior R_ref π_I α) := ⟨by
  rw [conjugateIdealHyperprior_apply_eq_boltzmannRatio α MeasurableSet.univ, boltzmannRatio,
    setIntegral_univ, ← conjugateIdealPartition_def, inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]⟩

/-- Combining `conjugateIdealHyperprior R_ref π_I α` with base adaptation `exp(-D_KL(π ‖ π_I))`
shifts the Boltzmann inverse-temperature from `α` to `α + 1`. -/
theorem adaptedHyperpriorMeasure_conjugateIdeal (R_ref : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) [IsFiniteMeasure π_I] (α : ℝ≥0) :
    adaptedHyperpriorMeasure (conjugateIdealHyperprior R_ref π_I α) π_I =
      R_ref.withDensity (fun π ↦ ENNReal.ofReal ((conjugateIdealPartition R_ref π_I α)⁻¹ *
        boltzmannWeight (((α + 1 : ℝ≥0) : ℝ≥0∞) * klDiv (evalPlanKernel π) π_I))) := by
  have hm_kl := measurable_klDiv_evalPlanKernel π_I
  have hm1 : Measurable (fun π ↦ ENNReal.ofReal ((conjugateIdealPartition R_ref π_I α)⁻¹ *
      boltzmannWeight ((α : ℝ≥0∞) * klDiv (evalPlanKernel π) π_I))) :=
    ((measurable_boltzmannWeight.comp (measurable_const.mul hm_kl)).const_mul _).ennreal_ofReal
  have hm2 : Measurable (fun π ↦ ENNReal.ofReal (boltzmannWeight (klDiv (evalPlanKernel π) π_I))) :=
    (measurable_boltzmannWeight.comp hm_kl).ennreal_ofReal
  have hZ_nonneg : 0 ≤ (conjugateIdealPartition R_ref π_I α)⁻¹ := inv_nonneg.mpr
    (conjugateIdealPartition_def R_ref π_I α ▸ integral_nonneg fun _ ↦ boltzmannWeight_nonneg _)
  rw [adaptedHyperpriorMeasure_def, conjugateIdealHyperprior_def, ← withDensity_mul R_ref hm1 hm2]
  congr 1; ext π
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (mul_nonneg hZ_nonneg (boltzmannWeight_nonneg _)),
    mul_assoc, ← boltzmannWeight_add, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]

/-- Simulated-annealing sublevel concentration: if `P_couple` assigns nonzero mass within `γ / 2`
in KL divergence of `π_opt`, then `conjugateIdealHyperprior P_couple π_I (α + 1)` assigns vanishing
mass as `α → ∞` to `{π | klDiv π_opt π_I + ENNReal.ofReal γ ≤ klDiv (evalPlanKernel π) π_I}`. -/
theorem tendsto_conjugateIdealHyperprior_suboptimal_zero [IsFiniteMeasure P_couple]
    [IsFiniteMeasure π_I] {π_opt : ProbabilityMeasure (ΩX × ΩY)}
    (hopt : IsBaseFpdOtPlan π_I μ₀ ν₀ (π_opt : Measure (ΩX × ΩY))) {γ : ℝ} (hγ : 0 < γ)
    (hnear : P_couple {π | klDiv (evalPlanKernel π) π_I ≤
      klDiv (π_opt : Measure (ΩX × ΩY)) π_I + ENNReal.ofReal (γ / 2)} ≠ 0) :
    Tendsto (fun α : ℝ≥0 ↦ conjugateIdealHyperprior P_couple π_I (α + 1)
      {π | klDiv (π_opt : Measure (ΩX × ΩY)) π_I + ENNReal.ofReal γ ≤
        klDiv (evalPlanKernel π) π_I}) atTop (𝓝 0) := by
  have hm_kl := measurable_klDiv_evalPlanKernel π_I
  have hm_far : MeasurableSet {π | klDiv (π_opt : Measure (ΩX × ΩY)) π_I + ENNReal.ofReal γ ≤
      klDiv (evalPlanKernel π) π_I} := hm_kl measurableSet_Ici
  simp_rw [conjugateIdealHyperprior_apply_eq_boltzmannRatio (R_ref := P_couple) _ hm_far]
  exact (tendsto_boltzmannRatio_ge_zero hm_kl (((isBaseFpdOtPlan_iff _ _ _ _).mp hopt).2.2) hγ
    hnear).comp (tendsto_atTop_mono (fun _ ↦ le_self_add) tendsto_id)

/-- Zero-temperature Dirac concentration onto the unique base-level FPD-OT plan `π_opt` as `α → ∞`
when `P_couple` is supported on `Π(μ₀, ν₀)` and `P_couple {π_opt} ≠ 0`. -/
theorem tendsto_conjugateIdealHyperprior_dirac_of_isBaseFpdOtPlan [IsFiniteMeasure P_couple]
    [IsFiniteMeasure π_I] [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    {π_opt : ProbabilityMeasure (ΩX × ΩY)}
    (hopt : IsBaseFpdOtPlan π_I μ₀ ν₀ (π_opt : Measure (ΩX × ΩY)))
    (hsupp : ∀ᵐ (π : ProbabilityMeasure (ΩX × ΩY)) ∂P_couple,
      TauCeti.IsCoupling π.toMeasure μ₀ ν₀) (hatom : P_couple {π_opt} ≠ 0)
    {B : Set (ProbabilityMeasure (ΩX × ΩY))} (hB : MeasurableSet B) :
    Tendsto (fun α : ℝ≥0 ↦ conjugateIdealHyperprior P_couple π_I (α + 1) B)
      atTop (𝓝 (Measure.dirac π_opt B)) := by
  set S₀ : Set (ProbabilityMeasure (ΩX × ΩY)) := {π_opt}
  set v_opt := klDiv (π_opt : Measure (ΩX × ΩY)) π_I
  obtain ⟨hc_opt, hval_opt, hv_fin⟩ := (isBaseFpdOtPlan_iff _ _ _ _).mp hopt
  have hm_kl := measurable_klDiv_evalPlanKernel π_I
  have hm_sing : MeasurableSet S₀ := by
    have hsing_eq : S₀ =
        {π | marginalKLRiskExtended μ₀ ν₀ π 0 = 0 ∧ marginalKLRiskExtended μ₀ ν₀ π 1 = 0} ∩
          {π | klDiv (evalPlanKernel π) π_I = v_opt} := by
      ext π
      simp only [S₀, mem_singleton_iff, mem_inter_iff, Set.mem_ofPred_eq,
        marginalKLRiskExtended_eq_zero_iff_isCoupling, evalPlanKernel_apply]
      exact ⟨fun h ↦ h ▸ ⟨hc_opt, rfl⟩, fun ⟨hc, hkl⟩ ↦ ProbabilityMeasure.toMeasure_injective
        (TauCeti.IsCoupling.eq_of_klDiv_eq_schroedingerValue hc hc_opt
          (hkl.trans hval_opt) hval_opt (hval_opt ▸ hv_fin))⟩
    rw [hsing_eq]
    exact (((measurable_marginalKLRiskExtended μ₀ ν₀ 0 (measurableSet_singleton 0)).inter
      (measurable_marginalKLRiskExtended μ₀ ν₀ 1 (measurableSet_singleton 0)))).inter
      (hm_kl (measurableSet_singleton v_opt))
  have hground : ∀ᵐ π ∂P_couple, (π ∈ S₀ → klDiv (evalPlanKernel π) π_I = v_opt) ∧
      (π ∉ S₀ → v_opt < klDiv (evalPlanKernel π) π_I) := by
    filter_upwards [hsupp] with π hπ
    refine ⟨fun h ↦ by rw [mem_singleton_iff.mp h, evalPlanKernel_apply], fun h ↦ ?_⟩
    rw [evalPlanKernel_apply]
    exact hopt.klDiv_lt_of_ne hπ fun hm ↦
      h (mem_singleton_iff.mpr (ProbabilityMeasure.toMeasure_injective hm))
  have hdirac_eq : (P_couple.restrict S₀ B) / (P_couple S₀) = Measure.dirac π_opt B := by
    rw [Measure.restrict_apply hB, Measure.dirac_apply' π_opt hB]
    by_cases hmem : π_opt ∈ B
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hmem),
        ENNReal.div_self hatom (measure_ne_top P_couple S₀), indicator_of_mem hmem, Pi.one_apply]
    · have hinter : B ∩ S₀ = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ ⟨hxB, hxs⟩ ↦ hmem (mem_singleton_iff.mp hxs ▸ hxB)
      rw [hinter, measure_empty, ENNReal.zero_div, indicator_of_notMem hmem]
  simp_rw [conjugateIdealHyperprior_apply_eq_boltzmannRatio (R_ref := P_couple) _ hB, ← hdirac_eq]
  exact (tendsto_boltzmannRatio_groundSet hm_kl hv_fin hm_sing hground hatom hB).comp
    (tendsto_atTop_mono (fun _ ↦ le_self_add) tendsto_id)

end ConjugateIdeal

end Papers.arxiv_2408_02701
