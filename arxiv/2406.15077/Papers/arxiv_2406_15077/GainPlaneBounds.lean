module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gayoung An, Jin Woo Jang, Donghyun Lee,
   "Quantitative pointwise estimates of the cooling process for inelastic Boltzmann equation",
   arXiv:2406.15077v2, https://arxiv.org/abs/2406.15077, DOI:
   https://doi.org/10.1007/s10955-025-03494-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.15077/README.md.
-/

public import Papers.arxiv_2406_15077.LossAndRieszBounds

import PaperLib.Analysis.MvPolynomial.FunkHecke
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gaussian Plane Slab Bounds and Affine-Plane Gain-Operator Estimates

Gaussian slab approximation (`lintegral_inelasticGainLIntegral_mul_planeGaussianApprox_le`),
`L¹`-to-plane Gaussian convergence
(`tendsto_integral_planeGaussianApprox_mul_inelasticGainOp_atTop`), and uniform affine-plane upper
bounds for the inelastic Boltzmann gain operator (`integral_inelasticGainOp_self_planeMeasure_le`),
formalized under standard Lean axioms (`arXiv:2406.15077v2`, Section 2, Lemmas 2.5–2.6).

## Main declarations

- `lintegral_inelasticGainLIntegral_mul_planeGaussianApprox_le`,
  `lintegral_inelasticGainLIntegral_planeMeasure_le_div_beta`,
  `lintegral_inelasticGainLIntegral_planeMeasure_le`,
  `integrable_inelasticGainOp_planeMeasure`,
  `integral_inelasticGainOp_planeMeasure_le_div_beta`,
  `integral_inelasticGainOp_planeMeasure_le`,
  `integral_inelasticGainOp_self_planeMeasure_le`: Lemma 2.6 (`\label{Q+_E_estimate}`).
- `tendsto_integral_planeGaussianApprox_mul_inelasticGainOp_atTop`,
  `tendsto_integral_planeGaussianApprox_mul_inelasticGainOp_nat_atTop`:
  Lemma 2.5 (`\label{lim_int_Q+}`).

## Formalization notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2406_15077

open KineticTransport MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => UnitSphere 3
local notation "μS" => sphereMeasure 3
local notation "preV" => inelasticPreVel
local notation "preVStar" => inelasticPreVelStar
local notation "pMeas" => planeMeasure
local notation "gainLI" => inelasticGainLIntegral
local notation "gainOp" => inelasticGainOp

/-! ### 1. Gaussian Plane Slab Estimate -/

private lemma lintegral_outer_factor_plane {F G : R3 → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G) {C : ℝ} :
    (∫⁻ v₀ : R3, ∫⁻ vStar : R3, ENNReal.ofReal C * (F vStar * G v₀)) =
      ENNReal.ofReal C * (∫⁻ w, G w) * (∫⁻ w, F w) := by
  simp_rw [show ∀ v₀ vStar : R3, ENNReal.ofReal C * (F vStar * G v₀) =
      (ENNReal.ofReal C * G v₀) * F vStar from fun _ _ ↦ by ring, lintegral_const_mul _ hF,
    show ∀ v₀ : R3, (ENNReal.ofReal C * G v₀) * (∫⁻ w, F w) =
      (ENNReal.ofReal C * (∫⁻ w, F w)) * G v₀ from fun _ ↦ by ring, lintegral_const_mul _ hG]
  ring

private lemma planeGaussianApprox_eq_exp_inner {j : ℝ} (hj : 0 < j) {P u : R3} (hu : u ≠ 0)
    (x : R3) :
    planeGaussianApprox j P u x =
      Real.sqrt (j / Real.pi) * Real.exp (-j * ⟪x - P, ‖u‖⁻¹ • u⟫_ℝ ^ 2) := by
  rw [planeGaussianApprox_def, planeDist_eq_abs_inner hu, mul_pow, Real.sq_sqrt hj.le, sq_abs]
  congr 2; ring

private lemma continuous_planeGaussianApprox (j : ℝ) (P u : R3) :
    Continuous (planeGaussianApprox j P u) := by
  rw [show planeGaussianApprox j P u = fun v₁ ↦ Real.sqrt (j / Real.pi) *
    Real.exp (-(Real.sqrt j * planeDist P u v₁) ^ 2) from funext (planeGaussianApprox_def j P u)]
  fun_prop

/-- Gaussian slab estimate for the extended-nonnegative gain operator:
`∫⁻ x, gainLI α F G x * ofReal (planeGaussianApprox j P u x) ≤ ofReal (π / β) * (∫⁻ G) * (∫⁻ F)`. -/
theorem lintegral_inelasticGainLIntegral_mul_planeGaussianApprox_le {α : ℝ} (hα0 : 0 < α)
    {P u : R3} (hu : u ≠ 0) {j : ℝ} (hj : 0 < j) {F G : R3 → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ x, inelasticGainLIntegral α F G x * ENNReal.ofReal (planeGaussianApprox j P u x)) ≤
      ENNReal.ofReal (Real.pi / restitutionBeta α) * (∫⁻ w, G w) * (∫⁻ w, F w) := by
  rw [lintegral_inelasticGainLIntegral_mul_sigma hα0 hF hG
    (continuous_planeGaussianApprox j P u).measurable.ennreal_ofReal]
  let β : ℝ := restitutionBeta α; have hβ_pos : 0 < β := by linarith [half_lt_restitutionBeta hα0]
  let û : R3 := ‖u‖⁻¹ • u
  let uS : S2 := ⟨û, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hu)⟩
  have hs_le (v₀ vStar : R3) :
      (∫⁻ σ : S2, ENNReal.ofReal ‖v₀ - vStar‖ * F vStar * G v₀ *
          ENNReal.ofReal (planeGaussianApprox j P u (inelasticPostVelSigma α v₀ vStar σ.1)) ∂μS) ≤
        ENNReal.ofReal (4 * Real.pi / β) * (F vStar * G v₀) := by
    by_cases hne : v₀ = vStar
    · subst hne; simp
    · have hnorm_pos : 0 < ‖v₀ - vStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      let r : ℝ := (β / 2) * ‖v₀ - vStar‖; have hr_pos : 0 < r := by positivity
      let c : R3 := (1 / 2 : ℝ) • (v₀ + vStar) + ((1 - β) / 2) • (v₀ - vStar)
      let a : ℝ := ⟪c - P, û⟫_ℝ
      let g : ℝ → ℝ := fun t ↦ Real.sqrt (j / Real.pi) * Real.exp (-j * (r * t + a) ^ 2)
      have hg_cont : Continuous g := by fun_prop
      have hg_nn (t : ℝ) : 0 ≤ g t := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
      have hg_int : Integrable g volume :=
        ((integrable_exp_neg_mul_sq hj).const_mul _ |>.comp_add_right a).comp_mul_left' hr_pos.ne'
      have hg_eval : (∫ t : ℝ, g t) = r⁻¹ := by
        let φ : ℝ → ℝ := fun s ↦ Real.sqrt (j / Real.pi) * Real.exp (-j * s ^ 2)
        have hφ_eval : (∫ s : ℝ, φ s) = 1 := by
          rw [integral_const_mul, integral_gaussian j, ← Real.sqrt_mul (by positivity),
            show (j / Real.pi) * (Real.pi / j) = 1 by field_simp [hj.ne', Real.pi_pos.ne'],
            Real.sqrt_one]
        change (∫ t : ℝ, (fun s ↦ φ (s + a)) (r * t)) = r⁻¹
        rw [Measure.integral_comp_mul_left (fun s ↦ φ (s + a)) r, integral_add_right_eq_self φ a,
          hφ_eval, smul_eq_mul, mul_one, abs_of_pos (inv_pos.mpr hr_pos)]
      have hsph_eval : (∫ σ : S2, g ⟪uS.1, σ.1⟫_ℝ ∂μS) ≤ 2 * Real.pi * r⁻¹ := by
        rw [sphereMeasure_def, MvPolynomial.integral_toSphere_comp_inner_fin_three uS
          (hg_cont.intervalIntegrable (-1) 1), intervalIntegral.integral_of_le (by norm_num)]
        exact mul_le_mul_of_nonneg_left
          ((setIntegral_le_integral hg_int (ae_of_all _ hg_nn)).trans_eq hg_eval) (by positivity)
      have hpt (σ : S2) : ENNReal.ofReal ‖v₀ - vStar‖ * F vStar * G v₀ *
          ENNReal.ofReal (planeGaussianApprox j P u (inelasticPostVelSigma α v₀ vStar σ.1)) =
          (ENNReal.ofReal ‖v₀ - vStar‖ * (F vStar * G v₀)) * ENNReal.ofReal (g ⟪uS.1, σ.1⟫_ℝ) := by
        have hin : ⟪inelasticPostVelSigma α v₀ vStar σ.1 - P, û⟫_ℝ = r * ⟪uS.1, σ.1⟫_ℝ + a := by
          rw [inelasticPostVelSigma_def, show (1 / 2 : ℝ) • (v₀ + vStar) +
              ((1 - β) / 2) • (v₀ - vStar) + (β / 2 * ‖v₀ - vStar‖) • σ.1 - P =
              (c - P) + r • σ.1 by dsimp only [c, r, β]; module,
            inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm σ.1 uS.1]; ring
        rw [planeGaussianApprox_eq_exp_inner hj hu, hin]; dsimp only [g]; ring_nf
      simp_rw [hpt]
      rw [lintegral_const_mul (f := fun σ : S2 ↦ ENNReal.ofReal (g ⟪uS.1, σ.1⟫_ℝ)) _
        ((hg_cont.comp (continuous_const.inner continuous_subtype_val)).measurable.ennreal_ofReal)]
      have hof : ENNReal.ofReal (∫ σ : S2, g ⟪uS.1, σ.1⟫_ℝ ∂μS) =
          ∫⁻ σ : S2, ENNReal.ofReal (g ⟪uS.1, σ.1⟫_ℝ) ∂μS := by
        rw [sphereMeasure_def]
        exact ofReal_integral_eq_lintegral_ofReal
          (MvPolynomial.integrable_toSphere_comp_inner_fin_three uS
            (hg_cont.intervalIntegrable (-1) 1)) (ae_of_all _ fun _ ↦ hg_nn _)
      rw [← hof]
      refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hsph_eval) (by simp)).trans_eq ?_
      rw [mul_comm (ENNReal.ofReal ‖v₀ - vStar‖ * _), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2; dsimp only [r]; field_simp [hβ_pos.ne', hnorm_pos.ne']; ring
  have houter := (lintegral_mono fun v₀ ↦ (lintegral_mono fun vStar ↦ hs_le v₀ vStar)).trans_eq
    (lintegral_outer_factor_plane hF hG)
  refine (mul_le_mul_of_nonneg_left houter (by simp)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
    show (1 / 4 : ℝ) * (4 * Real.pi / β) = Real.pi / β by ring]

/-! ### 2. Affine-Plane Gain-Operator Bounds and Gaussian Convergence -/

private lemma gainOp_cc_properties {α : ℝ} (hα0 : 0 < α) {F G : R3 → ℝ}
    (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_cs : HasCompactSupport F) (hG_cs : HasCompactSupport G)
    (hF_nn : ∀ w, 0 ≤ F w) (hG_nn : ∀ w, 0 ≤ G w) :
    Continuous (gainOp α F G) ∧ HasCompactSupport (gainOp α F G) ∧
      ∀ x, gainLI α (fun w ↦ ENNReal.ofReal (F w)) (fun w ↦ ENNReal.ofReal (G w)) x < ⊤ := by
  obtain ⟨RF, hRF⟩ := (isBounded_iff_subset_closedBall 0).mp hF_cs.isBounded
  obtain ⟨RG, hRG⟩ := (isBounded_iff_subset_closedBall 0).mp hG_cs.isBounded
  let R : ℝ := max (max RF RG) 0
  have hFR : tsupport F ⊆ closedBall 0 R := hRF.trans (closedBall_subset_closedBall
    ((le_max_left RF RG).trans (le_max_left _ 0)))
  have hGR : tsupport G ⊆ closedBall 0 R := hRG.trans (closedBall_subset_closedBall
    ((le_max_right RF RG).trans (le_max_left _ 0)))
  obtain ⟨CF, hCF⟩ := hF_cont.bounded_above_of_compact_support hF_cs
  obtain ⟨CG, hCG⟩ := hG_cont.bounded_above_of_compact_support hG_cs
  let γ : ℝ := restitutionGamma α; let Rp : ℝ := 2 * max 1 α * R
  let Rx : ℝ := (1 + max 1 α) * R; let Cmax : ℝ := max CF 0 * max CG 0
  let K : R3 → R3 × S2 → ℝ := fun x q ↦ |⟪q.1, q.2.1⟫_ℝ| *
    F (x - q.1 + (γ * ⟪q.1, q.2.1⟫_ℝ) • q.2.1) * G (x - (γ * ⟪q.1, q.2.1⟫_ℝ) • q.2.1)
  have hK_nn (x : R3) (q : R3 × S2) : 0 ≤ K x q :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (hF_nn _)) (hG_nn _)
  have hK_vanish {x : R3} {q : R3 × S2} (hlim : Rp < ‖q.1‖ ∨ Rx < ‖x‖) : K x q = 0 := by
    by_contra hne
    have hB : ‖x - q.1 + (γ * ⟪q.1, q.2.1⟫_ℝ) • q.2.1‖ ≤ R := mem_closedBall_zero_iff.mp
      (hFR (subset_tsupport _ fun h0 ↦ hne (by simp [K, h0])))
    have hA : ‖x - (γ * ⟪q.1, q.2.1⟫_ℝ) • q.2.1‖ ≤ R := mem_closedBall_zero_iff.mp
      (hGR (subset_tsupport _ fun h0 ↦ hne (by simp [K, h0])))
    let A := x - (γ * ⟪q.1, q.2.1⟫_ℝ) • q.2.1; let B := x - q.1 + (γ * ⟪q.1, q.2.1⟫_ℝ) • q.2.1
    let w := A - B; have hn : ‖q.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2.2
    have hw_eq : w = q.1 - ((1 + 1 / α) * ⟪q.1, q.2.1⟫_ℝ) • q.2.1 := by
      dsimp only [w, A, B, γ]; rw [restitutionGamma_def]; module
    have hwn : ⟪w, q.2.1⟫_ℝ = -(1 / α) * ⟪q.1, q.2.1⟫_ℝ := by
      rw [hw_eq, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hn]; ring
    have htan : q.1 - ⟪q.1, q.2.1⟫_ℝ • q.2.1 = w - ⟪w, q.2.1⟫_ℝ • q.2.1 := by
      rw [hwn, hw_eq]; module
    have hpyth (z : R3) : ‖z‖ ^ 2 = ‖z - ⟪z, q.2.1⟫_ℝ • q.2.1‖ ^ 2 + ⟪z, q.2.1⟫_ℝ ^ 2 := by
      have h1 := norm_sub_sq_real z (⟪z, q.2.1⟫_ℝ • q.2.1)
      rw [inner_smul_right, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs] at h1; linarith
    let Mα : ℝ := max 1 α
    have hp_sq : ‖q.1‖ ^ 2 ≤ (Mα * ‖w‖) ^ 2 := by
      have h1 : 1 ≤ Mα := le_max_left 1 α; have ha : α ≤ Mα := le_max_right 1 α
      have hpn : ⟪q.1, q.2.1⟫_ℝ ^ 2 ≤ Mα ^ 2 * ⟪w, q.2.1⟫_ℝ ^ 2 := by
        have hpw_n : ⟪q.1, q.2.1⟫_ℝ = -α * ⟪w, q.2.1⟫_ℝ := by rw [hwn]; field_simp [hα0.ne']
        rw [hpw_n, mul_pow, neg_sq]
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) ha) (sq_nonneg _)
      have htan_sq : ‖q.1 - ⟪q.1, q.2.1⟫_ℝ • q.2.1‖ ^ 2 ≤ Mα ^ 2 * ‖w - ⟪w, q.2.1⟫_ℝ • q.2.1‖ ^ 2 :=
        by rw [htan]; exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
      calc ‖q.1‖ ^ 2 = ‖q.1 - ⟪q.1, q.2.1⟫_ℝ • q.2.1‖ ^ 2 + ⟪q.1, q.2.1⟫_ℝ ^ 2 := hpyth q.1
        _ ≤ Mα ^ 2 * ‖w - ⟪w, q.2.1⟫_ℝ • q.2.1‖ ^ 2 + Mα ^ 2 * ⟪w, q.2.1⟫_ℝ ^ 2 :=
          add_le_add htan_sq hpn
        _ = (Mα * ‖w‖) ^ 2 := by rw [← mul_add, ← hpyth w]; ring
    have hp_le : ‖q.1‖ ≤ Rp := by
      have hpw : ‖q.1‖ ≤ Mα * ‖w‖ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hp_sq
      have hw_le : ‖w‖ ≤ 2 * R := (norm_sub_le A B).trans (by linarith)
      nlinarith [le_max_left 1 α]
    have hx_le : ‖x‖ ≤ Rx := by
      have h2x : (2 : ℝ) • x = (A + B) + q.1 := by dsimp only [A, B]; module
      have h2n : 2 * ‖x‖ ≤ ‖A‖ + ‖B‖ + ‖q.1‖ := by
        have h := (congrArg norm h2x).trans_le ((norm_add_le (A + B) q.1).trans
          (add_le_add_left (norm_add_le A B) ‖q.1‖))
        rwa [norm_smul, Real.norm_of_nonneg (by norm_num)] at h
      linarith
    rcases hlim with hq | hx <;> linarith
  let bound : R3 × S2 → ℝ := fun q ↦ (closedBall (0 : R3) Rp).indicator (fun _ ↦ Rp * Cmax) q.1
  have hbound_int : Integrable bound (volume.prod μS) := by
    have h1 : Integrable (fun w : R3 ↦ (closedBall (0 : R3) Rp).indicator (fun _ ↦ Rp * Cmax) w)
        volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const
        (μ := (volume : Measure R3)) (s := closedBall (0 : R3) Rp) (C := Rp * Cmax)
        (isCompact_closedBall (0 : R3) Rp).measure_lt_top.ne)
    exact (h1.mul_prod (integrable_const (1 : ℝ) (μ := μS))).congr
      (ae_of_all _ fun q ↦ by simp [bound])
  have hK_dom (x : R3) (q : R3 × S2) : ‖K x q‖ ≤ bound q := by
    rw [Real.norm_of_nonneg (hK_nn x q)]
    by_cases hq : q.1 ∈ closedBall 0 Rp
    · rw [show bound q = Rp * Cmax from Set.indicator_of_mem hq _]
      rw [mem_closedBall_zero_iff] at hq
      have h1 : |⟪q.1, q.2.1⟫_ℝ| ≤ Rp := ((abs_real_inner_le_norm q.1 q.2.1).trans_eq
        (by rw [mem_sphere_zero_iff_norm.mp q.2.2, mul_one])).trans hq
      have h2 : F (x - q.1 + (γ * ⟪q.1, q.2.1⟫_ℝ) • q.2.1) ≤ max CF 0 :=
        (le_trans (Real.le_norm_self _) (hCF _)).trans (le_max_left _ 0)
      have h3 : G (x - (γ * ⟪q.1, q.2.1⟫_ℝ) • q.2.1) ≤ max CG 0 :=
        (le_trans (Real.le_norm_self _) (hCG _)).trans (le_max_left _ 0)
      have h12 : |⟪q.1, q.2.1⟫_ℝ| * F (x - q.1 + (γ * ⟪q.1, q.2.1⟫_ℝ) • q.2.1) ≤ Rp * max CF 0 :=
        mul_le_mul h1 h2 (hF_nn _) (by positivity)
      exact (mul_le_mul h12 h3 (hG_nn _) (by positivity)).trans_eq (by dsimp only [Cmax]; ring)
    · rw [show bound q = 0 from Set.indicator_of_notMem hq _,
        hK_vanish (Or.inl (not_le.mp (by simpa [mem_closedBall_zero_iff] using hq)))]
  have hshift (x : R3) :
      MeasurePreserving (fun q : R3 × S2 ↦ (x - q.1, q.2)) (volume.prod μS) (volume.prod μS) ∧
        MeasurableEmbedding (fun q : R3 × S2 ↦ (x - q.1, q.2)) := by
    let e : R3 ≃ₜ R3 := (Homeomorph.neg R3).trans (Homeomorph.addLeft x)
    have hmp : MeasurePreserving e volume volume := by
      change MeasurePreserving ((fun z : R3 ↦ x + z) ∘ LinearIsometryEquiv.neg ℝ (E := R3)) _ _
      exact (measurePreserving_add_left volume x).comp
        (LinearIsometryEquiv.neg ℝ (E := R3)).measurePreserving
    exact ⟨hmp.prod (MeasurePreserving.id μS),
      (e.prodCongr (Homeomorph.refl S2)).measurableEmbedding⟩
  have hK_eq (x : R3) (q : R3 × S2) :
      |⟪x - (x - q.1), q.2.1⟫_ℝ| * F (preVStar α x (x - q.1) q.2.1) *
          G (preV α x (x - q.1) q.2.1) = K x q := by
    have hsub : x - (x - q.1) = q.1 := by abel
    simp only [inelasticPreVelStar_def, inelasticPreVel_def, hsub]; rfl
  have hgain_eq (x : R3) : gainOp α F G x = (1 / (2 * α ^ 2)) * ∫ q, K x q ∂(volume.prod μS) := by
    rw [inelasticGainOp_def, ← (hshift x).1.integral_comp (hshift x).2
      (fun r : R3 × S2 ↦ |⟪x - r.1, r.2.1⟫_ℝ| * F (preVStar α x r.1 r.2.1) *
        G (preV α x r.1 r.2.1))]
    simp_rw [hK_eq x]
  have hcont : Continuous (gainOp α F G) := by
    rw [show gainOp α F G = fun x ↦ (1 / (2 * α ^ 2)) * ∫ q, K x q ∂(volume.prod μS) from
      funext hgain_eq]
    exact continuous_const.mul (continuous_of_dominated
      (fun x ↦ (by fun_prop : Continuous fun q : R3 × S2 ↦ K x q).aestronglyMeasurable)
      (fun x ↦ ae_of_all _ (hK_dom x)) hbound_int (ae_of_all _ fun q ↦ by fun_prop))
  have hcs : HasCompactSupport (gainOp α F G) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 Rx) fun x hx ↦ by
      rw [mem_closedBall_zero_iff]; by_contra hgt
      have h0 : K x = fun _ ↦ 0 := funext fun q ↦ hK_vanish (Or.inr (not_le.mp hgt))
      exact hx (by rw [hgain_eq x, h0, integral_zero, mul_zero])
  refine ⟨hcont, hcs, fun x ↦ ?_⟩
  have hm_prod : Measurable fun r : R3 × S2 ↦ ENNReal.ofReal |⟪x - r.1, r.2.1⟫_ℝ| *
      ENNReal.ofReal (F (preVStar α x r.1 r.2.1)) * ENNReal.ofReal (G (preV α x r.1 r.2.1)) := by
    have hc1 : Continuous fun r : R3 × S2 ↦ preVStar α x r.1 r.2.1 := by
      simp only [inelasticPreVelStar_def]; fun_prop
    have hc2 : Continuous fun r : R3 × S2 ↦ preV α x r.1 r.2.1 := by
      simp only [inelasticPreVel_def]; fun_prop
    exact (((by fun_prop :
      Continuous fun r : R3 × S2 ↦ |⟪x - r.1, r.2.1⟫_ℝ|).measurable.ennreal_ofReal).mul
      (hF_cont.measurable.ennreal_ofReal.comp hc1.measurable)).mul
      (hG_cont.measurable.ennreal_ofReal.comp hc2.measurable)
  rw [inelasticGainLIntegral_def, ← lintegral_prod _ hm_prod.aemeasurable,
    ← (hshift x).1.lintegral_comp_emb (hshift x).2 (fun r : R3 × S2 ↦
      ENNReal.ofReal |⟪x - r.1, r.2.1⟫_ℝ| * ENNReal.ofReal (F (preVStar α x r.1 r.2.1)) *
        ENNReal.ofReal (G (preV α x r.1 r.2.1)))]
  have hle : (∫⁻ q, ENNReal.ofReal |⟪x - (x - q.1), q.2.1⟫_ℝ| *
        ENNReal.ofReal (F (preVStar α x (x - q.1) q.2.1)) *
        ENNReal.ofReal (G (preV α x (x - q.1) q.2.1)) ∂(volume.prod μS)) ≤
      ∫⁻ q, ENNReal.ofReal (bound q) ∂(volume.prod μS) := lintegral_mono fun q ↦ by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul
      (mul_nonneg (abs_nonneg _) (hF_nn _)), hK_eq x q]
    exact ENNReal.ofReal_le_ofReal (le_trans (Real.le_norm_self _) (hK_dom x q))
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hle.trans_lt (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun q ↦ (norm_nonneg (K x q)).trans (hK_dom x q)) |>.mp
    hbound_int.hasFiniteIntegral))

private lemma cc_slice_continuous_and_bounded {P u : R3} (hu : u ≠ 0) {H : R3 → ℝ}
    (hH_cont : Continuous H) (hH_cs : HasCompactSupport H) (hH_nn : ∀ x, 0 ≤ H x) :
    Continuous (fun s : ℝ ↦ ∫ x, H x ∂pMeas (P + s • (‖u‖⁻¹ • u)) u) ∧
      (∃ M : ℝ, ∀ s : ℝ, |∫ x, H x ∂pMeas (P + s • (‖u‖⁻¹ • u)) u| ≤ M) ∧
      ∀ s : ℝ, Integrable H (pMeas (P + s • (‖u‖⁻¹ • u)) u) := by
  let û : R3 := ‖u‖⁻¹ • u; let φ : ℝ → ℝ := fun s ↦ ∫ x, H x ∂pMeas (P + s • û) u
  let K := (Submodule.span ℝ {u})ᗮ
  obtain ⟨RH0, hRH0⟩ := (isBounded_iff_subset_closedBall 0).mp hH_cs.isBounded
  let RH : ℝ := max RH0 0
  have hHR : Function.support H ⊆ closedBall 0 RH :=
    (subset_tsupport _).trans (hRH0.trans (closedBall_subset_closedBall (le_max_left _ 0)))
  obtain ⟨CH, hCH⟩ := hH_cont.bounded_above_of_compact_support hH_cs
  let R₀ : ℝ := 2 * (RH + ‖P‖)
  let bnd : K → ℝ := (closedBall (0 : K) R₀).indicator (fun _ ↦ max CH 0)
  have hbnd_int : Integrable bnd volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const
      (μ := (volume : Measure K)) (s := closedBall (0 : K) R₀) (C := max CH 0)
      (isCompact_closedBall (0 : K) R₀).measure_lt_top.ne)
  have hdom (s : ℝ) (y : K) : ‖H (P + s • û + y.1)‖ ≤ bnd y := by
    rw [Real.norm_of_nonneg (hH_nn _)]
    by_cases hy : y ∈ closedBall (0 : K) R₀
    · rw [show bnd y = max CH 0 from Set.indicator_of_mem hy _]
      exact (le_trans (Real.le_norm_self _) (hCH _)).trans (le_max_left _ 0)
    · rw [show bnd y = 0 from Set.indicator_of_notMem hy _]; by_contra hpos
      have hx_mem : P + s • û + y.1 ∈ closedBall 0 RH :=
        hHR (Function.mem_support.mpr (ne_of_gt (lt_of_not_ge hpos)))
      rw [mem_closedBall_zero_iff] at hx_mem; have hû1 : ‖û‖ = 1 := norm_smul_inv_norm hu
      have hs_le : |s| ≤ RH + ‖P‖ := by
        have hy0 : ⟪y.1, û⟫_ℝ = 0 := by
          rw [real_inner_comm, show û = ‖u‖⁻¹ • u from rfl, inner_smul_left, RCLike.conj_to_real,
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2, mul_zero]
        have hdot : ⟪P + s • û + y.1, û⟫_ℝ = ⟪P, û⟫_ℝ + s := by
          rw [inner_add_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, hû1, one_pow, mul_one, hy0, add_zero]
        have h1 : |⟪P, û⟫_ℝ + s| ≤ RH := by
          rw [← hdot]; exact ((abs_real_inner_le_norm _ û).trans_eq (by rw [hû1, mul_one])).trans
            hx_mem
        have hP : |⟪P, û⟫_ℝ| ≤ ‖P‖ := (abs_real_inner_le_norm P û).trans_eq (by rw [hû1, mul_one])
        have h2 := (abs_sub_abs_le_abs_sub s (-⟪P, û⟫_ℝ)).trans (by
          simpa [sub_neg_eq_add, add_comm] using h1)
        linarith [abs_neg ⟪P, û⟫_ℝ]
      have hy_le : ‖y‖ ≤ R₀ := by
        have h2 : ‖(P + s • û + y.1) - P - s • û‖ ≤ ‖P + s • û + y.1‖ + ‖P‖ + ‖s • û‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        rw [norm_smul, hû1, mul_one, Real.norm_eq_abs,
          show (P + s • û + y.1) - P - s • û = y.1 by abel] at h2
        change ‖y.1‖ ≤ R₀; linarith
      exact hy (mem_closedBall_zero_iff.mpr hy_le)
  have hφ_eq (s : ℝ) : φ s = ∫ y : K, H (P + s • û + y.1) := integral_planeMeasure _ _ _
  have h_int_K (s : ℝ) : Integrable (fun y : K ↦ H (P + s • û + y.1)) volume :=
    hbnd_int.mono' (hH_cont.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ (hdom s))
  have hφ_cont : Continuous φ := by
    rw [show φ = fun s ↦ ∫ y : K, H (P + s • û + y.1) from funext hφ_eq]
    exact continuous_of_dominated (fun s ↦ (hH_cont.comp (by fun_prop)).aestronglyMeasurable)
      (fun s ↦ ae_of_all _ (hdom s)) hbnd_int (ae_of_all _ fun y ↦ hH_cont.comp (by fun_prop))
  refine ⟨hφ_cont, ⟨max CH 0 * volume.real (closedBall (0 : K) R₀), fun s ↦ ?_⟩, fun s ↦ ?_⟩
  · rw [show (∫ x, H x ∂pMeas (P + s • û) u) = φ s from rfl, hφ_eq s,
      abs_of_nonneg (integral_nonneg fun _ ↦ hH_nn _)]
    refine (integral_mono (h_int_K s) hbnd_int fun y ↦
      (le_trans (Real.le_norm_self _) (hdom s y))).trans_eq ?_
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm]
  · refine ⟨hH_cont.measurable.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖H x‖ₑ ∂pMeas (P + s • û) u) < ⊤
    rw [lintegral_planeMeasure, show (fun y : K ↦ ‖H (P + s • û + y.1)‖ₑ) =
        fun y : K ↦ ENNReal.ofReal (H (P + s • û + y.1)) from funext fun y ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hH_nn _)],
      ← ofReal_integral_eq_lintegral_ofReal (h_int_K s) (ae_of_all _ fun _ ↦ hH_nn _)]
    exact ENNReal.ofReal_lt_top

private lemma integral_planeGaussianApprox_mul_eq {P u : R3} (hu : u ≠ 0) {j : ℝ} (hj : 0 < j)
    {H : R3 → ℝ} (hH_int : Integrable (fun x : R3 ↦ planeGaussianApprox j P u x * H x) volume) :
    (∫ x : R3, planeGaussianApprox j P u x * H x) =
      ∫ s : ℝ, Real.sqrt (j / Real.pi) * Real.exp (-j * s ^ 2) *
        ∫ x, H x ∂pMeas (P + s • (‖u‖⁻¹ • u)) u := by
  rw [integral_eq_integral_planeMeasure (P := P) hu hH_int]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only; rw [integral_planeMeasure, integral_planeMeasure, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hy0 : ⟪y.1, ‖u‖⁻¹ • u⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2, mul_zero]
  have hû1 : ‖‖u‖⁻¹ • u‖ = 1 := norm_smul_inv_norm hu
  have hin : ⟪P + s • (‖u‖⁻¹ • u) + y.1 - P, ‖u‖⁻¹ • u⟫_ℝ = s := by
    rw [show P + s • (‖u‖⁻¹ • u) + y.1 - P = s • (‖u‖⁻¹ • u) + y.1 by abel, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hû1, one_pow, mul_one, hy0,
      add_zero]
  change planeGaussianApprox j P u (P + s • (‖u‖⁻¹ • u) + y.1) * H (P + s • (‖u‖⁻¹ • u) + y.1) = _
  rw [planeGaussianApprox_eq_exp_inner hj hu, hin]

private lemma gainOp_cc_planeMeasure_le {α : ℝ} (hα0 : 0 < α) {P u : R3} (hu : u ≠ 0)
    {F G : R3 → ℝ} (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_cs : HasCompactSupport F) (hG_cs : HasCompactSupport G)
    (hF_nn : ∀ w, 0 ≤ F w) (hG_nn : ∀ w, 0 ≤ G w) :
    (∫⁻ x, gainLI α (fun w ↦ ENNReal.ofReal (F w)) (fun w ↦ ENNReal.ofReal (G w)) x
        ∂pMeas P u) ≤
      ENNReal.ofReal (Real.pi / restitutionBeta α) *
        (∫⁻ w, ENNReal.ofReal (G w)) * (∫⁻ w, ENNReal.ofReal (F w)) := by
  obtain ⟨hH_cont, hH_cs, hfin⟩ :=
    gainOp_cc_properties hα0 hF_cont hG_cont hF_cs hG_cs hF_nn hG_nn
  let H := gainOp α F G; have hH_nn (x : R3) : 0 ≤ H x := inelasticGainOp_nonneg α hF_nn hG_nn x
  let φ : ℝ → ℝ := fun s ↦ ∫ x, H x ∂pMeas (P + s • (‖u‖⁻¹ • u)) u
  obtain ⟨hφ_cont, ⟨Mφ, hMφ⟩, hH_slice_int⟩ :=
    cc_slice_continuous_and_bounded hu hH_cont hH_cs hH_nn
  have hlim := tendsto_integral_mul_gaussian_atTop hφ_cont.measurable hMφ hφ_cont.continuousAt
  have hF_int : Integrable F volume := hF_cont.integrable_of_hasCompactSupport hF_cs
  have hG_int : Integrable G volume := hG_cont.integrable_of_hasCompactSupport hG_cs
  have hβ_pos : 0 < restitutionBeta α := by linarith [half_lt_restitutionBeta hα0]
  have hbd_j : ∀ᶠ j : ℝ in atTop,
      (∫ s : ℝ, Real.sqrt (j / Real.pi) * Real.exp (-j * s ^ 2) * φ s) ≤
        (Real.pi / restitutionBeta α) * (∫ w, G w) * (∫ w, F w) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with j hj
    have hD_int : Integrable (fun x : R3 ↦ planeGaussianApprox j P u x * H x) volume :=
      ((continuous_planeGaussianApprox j P u).mul hH_cont).integrable_of_hasCompactSupport
        hH_cs.mul_left
    rw [← integral_planeGaussianApprox_mul_eq hu hj hD_int]
    have hD_nn : ∀ x, 0 ≤ planeGaussianApprox j P u x * H x := fun x ↦
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (hH_nn x)
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (div_nonneg Real.pi_pos.le
        hβ_pos.le) (integral_nonneg hG_nn)) (integral_nonneg hF_nn)),
      ofReal_integral_eq_lintegral_ofReal hD_int (ae_of_all _ hD_nn)]
    have hslab : (∫⁻ x : R3, gainLI α (fun w ↦ ENNReal.ofReal (F w))
          (fun w ↦ ENNReal.ofReal (G w)) x * ENNReal.ofReal (planeGaussianApprox j P u x)) ≤
        ENNReal.ofReal ((Real.pi / restitutionBeta α) * (∫ w, G w) * (∫ w, F w)) :=
      (lintegral_inelasticGainLIntegral_mul_planeGaussianApprox_le hα0 hu hj
        hF_cont.measurable.ennreal_ofReal hG_cont.measurable.ennreal_ofReal).trans_eq
        (ofReal_gain_integrals_eq hF_int hG_int hF_nn hG_nn
          (div_nonneg Real.pi_pos.le hβ_pos.le)).symm
    refine (lintegral_mono fun x ↦ ?_).trans hslab
    have hp_nn : 0 ≤ planeGaussianApprox j P u x := by
      rw [planeGaussianApprox_def]; positivity
    rw [ENNReal.ofReal_mul hp_nn, mul_comm, ofReal_inelasticGainOp_eq_inelasticGainLIntegral α
      hF_cont.measurable hG_cont.measurable hF_nn hG_nn (hfin x)]
  have hH_plane_int : Integrable H (pMeas P u) := by simpa using hH_slice_int 0
  rw [← ofReal_gain_integrals_eq hF_int hG_int hF_nn hG_nn (div_nonneg Real.pi_pos.le hβ_pos.le)]
  have hcon : (fun x ↦ gainLI α (fun w ↦ ENNReal.ofReal (F w))
      (fun w ↦ ENNReal.ofReal (G w)) x) = fun x ↦ ENNReal.ofReal (H x) := funext fun x ↦
    (ofReal_inelasticGainOp_eq_inelasticGainLIntegral α hF_cont.measurable hG_cont.measurable
      hF_nn hG_nn (hfin x)).symm
  rw [hcon, ← ofReal_integral_eq_lintegral_ofReal hH_plane_int (ae_of_all _ hH_nn)]
  exact ENNReal.ofReal_le_ofReal (by simpa [φ, H] using le_of_tendsto hlim hbd_j)

private lemma gainLI_slice_meas {α : ℝ} {F G : R3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (x vStar : R3) :
    Measurable fun n : S2 ↦ ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| * F (preVStar α x vStar n.1) *
      G (preV α x vStar n.1) := by
  have hc1 : Continuous fun n : S2 ↦ preVStar α x vStar n.1 := by
    simp only [inelasticPreVelStar_def]; fun_prop
  have hc2 : Continuous fun n : S2 ↦ preV α x vStar n.1 := by
    simp only [inelasticPreVel_def]; fun_prop
  exact (((by fun_prop : Continuous fun n : S2 ↦
    |⟪x - vStar, n.1⟫_ℝ|).measurable.ennreal_ofReal).mul
    (hF.comp hc1.measurable)).mul (hG.comp hc2.measurable)

private lemma gainLI_prod_meas {α : ℝ} {F G : R3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (x : R3) :
    Measurable fun p : R3 × S2 ↦ ENNReal.ofReal |⟪x - p.1, p.2.1⟫_ℝ| *
      F (preVStar α x p.1 p.2.1) * G (preV α x p.1 p.2.1) := by
  have hc1 : Continuous fun p : R3 × S2 ↦ preVStar α x p.1 p.2.1 := by
    simp only [inelasticPreVelStar_def]; fun_prop
  have hc2 : Continuous fun p : R3 × S2 ↦ preV α x p.1 p.2.1 := by
    simp only [inelasticPreVel_def]; fun_prop
  exact (((by fun_prop : Continuous fun p : R3 × S2 ↦
    |⟪x - p.1, p.2.1⟫_ℝ|).measurable.ennreal_ofReal).mul (hF.comp hc1.measurable)).mul
    (hG.comp hc2.measurable)

private lemma gainLI_add_left (α : ℝ) {A B C : R3 → ℝ≥0∞}
    (hA : Measurable A) (hC : Measurable C) (x : R3) :
    gainLI α (fun w ↦ A w + B w) C x = gainLI α A C x + gainLI α B C x := by
  simp only [inelasticGainLIntegral_def, ← mul_add]; congr 1
  simp_rw [show ∀ vStar : R3, (∫⁻ n : S2, ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| *
      (A (preVStar α x vStar n.1) + B (preVStar α x vStar n.1)) * C (preV α x vStar n.1) ∂μS) =
    (∫⁻ n : S2, ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| * A (preVStar α x vStar n.1) *
        C (preV α x vStar n.1) ∂μS) +
      (∫⁻ n : S2, ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| * B (preVStar α x vStar n.1) *
        C (preV α x vStar n.1) ∂μS) from fun vStar ↦ by
    rw [show (fun n : S2 ↦ ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| * (A (preVStar α x vStar n.1) +
        B (preVStar α x vStar n.1)) * C (preV α x vStar n.1)) = fun n ↦
      ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| * A (preVStar α x vStar n.1) * C (preV α x vStar n.1) +
      ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| * B (preVStar α x vStar n.1) * C (preV α x vStar n.1)
      from funext fun _ ↦ by ring, lintegral_add_left (gainLI_slice_meas hA hC x vStar)]]
  exact lintegral_add_left (gainLI_prod_meas hA hC x).lintegral_prod_right' _

private lemma gainLI_add_right (α : ℝ) {A B C : R3 → ℝ≥0∞}
    (hA : Measurable A) (hB : Measurable B) (x : R3) :
    gainLI α A (fun w ↦ B w + C w) x = gainLI α A B x + gainLI α A C x := by
  simp only [inelasticGainLIntegral_def, ← mul_add]; congr 1
  simp_rw [show ∀ vStar : R3, (∫⁻ n : S2, ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| *
      A (preVStar α x vStar n.1) * (B (preV α x vStar n.1) + C (preV α x vStar n.1)) ∂μS) =
    (∫⁻ n : S2, ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| * A (preVStar α x vStar n.1) *
        B (preV α x vStar n.1) ∂μS) +
      (∫⁻ n : S2, ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| * A (preVStar α x vStar n.1) *
        C (preV α x vStar n.1) ∂μS) from fun vStar ↦ by
    rw [show (fun n : S2 ↦ ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| * A (preVStar α x vStar n.1) *
        (B (preV α x vStar n.1) + C (preV α x vStar n.1))) = fun n ↦
      ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| * A (preVStar α x vStar n.1) * B (preV α x vStar n.1) +
      ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| * A (preVStar α x vStar n.1) * C (preV α x vStar n.1)
      from funext fun _ ↦ by ring, lintegral_add_left (gainLI_slice_meas hA hB x vStar)]]
  exact lintegral_add_left (gainLI_prod_meas hA hB x).lintegral_prod_right' _

private lemma lintegral_gainLI_planeMeasure_iSup_diag {α : ℝ} {P u : R3}
    {F G : ℕ → R3 → ℝ≥0∞} (hF : ∀ k, Measurable (F k)) (hF_mono : Monotone F)
    (hG : ∀ k, Measurable (G k)) (hG_mono : Monotone G) :
    (∫⁻ x, gainLI α (fun w ↦ ⨆ k, F k w) (fun w ↦ ⨆ k, G k w) x ∂pMeas P u) =
      ⨆ k : ℕ, ∫⁻ x, gainLI α (F k) (G k) x ∂pMeas P u := by
  have hL (x : R3) : gainLI α (fun w ↦ ⨆ k, F k w) (fun w ↦ ⨆ k, G k w) x =
      ⨆ k, gainLI α (F k) (fun w ↦ ⨆ m, G m w) x := by
    simp only [inelasticGainLIntegral_def]; rw [← ENNReal.mul_iSup]; congr 1
    have hs (vStar : R3) : (∫⁻ n : S2, ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| *
          (⨆ k, F k (preVStar α x vStar n.1)) * (⨆ m, G m (preV α x vStar n.1)) ∂μS) =
        ⨆ k, ∫⁻ n : S2, ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| * F k (preVStar α x vStar n.1) *
          (⨆ m, G m (preV α x vStar n.1)) ∂μS := by
      rw [show (fun n : S2 ↦ ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| *
            (⨆ k, F k (preVStar α x vStar n.1)) * (⨆ m, G m (preV α x vStar n.1))) =
          fun n ↦ ⨆ k, ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| * F k (preVStar α x vStar n.1) *
            (⨆ m, G m (preV α x vStar n.1)) from funext fun n ↦ by
        rw [ENNReal.mul_iSup (ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ|), ENNReal.iSup_mul]]
      exact lintegral_iSup (fun k ↦ gainLI_slice_meas (hF k) (Measurable.iSup hG) x vStar)
        fun _ _ hij _ ↦ mul_le_mul_left (mul_le_mul_right (hF_mono hij _) _) _
    simp_rw [hs]
    exact lintegral_iSup
      (fun k ↦ (gainLI_prod_meas (hF k) (Measurable.iSup hG) x).lintegral_prod_right')
      fun _ _ hij _ ↦ lintegral_mono fun _ ↦ mul_le_mul_left (mul_le_mul_right (hF_mono hij _) _) _
  have hR (k : ℕ) (x : R3) : gainLI α (F k) (fun w ↦ ⨆ m, G m w) x =
      ⨆ m, gainLI α (F k) (G m) x := by
    simp only [inelasticGainLIntegral_def]; rw [← ENNReal.mul_iSup]; congr 1
    have hs (vStar : R3) : (∫⁻ n : S2, ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| *
          F k (preVStar α x vStar n.1) * (⨆ m, G m (preV α x vStar n.1)) ∂μS) =
        ⨆ m, ∫⁻ n : S2, ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| * F k (preVStar α x vStar n.1) *
          G m (preV α x vStar n.1) ∂μS := by
      rw [show (fun n : S2 ↦ ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| * F k (preVStar α x vStar n.1) *
            (⨆ m, G m (preV α x vStar n.1))) = fun n ↦ ⨆ m, ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| *
            F k (preVStar α x vStar n.1) * G m (preV α x vStar n.1) from
        funext fun n ↦ ENNReal.mul_iSup _ _]
      exact lintegral_iSup (fun m ↦ gainLI_slice_meas (hF k) (hG m) x vStar)
        fun _ _ hij _ ↦ mul_le_mul_right (hG_mono hij _) _
    simp_rw [hs]
    exact lintegral_iSup (fun m ↦ (gainLI_prod_meas (hF k) (hG m) x).lintegral_prod_right')
      fun _ _ hij _ ↦ lintegral_mono fun _ ↦ mul_le_mul_right (hG_mono hij _) _
  simp_rw [hL, lintegral_iSup (fun k ↦ measurable_inelasticGainLIntegral α (hF k)
      (Measurable.iSup hG))
    (fun _ _ hij x ↦ inelasticGainLIntegral_mono α (fun w ↦ hF_mono hij w) (fun _ ↦ le_rfl) x),
    fun k ↦ funext (hR k), lintegral_iSup (fun _ ↦ measurable_inelasticGainLIntegral α (hF _)
      (hG _)) (fun _ _ hij x ↦ inelasticGainLIntegral_mono α (fun _ ↦ le_rfl)
      (fun w ↦ hG_mono hij w) x)]
  exact le_antisymm (iSup₂_le fun M N ↦ le_iSup_of_le (max M N) (lintegral_mono fun x ↦
    inelasticGainLIntegral_mono α (fun w ↦ hF_mono (le_max_left M N) w)
      (fun w ↦ hG_mono (le_max_right M N) w) x)) (iSup_le fun M ↦ le_iSup₂_of_le M M le_rfl)

private lemma ennreal_le_mul_of_forall_add {x C B : ℝ≥0∞} (hC : C ≠ ⊤)
    (hstep : ∀ ε : ℝ≥0, 0 < ε → x ≤ C * (B + ε)) : x ≤ C * B := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  let c₀ : ℝ≥0 := C.toNNReal + 1; have hc₀_pos : 0 < c₀ := by positivity
  have hC_le : C ≤ (c₀ : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hC]; exact_mod_cast le_add_of_nonneg_right zero_le_one
  calc x ≤ C * (B + ((δ / c₀ : ℝ≥0) : ℝ≥0∞)) := hstep (δ / c₀) (div_pos hδ hc₀_pos)
    _ = C * B + C * ((δ / c₀ : ℝ≥0) : ℝ≥0∞) := mul_add _ _ _
    _ ≤ C * B + (c₀ : ℝ≥0∞) * ((δ / c₀ : ℝ≥0) : ℝ≥0∞) := by gcongr
    _ = C * B + δ := by congr 1; exact_mod_cast mul_div_cancel₀ δ hc₀_pos.ne'

private lemma exists_cc_iSup_eq_indicator {U : Set R3} (hU : IsOpen U) :
    ∃ ψ : ℕ → R3 → ℝ, (∀ M, Continuous (ψ M) ∧ HasCompactSupport (ψ M) ∧ (∀ w, 0 ≤ ψ M w)) ∧
      Monotone (fun M w ↦ ENNReal.ofReal (ψ M w)) ∧
      ∀ w, (⨆ M : ℕ, ENNReal.ofReal (ψ M w)) = U.indicator 1 w := by
  classical
  let d : R3 → ℝ := fun x ↦ if Uᶜ.Nonempty then Metric.infDist x Uᶜ else 1
  let ψ : ℕ → R3 → ℝ := fun M x ↦
    max 0 (min 1 ((M + 1 : ℝ) * d x)) * max 0 (min 1 ((M + 1 : ℝ) - ‖x‖))
  have hd_cont : Continuous d := by
    by_cases hne : Uᶜ.Nonempty
    · rw [show d = fun x ↦ Metric.infDist x Uᶜ from funext fun x ↦ ite_eq_left_iff.mpr fun h ↦
        absurd hne h]
      exact Metric.continuous_infDist_pt Uᶜ
    · rw [show d = fun _ ↦ 1 from funext fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      exact continuous_const
  have hd_nn (x : R3) : 0 ≤ d x := by
    dsimp only [d]; split_ifs <;> [exact Metric.infDist_nonneg; exact zero_le_one]
  refine ⟨ψ, fun M ↦ ⟨(continuous_const.max (continuous_const.min
      (continuous_const.mul hd_cont))).mul
      (continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (M + 1)) fun w hw ↦ by
      rw [mem_closedBall_zero_iff]; by_contra hgt
      have hlt : (M + 1 : ℝ) - ‖w‖ ≤ 0 := by linarith [not_le.mp hgt]
      exact hw (by simp [ψ, min_eq_right (hlt.trans zero_le_one), max_eq_left hlt]),
    fun w ↦ mul_nonneg (le_max_left 0 _) (le_max_left 0 _)⟩, fun M₁ M₂ hM w ↦ by
      apply ENNReal.ofReal_le_ofReal
      have hM' : (M₁ : ℝ) ≤ M₂ := Nat.cast_le.mpr hM
      exact mul_le_mul (max_le_max_left 0 (min_le_min_left 1
        (mul_le_mul_of_nonneg_right (by linarith) (hd_nn w))))
        (max_le_max_left 0 (min_le_min_left 1 (by linarith))) (le_max_left 0 _)
        (le_max_left 0 _), fun w ↦ ?_⟩
  by_cases hw : w ∈ U
  · rw [Set.indicator_of_mem hw, Pi.one_apply]
    refine le_antisymm (iSup_le fun M ↦ ENNReal.ofReal_le_one.mpr (by
      have h1 : max 0 (min 1 ((M + 1 : ℝ) * d w)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h2 : max 0 (min 1 ((M + 1 : ℝ) - ‖w‖)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      nlinarith [le_max_left (0 : ℝ) (min 1 ((M + 1 : ℝ) - ‖w‖))])) ?_
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt ‖w‖
    have hpos : 0 < d w := by
      dsimp only [d]; split_ifs with hne
      · exact (hU.isClosed_compl.notMem_iff_infDist_pos hne).mp (fun h ↦ h hw)
      · exact zero_lt_one
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt (d w)⁻¹; let M := max M₁ M₂
    have h1 : 1 ≤ (M + 1 : ℝ) * d w := by
      have hM1' : (d w)⁻¹ ≤ M + 1 :=
        hM₁.le.trans (by exact_mod_cast (le_max_left M₁ M₂).trans (Nat.le_succ _))
      rwa [← div_le_iff₀ hpos, one_div]
    have h2 : 1 ≤ (M + 1 : ℝ) - ‖w‖ := by
      have : ‖w‖ < M := hM₂.trans_le (Nat.cast_le.mpr (le_max_right M₁ M₂)); linarith
    exact le_iSup_of_le M (by simp [ψ, min_eq_left h1, min_eq_left h2])
  · rw [Set.indicator_of_notMem hw]
    have hdw : d w = 0 := by
      dsimp only [d]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨w, hw⟩ h)]
      exact Metric.infDist_zero_of_mem hw
    simp [ψ, hdw]

private lemma lintegral_gainLI_indicator_planeMeasure_le {α : ℝ} (hα0 : 0 < α) {P u : R3}
    (hu : u ≠ 0) {A B : Set R3} (hA_fin : volume A ≠ ⊤) (hB_fin : volume B ≠ ⊤) :
    (∫⁻ x, gainLI α (A.indicator 1) (B.indicator 1) x ∂pMeas P u) ≤
      ENNReal.ofReal (Real.pi / restitutionBeta α) * volume B * volume A := by
  let K0 : ℝ≥0∞ := ENNReal.ofReal (Real.pi / restitutionBeta α)
  have hind {S T : Set R3} (hST : S ⊆ T) (w : R3) :
      S.indicator (1 : R3 → ℝ≥0∞) w ≤ T.indicator 1 w := by
    by_cases hS : w ∈ S
    · simp [hS, hST hS]
    · simp [hS]
  have hstep1 (ε₁ ε₂ : ℝ≥0) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
      (∫⁻ x, gainLI α (A.indicator 1) (B.indicator 1) x ∂pMeas P u) ≤
        K0 * (volume B + ε₂) * (volume A + ε₁) := by
    obtain ⟨U, hAU, hU_open, hU_vol⟩ :=
      A.exists_isOpen_lt_add hA_fin (ENNReal.coe_ne_zero.mpr hε₁.ne')
    obtain ⟨V, hBV, hV_open, hV_vol⟩ :=
      B.exists_isOpen_lt_add hB_fin (ENNReal.coe_ne_zero.mpr hε₂.ne')
    obtain ⟨ψU, hψU_p, hψU_mono, hψU_sup⟩ := exists_cc_iSup_eq_indicator hU_open
    obtain ⟨ψV, hψV_p, hψV_mono, hψV_sup⟩ := exists_cc_iSup_eq_indicator hV_open
    refine (lintegral_mono fun x ↦ inelasticGainLIntegral_mono α
      (fun w ↦ (hind hAU w).trans (hψU_sup w).symm.le)
      (fun w ↦ (hind hBV w).trans (hψV_sup w).symm.le) x).trans ?_
    rw [lintegral_gainLI_planeMeasure_iSup_diag
      (fun M ↦ (hψU_p M).1.measurable.ennreal_ofReal) hψU_mono
      (fun M ↦ (hψV_p M).1.measurable.ennreal_ofReal) hψV_mono]
    refine iSup_le fun M ↦ ?_
    obtain ⟨hUc, hUcs, hUnn⟩ := hψU_p M; obtain ⟨hVc, hVcs, hVnn⟩ := hψV_p M
    refine (gainOp_cc_planeMeasure_le hα0 hu hUc hVc hUcs hVcs hUnn hVnn).trans ?_
    have hIU : (∫⁻ w, ENNReal.ofReal (ψU M w)) ≤ volume A + ε₁ :=
      ((lintegral_mono fun w ↦ (le_iSup (fun N ↦ ENNReal.ofReal (ψU N w)) M).trans
        (hψU_sup w).le).trans_eq (lintegral_indicator_one hU_open.measurableSet)).trans hU_vol.le
    have hIV : (∫⁻ w, ENNReal.ofReal (ψV M w)) ≤ volume B + ε₂ :=
      ((lintegral_mono fun w ↦ (le_iSup (fun N ↦ ENNReal.ofReal (ψV N w)) M).trans
        (hψV_sup w).le).trans_eq (lintegral_indicator_one hV_open.measurableSet)).trans hV_vol.le
    exact mul_le_mul' (mul_le_mul_of_nonneg_left hIV (by simp)) hIU
  have hstep2 (ε₂ : ℝ≥0) (hε₂ : 0 < ε₂) :
      (∫⁻ x, gainLI α (A.indicator 1) (B.indicator 1) x ∂pMeas P u) ≤
        K0 * (volume B + ε₂) * volume A := by
    refine ennreal_le_mul_of_forall_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hB_fin, ENNReal.coe_ne_top⟩)) fun ε₁ hε₁ ↦ ?_
    exact hstep1 ε₁ ε₂ hε₁ hε₂
  rw [mul_comm (K0 * _), ← mul_assoc]
  refine ennreal_le_mul_of_forall_add (ENNReal.mul_ne_top hA_fin ENNReal.ofReal_ne_top)
    fun ε₂ hε₂ ↦ ?_
  calc (∫⁻ x, gainLI α (A.indicator 1) (B.indicator 1) x ∂pMeas P u)
      ≤ K0 * (volume B + ε₂) * volume A := hstep2 ε₂ hε₂
    _ = volume A * K0 * (volume B + ε₂) := by ring

private lemma lintegral_gainLI_simple_planeMeasure_le {α : ℝ} (hα0 : 0 < α) {P u : R3}
    (hu : u ≠ 0) (s₁ s₂ : SimpleFunc R3 ℝ≥0∞)
    (hs₁_top : ∀ w, s₁ w ≠ ⊤) (hs₂_top : ∀ w, s₂ w ≠ ⊤)
    (hs₁ : ∫⁻ w, s₁ w ≠ ⊤) (hs₂ : ∫⁻ w, s₂ w ≠ ⊤) :
    (∫⁻ x, gainLI α s₁ s₂ x ∂pMeas P u) ≤
      ENNReal.ofReal (Real.pi / restitutionBeta α) * (∫⁻ w, s₂ w) * (∫⁻ w, s₁ w) := by
  have hc_top (s : SimpleFunc R3 ℝ≥0∞) (hs_top : ∀ w, s w ≠ ⊤) {c : ℝ≥0∞} (hc : c ∈ s.range) :
      c ≠ ⊤ := by obtain ⟨w, rfl⟩ := SimpleFunc.mem_range.mp hc; exact hs_top w
  have hvol_fin (s : SimpleFunc R3 ℝ≥0∞) (hs_int : ∫⁻ w, s w ≠ ⊤) {c : ℝ≥0∞}
      (hc : c ∈ s.range) (hc0 : c ≠ 0) : volume (s ⁻¹' {c}) ≠ ⊤ := fun htop ↦ hs_int (by
    rw [SimpleFunc.lintegral_eq_lintegral]
    exact ENNReal.sum_eq_top.mpr ⟨c, hc, by rw [htop, ENNReal.mul_top hc0]⟩)
  have hsmulL (c : ℝ≥0∞) (hc : c ≠ ⊤) (F G : R3 → ℝ≥0∞) (x : R3) :
      gainLI α (fun w ↦ c * F w) G x = c * gainLI α F G x := by
    simp only [inelasticGainLIntegral_def]
    have hs (vStar : R3) : (∫⁻ n : S2, ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| *
        (c * F (preVStar α x vStar n.1)) * G (preV α x vStar n.1) ∂μS) =
      c * ∫⁻ n : S2, ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| * F (preVStar α x vStar n.1) *
        G (preV α x vStar n.1) ∂μS := by
      rw [← lintegral_const_mul' c _ hc]; exact lintegral_congr fun _ ↦ by ring
    simp_rw [hs]; rw [lintegral_const_mul' c _ hc, mul_left_comm]
  have hsmulR (c : ℝ≥0∞) (hc : c ≠ ⊤) (F G : R3 → ℝ≥0∞) (x : R3) :
      gainLI α F (fun w ↦ c * G w) x = c * gainLI α F G x := by
    simp only [inelasticGainLIntegral_def]
    have hs (vStar : R3) : (∫⁻ n : S2, ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| *
        F (preVStar α x vStar n.1) * (c * G (preV α x vStar n.1)) ∂μS) =
      c * ∫⁻ n : S2, ENNReal.ofReal |⟪x - vStar, n.1⟫_ℝ| * F (preVStar α x vStar n.1) *
        G (preV α x vStar n.1) ∂μS := by
      rw [← lintegral_const_mul' c _ hc]; exact lintegral_congr fun _ ↦ by ring
    simp_rw [hs]; rw [lintegral_const_mul' c _ hc, mul_left_comm]
  have hzero (F G : R3 → ℝ≥0∞) (hL : (∀ w, F w = 0) ∨ (∀ w, G w = 0)) (x : R3) :
      gainLI α F G x = 0 := by
    rcases hL with h0 | h0 <;> simp [inelasticGainLIntegral_def, h0]
  have h_finset_left {T : Finset ℝ≥0∞} {f : ℝ≥0∞ → R3 → ℝ≥0∞} (hf : ∀ c ∈ T, Measurable (f c))
      {G : R3 → ℝ≥0∞} (hG : Measurable G) (x : R3) :
      gainLI α (fun w ↦ ∑ c ∈ T, f c w) G x = ∑ c ∈ T, gainLI α (f c) G x := by
    classical induction T using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact hzero _ G (Or.inl fun _ ↦ rfl) x
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [gainLI_add_left α (hf a (Finset.mem_insert_self a s)) hG x,
        ih (fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))]
  have h_finset_right {T : Finset ℝ≥0∞} {f : ℝ≥0∞ → R3 → ℝ≥0∞} (hf : ∀ c ∈ T, Measurable (f c))
      {F : R3 → ℝ≥0∞} (hF : Measurable F) (x : R3) :
      gainLI α F (fun w ↦ ∑ c ∈ T, f c w) x = ∑ c ∈ T, gainLI α F (f c) x := by
    classical induction T using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact hzero F _ (Or.inr fun _ ↦ rfl) x
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [gainLI_add_right α hF (hf a (Finset.mem_insert_self a s)) x,
        ih (fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))]
  have hdecomp (s : SimpleFunc R3 ℝ≥0∞) (w : R3) :
      (s w : ℝ≥0∞) = ∑ c ∈ s.range, c * (s ⁻¹' {c}).indicator (1 : R3 → ℝ≥0∞) w := by
    rw [Finset.sum_eq_single (s w) (fun c _ hne ↦ by
      rw [Set.indicator_of_notMem (fun hm ↦ hne (Set.mem_singleton_iff.mp
        (Set.mem_preimage.mp hm)).symm), mul_zero])
      (fun h ↦ absurd (s.mem_range_self w) h), Set.indicator_of_mem (Set.mem_preimage.mpr rfl),
      Pi.one_apply, mul_one]
  have hs₁_eq : (s₁ : R3 → ℝ≥0∞) = fun w ↦ ∑ c ∈ s₁.range, c * (s₁ ⁻¹' {c}).indicator 1 w :=
    funext (hdecomp s₁)
  have hs₂_eq : (s₂ : R3 → ℝ≥0∞) = fun w ↦ ∑ d ∈ s₂.range, d * (s₂ ⁻¹' {d}).indicator 1 w :=
    funext (hdecomp s₂)
  let gterm (c d : ℝ≥0∞) (x : R3) :=
    c * d * gainLI α ((s₁ ⁻¹' {c}).indicator 1) ((s₂ ⁻¹' {d}).indicator 1) x
  have hL : (fun x ↦ gainLI α s₁ s₂ x) = fun x ↦ ∑ c ∈ s₁.range, ∑ d ∈ s₂.range, gterm c d x := by
    ext x
    have hm₁ : ∀ c ∈ s₁.range, Measurable (fun w ↦ c * (s₁ ⁻¹' {c}).indicator (1 : R3 → ℝ≥0∞) w) :=
      fun c _ ↦ measurable_const.mul (measurable_const.indicator (s₁.measurableSet_preimage {c}))
    have hm₂ : ∀ d ∈ s₂.range, Measurable (fun w ↦ d * (s₂ ⁻¹' {d}).indicator (1 : R3 → ℝ≥0∞) w) :=
      fun d _ ↦ measurable_const.mul (measurable_const.indicator (s₂.measurableSet_preimage {d}))
    have h1 := h_finset_left hm₁ (Finset.measurable_sum s₂.range hm₂) x
    rw [← hs₁_eq, ← hs₂_eq] at h1; rw [h1]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have h2 := h_finset_right hm₂ (hm₁ c hc) x
    rw [← hs₂_eq] at h2; rw [h2]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    dsimp only [gterm]
    rw [hsmulL c (hc_top s₁ hs₁_top hc), hsmulR d (hc_top s₂ hs₂_top hd)]; ring
  have hgm (c d : ℝ≥0∞) : Measurable (gterm c d) := measurable_const.mul
    (measurable_inelasticGainLIntegral α (measurable_const.indicator (s₁.measurableSet_preimage
      {c})) (measurable_const.indicator (s₂.measurableSet_preimage {d})))
  rw [hL, lintegral_finsetSum' s₁.range (fun c _ ↦ (Finset.measurable_sum s₂.range
    fun d _ ↦ hgm c d).aemeasurable)]
  simp_rw [lintegral_finsetSum s₂.range (fun d _ ↦ hgm _ d)]
  have hterm (c d : ℝ≥0∞) : (∫⁻ x, gterm c d x ∂pMeas P u) = c * d *
      ∫⁻ x, gainLI α ((s₁ ⁻¹' {c}).indicator 1) ((s₂ ⁻¹' {d}).indicator 1) x ∂pMeas P u :=
    lintegral_const_mul _ (measurable_inelasticGainLIntegral α
      (measurable_const.indicator (s₁.measurableSet_preimage _))
      (measurable_const.indicator (s₂.measurableSet_preimage _)))
  simp_rw [hterm]
  rw [SimpleFunc.lintegral_eq_lintegral, SimpleFunc.lintegral_eq_lintegral]
  change ∑ c ∈ s₁.range, ∑ d ∈ s₂.range, c * d * _ ≤
    ENNReal.ofReal (Real.pi / restitutionBeta α) *
      (∑ d ∈ s₂.range, d * volume (s₂ ⁻¹' {d})) * (∑ c ∈ s₁.range, c * volume (s₁ ⁻¹' {c}))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc0; · simp
  rcases eq_or_ne d 0 with rfl | hd0; · simp
  have h1 := lintegral_gainLI_indicator_planeMeasure_le hα0 hu
    (hvol_fin s₁ hs₁ hc hc0) (hvol_fin s₂ hs₂ hd hd0) (P := P)
  refine (mul_le_mul_of_nonneg_left h1 (by simp)).trans_eq (by ring)

/-- Uniform affine-plane upper bound for the extended-nonnegative gain operator (`π / β` form):
`∫⁻ x, gainLI α F G x ∂(planeMeasure P u) ≤ ofReal (π / restitutionBeta α) * (∫⁻ G) * (∫⁻ F)`. -/
theorem lintegral_inelasticGainLIntegral_planeMeasure_le_div_beta {α : ℝ} (hα0 : 0 < α)
    {P u : R3} (hu : u ≠ 0) {F G : R3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ x, inelasticGainLIntegral α F G x ∂planeMeasure P u) ≤
      ENNReal.ofReal (Real.pi / restitutionBeta α) * (∫⁻ w, G w) * (∫⁻ w, F w) := by
  let trunc : (R3 → ℝ≥0∞) → ℕ → R3 → ℝ≥0∞ := fun H k w ↦
    (ball (0 : R3) k).indicator (fun z ↦ min (H z) k) w
  have htrunc_meas {H : R3 → ℝ≥0∞} (hH : Measurable H) (k : ℕ) : Measurable (trunc H k) :=
    (hH.min measurable_const).indicator measurableSet_ball
  have htrunc_mono (H : R3 → ℝ≥0∞) : Monotone (trunc H) := fun i j hij w ↦ by
    dsimp only [trunc]
    by_cases hi : w ∈ ball (0 : R3) i
    · have hj : w ∈ ball (0 : R3) j := ball_subset_ball (Nat.cast_le.mpr hij) hi
      rw [Set.indicator_of_mem hi, Set.indicator_of_mem hj]
      exact min_le_min le_rfl (Nat.cast_le.mpr hij)
    · rw [Set.indicator_of_notMem hi]; exact bot_le
  have htrunc_iSup (H : R3 → ℝ≥0∞) (w : R3) : ⨆ k : ℕ, trunc H k w = H w := by
    refine le_antisymm (iSup_le fun k ↦ ?_) ?_
    · by_cases hk : w ∈ ball (0 : R3) k
      · rw [show trunc H k w = min (H w) k from Set.indicator_of_mem hk _]; exact min_le_left _ _
      · rw [show trunc H k w = 0 from Set.indicator_of_notMem hk _]; exact bot_le
    · obtain ⟨k₀, hk₀⟩ := exists_nat_gt ‖w‖
      by_cases htop : H w = ⊤
      · rw [htop, ← ENNReal.iSup_natCast]
        refine iSup_le fun n ↦ le_iSup_of_le (max n k₀) ?_
        have hw_ball : w ∈ ball (0 : R3) (max n k₀ : ℕ) := by
          rw [mem_ball, dist_zero_right]
          exact hk₀.trans_le (Nat.cast_le.mpr (le_max_right n k₀))
        dsimp only [trunc]; rw [Set.indicator_of_mem hw_ball, htop, min_top_left]
        exact_mod_cast le_max_left n k₀
      · obtain ⟨k₁, hk₁⟩ := ENNReal.exists_nat_gt htop
        have hw_ball : w ∈ ball (0 : R3) (max k₁ k₀ : ℕ) := by
          rw [mem_ball, dist_zero_right]
          exact hk₀.trans_le (Nat.cast_le.mpr (le_max_right k₁ k₀))
        have hle : H w ≤ (max k₁ k₀ : ℕ) := hk₁.le.trans (Nat.cast_le.mpr (le_max_left k₁ k₀))
        exact le_iSup_of_le (max k₁ k₀) (by
          dsimp only [trunc]; rw [Set.indicator_of_mem hw_ball, min_eq_left hle])
  have htrunc_le (H : R3 → ℝ≥0∞) (k : ℕ) (w : R3) : trunc H k w ≤ H w := by
    rw [← htrunc_iSup H w]; exact le_iSup (fun n ↦ trunc H n w) k
  have htrunc_fin (H : R3 → ℝ≥0∞) (k : ℕ) : ∫⁻ w, trunc H k w ≠ ⊤ := by
    have hle : (∫⁻ w, trunc H k w) ≤ (k : ℝ≥0∞) * volume (ball (0 : R3) k) := by
      rw [← setLIntegral_const, ← lintegral_indicator measurableSet_ball]
      refine lintegral_mono fun w ↦ ?_
      by_cases hk : w ∈ ball (0 : R3) k <;> simp [trunc, hk]
    exact (hle.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_ne_top k).lt_top
      measure_ball_lt_top)).ne
  have htrunc_bd (k : ℕ) :
      (∫⁻ x, gainLI α (trunc F k) (trunc G k) x ∂pMeas P u) ≤
        ENNReal.ofReal (Real.pi / restitutionBeta α) * (∫⁻ w, trunc G k w) *
          (∫⁻ w, trunc F k w) := by
    let s₁ := SimpleFunc.eapprox (trunc F k); let s₂ := SimpleFunc.eapprox (trunc G k)
    have hs₁_fin (N : ℕ) : ∫⁻ w, s₁ N w ≠ ⊤ := by
      rw [SimpleFunc.lintegral_eq_lintegral]
      exact ((lintegral_eapprox_le_lintegral (htrunc_meas hF k) N).trans_lt
        (htrunc_fin F k).lt_top).ne
    have hs₂_fin (N : ℕ) : ∫⁻ w, s₂ N w ≠ ⊤ := by
      rw [SimpleFunc.lintegral_eq_lintegral]
      exact ((lintegral_eapprox_le_lintegral (htrunc_meas hG k) N).trans_lt
        (htrunc_fin G k).lt_top).ne
    rw [show trunc F k = fun w ↦ ⨆ N, s₁ N w from
        (funext (SimpleFunc.iSup_eapprox_apply (htrunc_meas hF k))).symm,
      show trunc G k = fun w ↦ ⨆ N, s₂ N w from
        (funext (SimpleFunc.iSup_eapprox_apply (htrunc_meas hG k))).symm,
      lintegral_gainLI_planeMeasure_iSup_diag (fun N ↦ (s₁ N).measurable)
        (SimpleFunc.monotone_eapprox _) (fun N ↦ (s₂ N).measurable) (SimpleFunc.monotone_eapprox _)]
    refine iSup_le fun N ↦ (lintegral_gainLI_simple_planeMeasure_le hα0 hu (s₁ N) (s₂ N)
      (fun w ↦ (SimpleFunc.eapprox_lt_top _ N w).ne)
      (fun w ↦ (SimpleFunc.eapprox_lt_top _ N w).ne) (hs₁_fin N) (hs₂_fin N)).trans ?_
    have hle_eapp {H : R3 → ℝ≥0∞} (hH : Measurable H) :
        (∫⁻ w, SimpleFunc.eapprox H N w) ≤ ∫⁻ w, ⨆ M, SimpleFunc.eapprox H M w := by
      rw [SimpleFunc.lintegral_eq_lintegral]
      exact (lintegral_eapprox_le_lintegral hH N).trans
        (lintegral_mono fun w ↦ by rw [SimpleFunc.iSup_eapprox_apply hH])
    exact mul_le_mul' (mul_le_mul_of_nonneg_left (hle_eapp (htrunc_meas hG k)) (by simp))
      (hle_eapp (htrunc_meas hF k))
  rw [show F = fun w ↦ ⨆ k, trunc F k w from funext fun w ↦ (htrunc_iSup F w).symm,
    show G = fun w ↦ ⨆ k, trunc G k w from funext fun w ↦ (htrunc_iSup G w).symm,
    lintegral_gainLI_planeMeasure_iSup_diag (htrunc_meas hF) (htrunc_mono F)
      (htrunc_meas hG) (htrunc_mono G)]
  refine iSup_le fun k ↦ (htrunc_bd k).trans ?_
  gcongr with w
  · exact (htrunc_le G k w).trans_eq (htrunc_iSup G w).symm
  · exact (htrunc_le F k w).trans_eq (htrunc_iSup F w).symm

/-- Uniform affine-plane upper bound for the extended-nonnegative gain operator (`2π` form):
`∫⁻ x, gainLI α F G x ∂(planeMeasure P u) ≤ ofReal (2π) * (∫⁻ G) * (∫⁻ F)`. -/
theorem lintegral_inelasticGainLIntegral_planeMeasure_le {α : ℝ} (hα0 : 0 < α)
    {P u : R3} (hu : u ≠ 0) {F G : R3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ x, inelasticGainLIntegral α F G x ∂planeMeasure P u) ≤
      ENNReal.ofReal (2 * Real.pi) * (∫⁻ w, G w) * (∫⁻ w, F w) := by
  refine (lintegral_inelasticGainLIntegral_planeMeasure_le_div_beta hα0 hu hF hG).trans ?_
  have hβ_half : 1 / 2 < restitutionBeta α := half_lt_restitutionBeta hα0
  have hβ_pos : 0 < restitutionBeta α := by linarith
  gcongr; rw [div_le_iff₀ hβ_pos]; nlinarith [Real.pi_pos]

/-- Plane integrability of `inelasticGainOp α f g` on `planeMeasure P u` for nonnegative
`f, g ∈ L¹(ℝ³)`. -/
theorem integrable_inelasticGainOp_planeMeasure {α : ℝ} (hα0 : 0 < α) {P u : R3} (hu : u ≠ 0)
    {f g : R3 → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ w, 0 ≤ f w) (hg_nn : ∀ w, 0 ≤ g w)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume) :
    Integrable (inelasticGainOp α f g) (planeMeasure P u) := by
  let B : ℝ≥0∞ := ENNReal.ofReal (Real.pi / restitutionBeta α) *
    (∫⁻ w, ENNReal.ofReal (g w)) * (∫⁻ w, ENNReal.ofReal (f w))
  have hB : B < ⊤ := by
    dsimp only [B]; rw [← ofReal_gain_integrals_eq hf_int hg_int hf_nn hg_nn
      (div_nonneg Real.pi_pos.le (by linarith [half_lt_restitutionBeta hα0]))]
    exact ENNReal.ofReal_lt_top
  simpa only [mul_one] using integrable_inelasticGainOp_mul_of_lintegral_le (α := α)
    (μ := pMeas P u) (B := B) measurable_const (fun _ ↦ zero_le_one) hf_meas hg_meas hf_nn hg_nn
    hB (by
      simp only [ENNReal.ofReal_one, mul_one]
      exact lintegral_inelasticGainLIntegral_planeMeasure_le_div_beta hα0 hu
        hf_meas.ennreal_ofReal hg_meas.ennreal_ofReal)

/-- Affine-plane upper bound for the Bochner gain operator (`π / β` form):
`∫ x, inelasticGainOp α f g x ∂(planeMeasure P u) ≤ (π / restitutionBeta α) * (∫ g) * (∫ f)`. -/
theorem integral_inelasticGainOp_planeMeasure_le_div_beta {α : ℝ} (hα0 : 0 < α)
    {P u : R3} (hu : u ≠ 0) {f g : R3 → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ w, 0 ≤ f w) (hg_nn : ∀ w, 0 ≤ g w)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume) :
    (∫ x, inelasticGainOp α f g x ∂planeMeasure P u) ≤
      (Real.pi / restitutionBeta α) * (∫ w, g w) * (∫ w, f w) := by
  have hβ_pos : 0 < restitutionBeta α := by linarith [half_lt_restitutionBeta hα0]
  simpa only [mul_one] using integral_inelasticGainOp_mul_le_of_lintegral_le (μ := pMeas P u)
    (φ := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ zero_le_one) hf_meas hg_meas hf_nn hg_nn
    hf_int hg_int (div_nonneg Real.pi_pos.le hβ_pos.le) (by
      simp only [ENNReal.ofReal_one, mul_one]
      exact lintegral_inelasticGainLIntegral_planeMeasure_le_div_beta hα0 hu
        hf_meas.ennreal_ofReal hg_meas.ennreal_ofReal)

/-- Affine-plane upper bound for the Bochner gain operator (`2π` form):
`∫ x, inelasticGainOp α f g x ∂(planeMeasure P u) ≤ 2π * (∫ g) * (∫ f)`. -/
theorem integral_inelasticGainOp_planeMeasure_le {α : ℝ} (hα0 : 0 < α)
    {P u : R3} (hu : u ≠ 0) {f g : R3 → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ w, 0 ≤ f w) (hg_nn : ∀ w, 0 ≤ g w)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume) :
    (∫ x, inelasticGainOp α f g x ∂planeMeasure P u) ≤
      2 * Real.pi * (∫ w, g w) * (∫ w, f w) := by
  have hβ_half : 1 / 2 < restitutionBeta α := half_lt_restitutionBeta hα0
  have hβ_pos : 0 < restitutionBeta α := by linarith
  have hpi : Real.pi / restitutionBeta α ≤ 2 * Real.pi := by
    rw [div_le_iff₀ hβ_pos]; nlinarith [Real.pi_pos]
  exact (integral_inelasticGainOp_planeMeasure_le_div_beta hα0 hu hf_meas hg_meas hf_nn hg_nn
    hf_int hg_int).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpi (integral_nonneg hg_nn)) (integral_nonneg hf_nn))

/-- Diagonal affine-plane bound (`\label{Q+_E_estimate}`):
`∫ x, inelasticGainOp α f f x ∂(planeMeasure P u) ≤ 2π ‖f‖_{1,0}²`. -/
theorem integral_inelasticGainOp_self_planeMeasure_le {α : ℝ} (hα0 : 0 < α)
    {P u : R3} (hu : u ≠ 0) {f : R3 → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ w, 0 ≤ f w)
    (hf_int : Integrable f volume) :
    (∫ x, inelasticGainOp α f f x ∂planeMeasure P u) ≤
      2 * Real.pi * weightedLpNorm 1 0 f ^ 2 := by
  have hle := integral_inelasticGainOp_planeMeasure_le (P := P) hα0 hu hf_meas hf_meas
    hf_nn hf_nn hf_int hf_int
  rwa [weightedLpNorm_one_zero_eq_integral hf_nn hf_int, sq, ← mul_assoc]

private lemma slice_sub_le {α : ℝ} (hα0 : 0 < α) {P u : R3} (hu : u ≠ 0) {f₁ f₂ g₁ g₂ : R3 → ℝ}
    (hf1 : Measurable f₁) (hf2 : Measurable f₂) (hg1 : Measurable g₁) (hg2 : Measurable g₂)
    (hf1_nn : ∀ w, 0 ≤ f₁ w) (hf2_nn : ∀ w, 0 ≤ f₂ w)
    (hg1_nn : ∀ w, 0 ≤ g₁ w) (hg2_nn : ∀ w, 0 ≤ g₂ w)
    (hf1_int : Integrable f₁ volume) (hf2_int : Integrable f₂ volume)
    (hg1_int : Integrable g₁ volume) (hg2_int : Integrable g₂ volume) :
    |(∫ x, gainOp α f₁ g₁ x ∂pMeas P u) - ∫ x, gainOp α f₂ g₂ x ∂pMeas P u| ≤
      2 * Real.pi * ((∫ w, g₁ w) * (∫ w, |f₁ w - f₂ w|) + (∫ w, |g₁ w - g₂ w|) * (∫ w, f₂ w)) := by
  have hint1 := integrable_inelasticGainOp_planeMeasure (P := P) hα0 hu hf1 hg1 hf1_nn hg1_nn
    hf1_int hg1_int
  have hint2 := integrable_inelasticGainOp_planeMeasure (P := P) hα0 hu hf2 hg2 hf2_nn hg2_nn
    hf2_int hg2_int
  have hdf_m : Measurable (fun w ↦ |f₁ w - f₂ w|) := continuous_abs.measurable.comp (hf1.sub hf2)
  have hdg_m : Measurable (fun w ↦ |g₁ w - g₂ w|) := continuous_abs.measurable.comp (hg1.sub hg2)
  have hdf_int : Integrable (fun w ↦ |f₁ w - f₂ w|) volume := (hf1_int.sub hf2_int).abs
  have hdg_int : Integrable (fun w ↦ |g₁ w - g₂ w|) volume := (hg1_int.sub hg2_int).abs
  have hint3 := integrable_inelasticGainOp_planeMeasure (P := P) hα0 hu hdf_m hg1
    (fun _ ↦ abs_nonneg _) hg1_nn hdf_int hg1_int
  have hint4 := integrable_inelasticGainOp_planeMeasure (P := P) hα0 hu hf2 hdg_m
    hf2_nn (fun _ ↦ abs_nonneg _) hf2_int hdg_int
  have hae (A B : R3 → ℝ) (hA : Measurable A) (hB : Measurable B)
      (hAnn : ∀ w, 0 ≤ A w) (hBnn : ∀ w, 0 ≤ B w) (hAi : Integrable A volume)
      (hBi : Integrable B volume) : ∀ᵐ x ∂pMeas P u,
        gainLI α (fun w ↦ ENNReal.ofReal (A w)) (fun w ↦ ENNReal.ofReal (B w)) x < ⊤ :=
    ae_lt_top (measurable_inelasticGainLIntegral α hA.ennreal_ofReal hB.ennreal_ofReal)
      ((lintegral_inelasticGainLIntegral_planeMeasure_le hα0 hu hA.ennreal_ofReal
        hB.ennreal_ofReal).trans_lt (by
          rw [← ofReal_gain_integrals_eq hAi hBi hAnn hBnn (by positivity)]
          exact ENNReal.ofReal_lt_top)).ne
  have hae_sub : ∀ᵐ x ∂pMeas P u, |gainOp α f₁ g₁ x - gainOp α f₂ g₂ x| ≤
      gainOp α (fun w ↦ |f₁ w - f₂ w|) g₁ x + gainOp α f₂ (fun w ↦ |g₁ w - g₂ w|) x := by
    filter_upwards [hae f₁ g₁ hf1 hg1 hf1_nn hg1_nn hf1_int hg1_int,
      hae f₂ g₂ hf2 hg2 hf2_nn hg2_nn hf2_int hg2_int,
      hae (fun w ↦ |f₁ w - f₂ w|) g₁ hdf_m hg1 (fun _ ↦ abs_nonneg _) hg1_nn hdf_int hg1_int,
      hae f₂ (fun w ↦ |g₁ w - g₂ w|) hf2 hdg_m hf2_nn (fun _ ↦ abs_nonneg _)
        hf2_int hdg_int] with x h1 h2 h3 h4
    let F₁ := fun w ↦ ENNReal.ofReal (f₁ w); let F₂ := fun w ↦ ENNReal.ofReal (f₂ w)
    let G₁ := fun w ↦ ENNReal.ofReal (g₁ w); let G₂ := fun w ↦ ENNReal.ofReal (g₂ w)
    let dF := fun w ↦ ENNReal.ofReal |f₁ w - f₂ w|; let dG := fun w ↦ ENNReal.ofReal |g₁ w - g₂ w|
    have hF₁₂ : ∀ w, F₁ w ≤ F₂ w + dF w := fun w ↦ by
      rw [← ENNReal.ofReal_add (hf2_nn w) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (f₁ w - f₂ w)])
    have hF₂₁ : ∀ w, F₂ w ≤ F₁ w + dF w := fun w ↦ by
      rw [← ENNReal.ofReal_add (hf1_nn w) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (f₁ w - f₂ w)])
    have hG₁₂ : ∀ w, G₁ w ≤ G₂ w + dG w := fun w ↦ by
      rw [← ENNReal.ofReal_add (hg2_nn w) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (g₁ w - g₂ w)])
    have hG₂₁ : ∀ w, G₂ w ≤ G₁ w + dG w := fun w ↦ by
      rw [← ENNReal.ofReal_add (hg1_nn w) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (g₁ w - g₂ w)])
    have h12 : gainLI α F₁ G₁ x ≤ gainLI α F₂ G₂ x + (gainLI α dF G₁ x + gainLI α F₂ dG x) := by
      calc gainLI α F₁ G₁ x ≤ gainLI α (fun w ↦ F₂ w + dF w) G₁ x :=
            inelasticGainLIntegral_mono α hF₁₂ (fun _ ↦ le_rfl) x
        _ = gainLI α F₂ G₁ x + gainLI α dF G₁ x :=
            gainLI_add_left α hf2.ennreal_ofReal hg1.ennreal_ofReal x
        _ ≤ gainLI α F₂ (fun w ↦ G₂ w + dG w) x + gainLI α dF G₁ x := by
            gcongr; exact inelasticGainLIntegral_mono α (fun _ ↦ le_rfl) hG₁₂ x
        _ = (gainLI α F₂ G₂ x + gainLI α F₂ dG x) + gainLI α dF G₁ x := by
            rw [gainLI_add_right α hf2.ennreal_ofReal hg2.ennreal_ofReal x]
        _ = _ := by ac_rfl
    have h21 : gainLI α F₂ G₂ x ≤ gainLI α F₁ G₁ x + (gainLI α dF G₁ x + gainLI α F₂ dG x) := by
      calc gainLI α F₂ G₂ x ≤ gainLI α F₂ (fun w ↦ G₁ w + dG w) x :=
            inelasticGainLIntegral_mono α (fun _ ↦ le_rfl) hG₂₁ x
        _ = gainLI α F₂ G₁ x + gainLI α F₂ dG x :=
            gainLI_add_right α hf2.ennreal_ofReal hg1.ennreal_ofReal x
        _ ≤ gainLI α (fun w ↦ F₁ w + dF w) G₁ x + gainLI α F₂ dG x := by
            gcongr; exact inelasticGainLIntegral_mono α hF₂₁ (fun _ ↦ le_rfl) x
        _ = (gainLI α F₁ G₁ x + gainLI α dF G₁ x) + gainLI α F₂ dG x := by
            rw [gainLI_add_left α hf1.ennreal_ofReal hg1.ennreal_ofReal x]
        _ = _ := by ac_rfl
    rw [inelasticGainOp_eq_toReal_inelasticGainLIntegral α hf1 hg1 hf1_nn hg1_nn x,
      inelasticGainOp_eq_toReal_inelasticGainLIntegral α hf2 hg2 hf2_nn hg2_nn x,
      inelasticGainOp_eq_toReal_inelasticGainLIntegral α hdf_m hg1 (fun _ ↦ abs_nonneg _) hg1_nn x,
      inelasticGainOp_eq_toReal_inelasticGainLIntegral α hf2 hdg_m hf2_nn (fun _ ↦ abs_nonneg _) x]
    have htoR {A B C D : ℝ≥0∞} (hB : B < ⊤) (hC : C < ⊤) (hD : D < ⊤)
        (hle : A ≤ B + (C + D)) : A.toReal ≤ B.toReal + (C.toReal + D.toReal) := by
      have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hB.ne,
        ENNReal.add_ne_top.mpr ⟨hC.ne, hD.ne⟩⟩) hle
      rwa [ENNReal.toReal_add hB.ne (ENNReal.add_ne_top.mpr ⟨hC.ne, hD.ne⟩),
        ENNReal.toReal_add hC.ne hD.ne] at he
    exact abs_sub_le_iff.mpr ⟨by linarith [htoR h2 h3 h4 h12], by linarith [htoR h1 h3 h4 h21]⟩
  calc |(∫ x, gainOp α f₁ g₁ x ∂pMeas P u) - ∫ x, gainOp α f₂ g₂ x ∂pMeas P u|
      = |∫ x, (gainOp α f₁ g₁ x - gainOp α f₂ g₂ x) ∂pMeas P u| := by
        rw [← integral_sub hint1 hint2]
    _ ≤ ∫ x, |gainOp α f₁ g₁ x - gainOp α f₂ g₂ x| ∂pMeas P u := abs_integral_le_integral_abs
    _ ≤ ∫ x, (gainOp α (fun w ↦ |f₁ w - f₂ w|) g₁ x +
          gainOp α f₂ (fun w ↦ |g₁ w - g₂ w|) x) ∂pMeas P u :=
        integral_mono_ae (hint1.sub hint2).abs (hint3.add hint4) hae_sub
    _ = (∫ x, gainOp α (fun w ↦ |f₁ w - f₂ w|) g₁ x ∂pMeas P u) +
          (∫ x, gainOp α f₂ (fun w ↦ |g₁ w - g₂ w|) x ∂pMeas P u) := integral_add hint3 hint4
    _ ≤ 2 * Real.pi * (∫ w, g₁ w) * (∫ w, |f₁ w - f₂ w|) +
          2 * Real.pi * (∫ w, |g₁ w - g₂ w|) * (∫ w, f₂ w) := add_le_add
        (integral_inelasticGainOp_planeMeasure_le hα0 hu hdf_m hg1 (fun _ ↦ abs_nonneg _)
          hg1_nn hdf_int hg1_int)
        (integral_inelasticGainOp_planeMeasure_le hα0 hu hf2 hdg_m hf2_nn (fun _ ↦ abs_nonneg _)
          hf2_int hdg_int)
    _ = _ := by ring

/-- Gaussian plane approximation convergence (`\label{lim_int_Q+}`): for all `0 < α`, `u ≠ 0`,
and nonnegative `f, g ∈ L¹(ℝ³)`, `∫ x, planeGaussianApprox j P u x * inelasticGainOp α f g x`
converges to `∫ x, inelasticGainOp α f g x ∂(planeMeasure P u)`. -/
theorem tendsto_integral_planeGaussianApprox_mul_inelasticGainOp_atTop {α : ℝ} (hα0 : 0 < α)
    {P u : R3} (hu : u ≠ 0) {f g : R3 → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ w, 0 ≤ f w) (hg_nn : ∀ w, 0 ≤ g w)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume) :
    Tendsto (fun j : ℝ ↦ ∫ x, planeGaussianApprox j P u x * inelasticGainOp α f g x)
      atTop (𝓝 (∫ x, inelasticGainOp α f g x ∂planeMeasure P u)) := by
  let û : R3 := ‖u‖⁻¹ • u; let φ : ℝ → ℝ := fun s ↦ ∫ x, gainOp α f g x ∂pMeas (P + s • û) u
  have hφ_bd : ∀ s : ℝ, |φ s| ≤ 2 * Real.pi * (∫ w, g w) * (∫ w, f w) := fun s ↦ by
    rw [abs_of_nonneg (integral_nonneg (inelasticGainOp_nonneg α hf_nn hg_nn))]
    exact integral_inelasticGainOp_planeMeasure_le hα0 hu hf_meas hg_meas hf_nn hg_nn hf_int hg_int
  have hcc (h : R3 → ℝ) (hh_nn : ∀ w, 0 ≤ h w) (hh_int : Integrable h volume) {ε : ℝ} (hε : 0 < ε) :
      ∃ φ₀ : R3 → ℝ, Continuous φ₀ ∧ HasCompactSupport φ₀ ∧ (∀ w, 0 ≤ φ₀ w) ∧
        Integrable φ₀ volume ∧ (∫ w, |h w - φ₀ w|) ≤ ε := by
    obtain ⟨g₀, hg₀_cs, hg₀_sub, hg₀_cont, hg₀_int⟩ :=
      hh_int.exists_hasCompactSupport_integral_sub_le hε
    let φ₀ : R3 → ℝ := fun w ↦ max (g₀ w) 0
    have hφ₀_cs : HasCompactSupport φ₀ := HasCompactSupport.of_support_subset_isCompact
      hg₀_cs.isCompact fun w hw ↦ subset_tsupport _ fun h0 ↦ hw (by simp [φ₀, h0])
    have hφ₀_int : Integrable φ₀ volume :=
      (hg₀_cont.max continuous_const).integrable_of_hasCompactSupport hφ₀_cs (μ := volume)
    refine ⟨φ₀, hg₀_cont.max continuous_const, hφ₀_cs, fun _ ↦ le_max_right _ 0, hφ₀_int, ?_⟩
    refine (integral_mono ((hh_int.sub hφ₀_int).abs) (hh_int.sub hg₀_int).norm fun w ↦ ?_).trans
      hg₀_sub
    have h1 := abs_max_sub_max_le_abs (h w) (g₀ w) 0
    rw [max_eq_left (hh_nn w)] at h1; exact h1.trans_eq (Real.norm_eq_abs _).symm
  have hφ_cont : Continuous φ := by
    let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have happrox (k : ℕ) : ∃ fₖ gₖ : R3 → ℝ,
        Continuous fₖ ∧ HasCompactSupport fₖ ∧ (∀ w, 0 ≤ fₖ w) ∧ Integrable fₖ volume ∧
          (∫ w, |f w - fₖ w|) ≤ δ k ∧
        Continuous gₖ ∧ HasCompactSupport gₖ ∧ (∀ w, 0 ≤ gₖ w) ∧ Integrable gₖ volume ∧
          (∫ w, |g w - gₖ w|) ≤ δ k := by
      obtain ⟨fₖ, h1, h2, h3, h4, h5⟩ := hcc f hf_nn hf_int (by positivity : 0 < δ k)
      obtain ⟨gₖ, g1, g2, g3, g4, g5⟩ := hcc g hg_nn hg_int (by positivity : 0 < δ k)
      exact ⟨fₖ, gₖ, h1, h2, h3, h4, h5, g1, g2, g3, g4, g5⟩
    choose fₖ gₖ hf_c hf_cs hf_nn_k hf_int_k hf_err hg_c hg_cs hg_nn_k hg_int_k hg_err using happrox
    let φₖ : ℕ → ℝ → ℝ := fun k s ↦ ∫ x, gainOp α (fₖ k) (gₖ k) x ∂pMeas (P + s • û) u
    have hφₖ_cont (k : ℕ) : Continuous (φₖ k) := by
      obtain ⟨hc, hcs, _⟩ := gainOp_cc_properties hα0 (hf_c k) (hg_c k) (hf_cs k) (hg_cs k)
        (hf_nn_k k) (hg_nn_k k)
      exact (cc_slice_continuous_and_bounded hu hc hcs
        (inelasticGainOp_nonneg α (hf_nn_k k) (hg_nn_k k))).1
    have h_unif : TendstoUniformly φₖ φ atTop := by
      rw [Metric.tendstoUniformly_iff]; intro ε hε
      let C := 2 * Real.pi * ((∫ w, g w) + ((∫ w, f w) + 1))
      have hC_pos : 0 < C := by
        have hg0 : 0 ≤ ∫ w, g w := integral_nonneg hg_nn
        have hf0 : 0 ≤ ∫ w, f w := integral_nonneg hf_nn
        positivity
      obtain ⟨K, hK⟩ := exists_nat_gt (C / ε)
      refine eventually_atTop.mpr ⟨K, fun k hk s ↦ ?_⟩
      have hfk_bd : (∫ w, fₖ k w) ≤ (∫ w, f w) + 1 := by
        have h1 : |∫ w, (fₖ k w - f w)| ≤ ∫ w, |f w - fₖ k w| :=
          abs_integral_le_integral_abs.trans_eq
            (integral_congr_ae (ae_of_all _ fun w ↦ abs_sub_comm _ _))
        rw [integral_sub (hf_int_k k) hf_int] at h1
        have hδ1 : δ k ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        have hf0 : 0 ≤ ∫ w, f w := integral_nonneg hf_nn
        linarith [abs_sub_le_iff.mp (h1.trans (hf_err k))]
      have hdiff := slice_sub_le hα0 hu hf_meas (hf_c k).measurable hg_meas (hg_c k).measurable
        hf_nn (hf_nn_k k) hg_nn (hg_nn_k k) hf_int (hf_int_k k) hg_int (hg_int_k k) (P := P + s • û)
      have herr : 2 * Real.pi * ((∫ w, g w) * (∫ w, |f w - fₖ k w|) +
            (∫ w, |g w - gₖ k w|) * (∫ w, fₖ k w)) ≤ C * δ k := by
        have h1 := mul_le_mul_of_nonneg_left (hf_err k) (integral_nonneg (μ := volume) hg_nn)
        have h2 := mul_le_mul (hg_err k) hfk_bd (integral_nonneg (μ := volume) (hf_nn_k k))
          (by positivity : 0 ≤ δ k)
        nlinarith [Real.pi_pos]
      have hCδ : C * δ k < ε := by
        have hK' : C / ε < (k : ℝ) + 1 := hK.trans_le (by exact_mod_cast hk.trans (Nat.le_succ _))
        rw [div_lt_iff₀ hε] at hK'
        calc C * δ k = C / ((k : ℝ) + 1) := by dsimp only [δ]; ring
          _ < ε := (div_lt_iff₀ (by positivity)).mpr (by linarith)
      have hres : |φₖ k s - φ s| < ε := by
        dsimp only [φₖ, φ]; rw [abs_sub_comm]
        exact (hdiff.trans herr).trans_lt hCδ
      rwa [Real.dist_eq, abs_sub_comm]
    exact h_unif.continuous (Frequently.of_forall hφₖ_cont)
  have hlim : Tendsto (fun j : ℝ ↦ ∫ s : ℝ, Real.sqrt (j / Real.pi) * Real.exp (-j * s ^ 2) * φ s)
      atTop (𝓝 (∫ x, gainOp α f g x ∂pMeas P u)) := by
    simpa [φ] using
      tendsto_integral_mul_gaussian_atTop hφ_cont.measurable hφ_bd hφ_cont.continuousAt
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun j hj ↦ ?_⟩)
  have hj_pos : 0 < j := by linarith
  have hD_int : Integrable (fun x : R3 ↦ planeGaussianApprox j P u x * gainOp α f g x) volume := by
    have hmul := integrable_inelasticGainOp_mul_of_lintegral_le (μ := volume)
      (continuous_planeGaussianApprox j P u).measurable
      (fun x ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      hf_meas hg_meas hf_nn hg_nn (by
        rw [← ofReal_gain_integrals_eq hf_int hg_int hf_nn hg_nn
          (div_nonneg Real.pi_pos.le (by linarith [half_lt_restitutionBeta hα0]))]
        exact ENNReal.ofReal_lt_top)
      (lintegral_inelasticGainLIntegral_mul_planeGaussianApprox_le hα0 hu hj_pos
        hf_meas.ennreal_ofReal hg_meas.ennreal_ofReal)
    exact hmul.congr (ae_of_all _ fun x ↦ by ring)
  exact (integral_planeGaussianApprox_mul_eq hu hj_pos hD_int).symm

/-- Natural-number index version of
`tendsto_integral_planeGaussianApprox_mul_inelasticGainOp_atTop`. -/
theorem tendsto_integral_planeGaussianApprox_mul_inelasticGainOp_nat_atTop {α : ℝ} (hα0 : 0 < α)
    {P u : R3} (hu : u ≠ 0) {f g : R3 → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ w, 0 ≤ f w) (hg_nn : ∀ w, 0 ≤ g w)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume) :
    Tendsto (fun j : ℕ ↦ ∫ x, planeGaussianApprox (j : ℝ) P u x * inelasticGainOp α f g x)
      atTop (𝓝 (∫ x, inelasticGainOp α f g x ∂planeMeasure P u)) :=
  (tendsto_integral_planeGaussianApprox_mul_inelasticGainOp_atTop hα0 hu hf_meas hg_meas hf_nn hg_nn
    hf_int hg_int).comp tendsto_natCast_atTop_atTop

end Papers.arxiv_2406_15077
end
