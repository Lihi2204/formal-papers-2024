module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Bonet, "Ces\`aro operators on the
   space of analytic functions with logarithmic growth", arXiv:2409.11371,
   https://arxiv.org/abs/2409.11371v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2409_11371.CesaroIntegrals
public import Papers.arxiv_2409_11371.CompactSpectralLB
public import Papers.arxiv_2409_11371.DiscHolomorphic
public import Papers.arxiv_2409_11371.GeneralizedCesaro
public import Papers.arxiv_2409_11371.GeneralizedCesaroCompact
public import Papers.arxiv_2409_11371.InductiveLimits
public import Papers.arxiv_2409_11371.LogGrowthSpace
public import Papers.arxiv_2409_11371.WeightedSpaces
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2409_11371.CesaroLogContinuity

/-!
# Compactness and Spectrum of Generalized Cesàro Operators $C_t$ on $VH(\mathbb{D})$

This module formalizes the compactness, point spectrum, eigenspace structure, and full spectrum of
the generalized Cesàro operators $C_t$ ($t \in [0, 1)$) acting on the inductive-limit space
$VH(\mathbb{D})$ of analytic functions with logarithmic growth from Section 3 of José Bonet's
*Cesàro operators on the space of analytic functions with logarithmic growth* (`arXiv:2409.11371`)
under standard Lean axioms.

## Main declarations

* `generalizedCesaroKorenblumOneToLogStepOneCLM`, `isCompactLCHSOp_generalizedCesaroLogCLM`:
  continuous action $C_t : H_{w_1}^\infty \to H_{v_1}^\infty$ and compactness of
  $C_t : VH(\mathbb{D}) \to VH(\mathbb{D})$ for every $t \in [0, 1)$.
* `generalizedCesaroEigenvector`, `generalizedCesaroEigenvectorBounded`,
  `generalizedCesaroEigenvectorLog`, `ker_sub_generalizedCesaroHolomorphicCLM`,
  `ker_sub_generalizedCesaroLogCLM`, `finrank_ker_sub_generalizedCesaroLogCLM`,
  `pointSpectrum_generalizedCesaroHolomorphicCLM`, `pointSpectrum_generalizedCesaroLogCLM`,
  `lchsSpectrum_generalizedCesaroLogCLM`, `spectrumGeneralizedCesaroLogCLM`:
  bounded holomorphic eigenvectors $g_m(z) = z^m (1 - t z)^{-(m+1)}$ with $\ell^1$ Taylor
  coefficients, one-dimensionality of eigenspaces, point spectrum
  $\sigma_{\mathrm{pt}}(C_t; VH(\mathbb{D})) = \{\frac{1}{m+1} : m \in \mathbb{N}\}$, and full
  spectrum $\sigma(C_t; VH(\mathbb{D})) = \{\frac{1}{m+1} : m \in \mathbb{N}\} \cup \{0\}$.

## Source correspondence

* `main.tex`, Section 3 (lines 487–525):
  Propositions `compactCt` and `SpectrumCt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11371

open Bornology Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped BigOperators BoundedContinuousFunction ComplexOrder Interval NNReal Real

/-! ### Part 1: Compactness of $C_t : VH(\mathbb{D}) \to VH(\mathbb{D})$ for $t \in [0, 1)$ -/

section CompactnessOnVH

local instance instFactOnePos : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

private lemma integral_inv_one_sub_mul {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ s in (0 : ℝ)..1, (1 - s * r)⁻¹ = (-Real.log (1 - r)) / r := by
  let F : ℝ → ℝ := fun s ↦ -Real.log (1 - s * r) / r
  have hF_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt F ((1 - s * r)⁻¹) s := fun s hs ↦ by
    have hpos : 0 < 1 - s * r := by nlinarith [hs.1, hs.2]
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u * r) (-r) s := by
      simpa using ((hasDerivAt_id s).mul_const r).const_sub 1
    have hlog := (hlin.log hpos.ne').neg.div_const r
    convert hlog using 1
    field_simp [hr0.ne', hpos.ne']
  have hint : IntervalIntegrable (fun s : ℝ ↦ (1 - s * r)⁻¹) volume 0 1 :=
    (ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      fun s hs ↦ by dsimp; nlinarith [hs.1, hs.2]).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hF_deriv s (by simpa [uIcc_of_le zero_le_one] using hs)) hint
  rw [hftc]
  dsimp [F]
  simp

/-- Weighted growth estimate for $C_t : H_{w_1}^\infty \to H_{v_1}^\infty$ ($t \in [0, 1)$):
for every $f \in H_{w_1}^\infty$ and $z \in \mathbb{D}$,
$v_1(\lVert z \rVert)\,\lvert (C_t f)(z) \rvert \le
\frac{1}{(1 - t)(1 - e^{-1})} \lVert f \rVert_{w_1}$. -/
theorem memWeightedInfty_generalizedCesaro_korenblumOne (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1)
    (f : KorenblumInfty 1) {z : ℂ} (hz : ‖z‖ < 1) :
    logWeight 0 ‖z‖ *
      ‖toFunC (generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f.toHolomorphic) z‖ ≤
        ((1 - t) * (1 - Real.exp (-1)))⁻¹ * ‖f‖ := by
  let ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
  let r₀ : ℝ := 1 - Real.exp (-1)
  have ht_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith [Real.exp_pos (-1 : ℝ)]
  have hge_bd : ∀ w : ℂ, r₀ ≤ ‖w‖ → ‖w‖ < 1 →
      logWeight 0 ‖w‖ * ‖toFunC (generalizedCesaroHolomorphicCLM t ht' f.toHolomorphic) w‖ ≤
        ((1 - t) * r₀)⁻¹ * ‖f‖ := by
    intro w hw0 hw1
    have hw_pos : 0 < ‖w‖ := hr₀_pos.trans_le hw0
    rw [toFunC_generalizedCesaroHolomorphicCLM t ht' f.toHolomorphic hw1]
    have hcont_g : ContinuousOn (fun s : ℝ ↦ (‖f‖ / (1 - t)) * (1 - s * ‖w‖)⁻¹)
        (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul
        ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).inv₀ fun s hs ↦ by
          dsimp; nlinarith [hs.1, hs.2])
    have hint_g : IntervalIntegrable (fun s : ℝ ↦ (‖f‖ / (1 - t)) * (1 - s * ‖w‖)⁻¹)
        volume 0 1 := hcont_g.intervalIntegrable_of_Icc zero_le_one
    have hle_int : ‖∫ s in (0 : ℝ)..1, toFunC f.toHolomorphic ((s : ℂ) * w) /
          (1 - (t : ℂ) * ((s : ℂ) * w))‖ ≤
        ∫ s in (0 : ℝ)..1, (‖f‖ / (1 - t)) * (1 - s * ‖w‖)⁻¹ := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hint_g
      refine ae_of_all _ fun s hs ↦ ?_
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
      have hsw_norm : ‖(s : ℂ) * w‖ = s * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_icc.1]
      have hsw_lt : ‖(s : ℂ) * w‖ < 1 := norm_ofReal_mul_lt_one hs_icc hw1
      have h1sw_pos : 0 < 1 - s * ‖w‖ := by nlinarith [hs_icc.1, hs_icc.2]
      have hrad := WeightedHolomorphicInfty.radialWeight_mul_norm_le_norm f hsw_lt
      rw [hsw_norm, korenblumWeight_apply, Real.rpow_one] at hrad
      have hnum : ‖toFunC f.toHolomorphic ((s : ℂ) * w)‖ ≤ ‖f‖ / (1 - s * ‖w‖) :=
        (le_div_iff₀' h1sw_pos).mpr hrad
      have hden := one_sub_le_norm_one_sub_mul ht hs_icc hw1
      rw [norm_div]
      calc ‖toFunC f.toHolomorphic ((s : ℂ) * w)‖ / ‖(1 : ℂ) - (t : ℂ) * ((s : ℂ) * w)‖
          ≤ (‖f‖ / (1 - s * ‖w‖)) / (1 - t) :=
            div_le_div₀ (div_nonneg (norm_nonneg f) h1sw_pos.le) hnum ht_pos hden
        _ = (‖f‖ / (1 - t)) * (1 - s * ‖w‖)⁻¹ := by ring
    rw [intervalIntegral.integral_const_mul, integral_inv_one_sub_mul hw_pos hw1] at hle_int
    have hlog_eq : logWeight 0 ‖w‖ = (-Real.log (1 - ‖w‖))⁻¹ := by
      rw [logWeight_zero, logBaseWeight_eq_inv_neg_log_of_ge hw0 hw1]
    have hlog_neg : Real.log (1 - ‖w‖) < 0 := Real.log_neg (by linarith) (by linarith)
    have hlog0 : Real.log (1 - ‖w‖) ≠ 0 := hlog_neg.ne
    have hmul_le := mul_le_mul_of_nonneg_left hle_int (logWeight_pos 0 hw1).le
    have hcancel : logWeight 0 ‖w‖ * ((‖f‖ / (1 - t)) * ((-Real.log (1 - ‖w‖)) / ‖w‖)) =
        ((1 - t) * ‖w‖)⁻¹ * ‖f‖ := by
      rw [hlog_eq]
      field_simp [ht_pos.ne', hlog0, hw_pos.ne']
    rw [hcancel] at hmul_le
    refine hmul_le.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
    exact inv_anti₀ (mul_pos ht_pos hr₀_pos) (mul_le_mul_of_nonneg_left hw0 ht_pos.le)
  have hr₀_max :
      maxModulus (generalizedCesaroHolomorphicCLM t ht' f.toHolomorphic) r₀ ≤
        ((1 - t) * r₀)⁻¹ * ‖f‖ := by
    refine (maxModulus_le_iff _ hr₀_pos.le hr₀_lt).mpr fun w hw ↦ ?_
    have hbd := hge_bd w hw.ge (hw ▸ hr₀_lt)
    have hwt : logWeight 0 r₀ = 1 := by
      rw [logWeight_zero, logBaseWeight_eq_one_of_le (le_refl r₀)]
    rwa [hw, hwt, one_mul] at hbd
  rcases le_or_gt r₀ ‖z‖ with hz0 | hz0
  · exact hge_bd z hz0 hz
  · have hnorm_z :
        ‖toFunC (generalizedCesaroHolomorphicCLM t ht' f.toHolomorphic) z‖ ≤
          ((1 - t) * r₀)⁻¹ * ‖f‖ :=
      (norm_le_maxModulus_of_norm_le _ hz0.le hr₀_lt).trans hr₀_max
    have hwt_le : logWeight 0 ‖z‖ ≤ 1 := logWeight_le_one 0 hz
    calc logWeight 0 ‖z‖ *
          ‖toFunC (generalizedCesaroHolomorphicCLM t ht' f.toHolomorphic) z‖
        ≤ 1 * (((1 - t) * r₀)⁻¹ * ‖f‖) :=
          mul_le_mul hwt_le hnorm_z (norm_nonneg _) zero_le_one
      _ = ((1 - t) * r₀)⁻¹ * ‖f‖ := one_mul _

/-- Continuous linear action $C_t : H_{w_1}^\infty \to H_{v_1}^\infty$ for $t \in [0, 1)$. -/
noncomputable def generalizedCesaroKorenblumOneToLogStepOneCLM (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    KorenblumInfty 1 →L[ℂ] WeightedHolomorphicInfty (logWeight 0) :=
  let ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
  let C : ℝ := ((1 - t) * (1 - Real.exp (-1)))⁻¹
  let toLin : KorenblumInfty 1 →ₗ[ℂ] WeightedHolomorphicInfty (logWeight 0) :=
    { toFun := fun f ↦
        ⟨⟨generalizedCesaroHolomorphicCLM t ht' f.toHolomorphic,
          (mem_weightedInftySubmodule_iff (logWeight 0)).mpr
            (memWeightedInfty_iff.mpr ⟨C * ‖f‖,
              fun _ hz ↦ memWeightedInfty_generalizedCesaro_korenblumOne t ht f hz⟩)⟩⟩
      map_add' := fun f g ↦ WeightedHolomorphicInfty.ext (by
        change generalizedCesaroHolomorphicCLM t ht' (f + g).toHolomorphic =
          generalizedCesaroHolomorphicCLM t ht' f.toHolomorphic +
            generalizedCesaroHolomorphicCLM t ht' g.toHolomorphic
        rw [WeightedHolomorphicInfty.toHolomorphic_add, map_add])
      map_smul' := fun c f ↦ WeightedHolomorphicInfty.ext (by
        change generalizedCesaroHolomorphicCLM t ht' (c • f).toHolomorphic =
          c • generalizedCesaroHolomorphicCLM t ht' f.toHolomorphic
        rw [WeightedHolomorphicInfty.toHolomorphic_smul, map_smul]) }
  LinearMap.mkContinuous toLin C fun f ↦
    WeightedHolomorphicInfty.norm_le_iff.mpr fun _ hz ↦
      memWeightedInfty_generalizedCesaro_korenblumOne t ht f hz

/-- Compatibility of `generalizedCesaroKorenblumOneToLogStepOneCLM` with
`generalizedCesaroHolomorphicCLM` in $H(\mathbb{D})$. -/
@[simp, grind =]
theorem generalizedCesaroKorenblumOneToLogStepOneCLM_apply_toHolomorphic (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) (f : KorenblumInfty 1) :
    (generalizedCesaroKorenblumOneToLogStepOneCLM t ht f).toHolomorphic =
      generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f.toHolomorphic := by
  rfl

/-- Norm bound for $C_t : H_{w_1}^\infty \to H_{v_1}^\infty$ ($t \in [0, 1)$):
$\lVert C_t f \rVert_{v_1} \le \frac{1}{(1 - t)(1 - e^{-1})} \lVert f \rVert_{w_1}$. -/
theorem norm_generalizedCesaroKorenblumOneToLogStepOneCLM_le (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) (f : KorenblumInfty 1) :
    ‖generalizedCesaroKorenblumOneToLogStepOneCLM t ht f‖ ≤
      ((1 - t) * (1 - Real.exp (-1)))⁻¹ * ‖f‖ :=
  WeightedHolomorphicInfty.norm_le_iff.mpr fun _ hz ↦
    memWeightedInfty_generalizedCesaro_korenblumOne t ht f hz

/-- For every $t \in [0, 1)$ and $k \in \mathbb{N}$, $C_t$ maps the $(k+1)$-st Banach step
$H_{v_{k+1}}^\infty$ into the first Banach step $H_{v_1}^\infty$. -/
theorem range_generalizedCesaroLogCLM_comp_step_subset (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1)
    (k : ℕ) :
    Set.range ((generalizedCesaroLogCLM t ht).comp (logGrowthStepCLM k)) ⊆
      Set.range (logGrowthStepCLM 0) := by
  rintro _ ⟨f, rfl⟩
  refine ⟨generalizedCesaroKorenblumOneToLogStepOneCLM t ht
    (logStepToKorenblumInftyCLM 1 k f), ?_⟩
  apply LogGrowthHolomorphic.ext
  simp [ContinuousLinearMap.comp_apply]

/-- For every $t \in [0, 1)$, the entire range of $C_t : VH(\mathbb{D}) \to VH(\mathbb{D})$ is
contained in the first Banach step $H_{v_1}^\infty$. -/
theorem range_generalizedCesaroLogCLM_subset_stepZero (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    Set.range (generalizedCesaroLogCLM t ht) ⊆ Set.range (logGrowthStepCLM 0) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨k, y, rfl⟩ := isLBSystem_logGrowth.exists_mem_range x
  exact range_generalizedCesaroLogCLM_comp_step_subset t ht k ⟨y, rfl⟩

/-- For every $t \in [0, 1)$, the generalized Cesàro operator
$C_t : VH(\mathbb{D}) \to VH(\mathbb{D})$ is compact. -/
theorem isCompactLCHSOp_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    IsCompactLCHSOp (generalizedCesaroLogCLM t ht) :=
  (isCompactLCHSOp_logGrowth_iff (generalizedCesaroLogCLM t ht)).mpr
    ⟨0, range_generalizedCesaroLogCLM_comp_step_subset t ht⟩

end CompactnessOnVH

/-! ### Part 2: Point spectrum and full spectrum of $C_t$ for $t \in [0, 1)$ -/

section SpectrumOnVH

private lemma differentiableOn_eigenvector_fun {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ z ^ m / (1 - (t : ℂ) * z) ^ (m + 1)) (ball (0 : ℂ) 1) := by
  refine (differentiable_id.pow m).differentiableOn.div
    (((differentiable_const 1).sub
      ((differentiable_const (t : ℂ)).mul differentiable_id)).pow (m + 1)).differentiableOn ?_
  intro z hz
  exact pow_ne_zero (m + 1)
    (one_sub_ofReal_mul_ne_zero (Ico_subset_Icc_self ht) (mem_ball_zero_iff.mp hz))

private lemma norm_eigenvector_fun_le {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (m : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    ‖z ^ m / (1 - (t : ℂ) * z) ^ (m + 1)‖ ≤ ((1 - t)⁻¹) ^ (m + 1) := by
  have ht_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hden1 : 1 - t ≤ ‖(1 : ℂ) - (t : ℂ) * z‖ := by
    simpa using one_sub_le_norm_one_sub_mul ht ⟨zero_le_one, le_rfl⟩ hz
  have hden : (1 - t) ^ (m + 1) ≤ ‖(1 - (t : ℂ) * z) ^ (m + 1)‖ := by
    rw [norm_pow]
    exact pow_le_pow_left₀ ht_pos.le hden1 (m + 1)
  have hnum : ‖z ^ m‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz.le
  rw [norm_div, inv_pow]
  calc ‖z ^ m‖ / ‖(1 - (t : ℂ) * z) ^ (m + 1)‖
      ≤ 1 / ((1 - t) ^ (m + 1)) :=
        div_le_div₀ zero_le_one hnum (pow_pos ht_pos (m + 1)) hden
    _ = ((1 - t) ^ (m + 1))⁻¹ := one_div _

/-- The $m$-th eigenvector $g_m(z) = z^m (1 - t z)^{-(m+1)}$ of $C_t$ in $H(\mathbb{D})$ for
$t \in [0, 1)$ and $m \in \mathbb{N}$. -/
noncomputable def generalizedCesaroEigenvector (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    HolomorphicOnDisc :=
  ofHolomorphicOn (fun z : ℂ ↦ z ^ m / (1 - (t : ℂ) * z) ^ (m + 1))
    (differentiableOn_eigenvector_fun ht m)

/-- Pointwise evaluation of `generalizedCesaroEigenvector` on $\mathbb{D}$. -/
@[simp, grind =]
theorem toFunC_generalizedCesaroEigenvector (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (m : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC (generalizedCesaroEigenvector t ht m) z = z ^ m / (1 - (t : ℂ) * z) ^ (m + 1) := by
  exact toFunC_ofHolomorphicOn _ _ hz

/-- The $m$-th eigenvector $g_m(z) = z^m (1 - t z)^{-(m+1)}$ as an element of
$H^\infty(\mathbb{D})$ for $t \in [0, 1)$. -/
noncomputable def generalizedCesaroEigenvectorBounded (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1)
    (m : ℕ) : TauCeti.boundedHolomorphicFunctions ℂ unitDisc :=
  TauCeti.BoundedHolomorphicFunctions.of unitDisc
    (fun z : ℂ ↦ z ^ m / (1 - (t : ℂ) * z) ^ (m + 1))
    (unitDisc_def ▸ differentiableOn_eigenvector_fun ht m)
    (((1 - t)⁻¹) ^ (m + 1))
    fun _ hz ↦ norm_eigenvector_fun_le ht m (mem_unitDisc_iff.mp hz)

/-- Pointwise evaluation of `generalizedCesaroEigenvectorBounded` on $\mathbb{D}$. -/
@[simp, grind =]
theorem generalizedCesaroEigenvectorBounded_apply (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (m : ℕ)
    (z : unitDisc) :
    (generalizedCesaroEigenvectorBounded t ht m : unitDisc →ᵇ ℂ) z =
      z.1 ^ m / (1 - (t : ℂ) * z.1) ^ (m + 1) := by
  exact TauCeti.BoundedHolomorphicFunctions.of_apply _ _ _ _ z

/-- The $m$-th eigenvector $g_m(z) = z^m (1 - t z)^{-(m+1)}$ in $VH(\mathbb{D})$, obtained via
the canonical embedding $H^\infty(\mathbb{D}) \hookrightarrow VH(\mathbb{D})$. -/
noncomputable def generalizedCesaroEigenvectorLog (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    LogGrowthHolomorphic :=
  boundedHolomorphicToLogGrowthCLM (generalizedCesaroEigenvectorBounded t ht m)

/-- Definitional unfolding of `generalizedCesaroEigenvectorLog`. -/
theorem generalizedCesaroEigenvectorLog_def (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    generalizedCesaroEigenvectorLog t ht m =
      boundedHolomorphicToLogGrowthCLM (generalizedCesaroEigenvectorBounded t ht m) := by
  rfl

/-- Underlying holomorphic function in $H(\mathbb{D})$ of `generalizedCesaroEigenvectorLog`. -/
@[simp, grind =]
theorem toHolomorphic_generalizedCesaroEigenvectorLog (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1)
    (m : ℕ) :
    (generalizedCesaroEigenvectorLog t ht m).toHolomorphic =
      generalizedCesaroEigenvector t ht m := by
  ext z hz
  rw [generalizedCesaroEigenvectorLog_def,
    show z = (⟨z, mem_unitDisc_iff.mpr hz⟩ : unitDisc).1 from rfl,
    boundedHolomorphicToLogGrowthCLM_apply_toFunC, generalizedCesaroEigenvectorBounded_apply,
    toFunC_generalizedCesaroEigenvector t ht m hz]

/-- Evaluation at the origin of $g_0(z) = (1 - t z)^{-1}$ in $VH(\mathbb{D})$ equals $1$. -/
theorem evalZeroCLM_generalizedCesaroEigenvectorLog_zero (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    LogGrowthHolomorphic.evalZeroCLM (generalizedCesaroEigenvectorLog t ht 0) = 1 := by
  simp

private lemma iteratedDeriv_pow_mul_zero {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) :
    ∀ m : ℕ, (∀ k < m, iteratedDeriv k (fun w : ℂ ↦ w ^ m * φ w) 0 = 0) ∧
      iteratedDeriv m (fun w : ℂ ↦ w ^ m * φ w) 0 = (m.factorial : ℂ) * φ 0
  | 0 => ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by simp⟩
  | m + 1 => by
    obtain ⟨ih_lt, ih_eq⟩ := iteratedDeriv_pow_mul_zero hφ m
    let ψ : ℂ → ℂ := fun w ↦ w ^ m * φ w
    have hψ : AnalyticAt ℂ ψ 0 := (analyticAt_id.pow m).mul hφ
    have hrew : (fun w : ℂ ↦ w ^ (m + 1) * φ w) = fun w : ℂ ↦ w * ψ w :=
      funext fun w ↦ by dsimp [ψ]; ring
    have hmul_id : ∀ j : ℕ, iteratedDeriv (j + 1) (fun w : ℂ ↦ w * ψ w) 0 =
        ((j + 1 : ℕ) : ℂ) * iteratedDeriv j ψ 0 := fun j ↦ by
      have h1 : ContDiffAt ℂ (j + 1) (fun w : ℂ ↦ w) 0 := contDiffAt_id
      have h2 : ContDiffAt ℂ (j + 1) ψ 0 := hψ.contDiffAt.of_le le_top
      change iteratedDeriv (j + 1) ((fun w : ℂ ↦ w) * ψ) 0 = _
      rw [iteratedDeriv_mul h1 h2]
      dsimp only
      have hsplit : ∀ i ∈ Finset.range (j + 1 + 1),
          ((j + 1).choose i : ℂ) * iteratedDeriv i (fun w : ℂ ↦ w) 0 *
            iteratedDeriv (j + 1 - i) ψ 0 =
          if i = 1 then ((j + 1 : ℕ) : ℂ) * iteratedDeriv j ψ 0 else 0 := by
        intro i _
        rw [iteratedDeriv_fun_id_zero]
        split_ifs with hi
        · subst hi; simp [Nat.choose_one_right]
        · simp
      rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_eq']
      simp [Finset.mem_range]
    rw [hrew]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rcases k with _ | j
      · simp
      · rw [hmul_id j, ih_lt j (Nat.lt_of_succ_lt_succ hk), mul_zero]
    · rw [hmul_id m, ih_eq, Nat.factorial_succ, Nat.cast_mul, mul_assoc]

/-- For $k < m$, the $k$-th Taylor coefficient of $g_m$ vanishes. -/
theorem taylorCoeff_generalizedCesaroEigenvector_of_lt (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1)
    {m k : ℕ} (hk : k < m) :
    taylorCoeff (generalizedCesaroEigenvector t ht m) k = 0 := by
  let φ : ℂ → ℂ := fun w ↦ ((1 - (t : ℂ) * w) ^ (m + 1))⁻¹
  have hφ : AnalyticAt ℂ φ 0 :=
    (((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow (m + 1)).inv
      (by simp))
  have heq : toFunC (generalizedCesaroEigenvector t ht m) =ᶠ[𝓝 (0 : ℂ)]
      fun w ↦ w ^ m * φ w := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
    rw [toFunC_generalizedCesaroEigenvector t ht m (mem_ball_zero_iff.mp hw), div_eq_mul_inv]
  rw [taylorCoeff_def, heq.iteratedDeriv_eq k, (iteratedDeriv_pow_mul_zero hφ m).1 k hk,
    zero_div]

/-- The $m$-th Taylor coefficient of $g_m$ equals $1$. -/
@[simp, grind =]
theorem taylorCoeff_generalizedCesaroEigenvector_self (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1)
    (m : ℕ) :
    taylorCoeff (generalizedCesaroEigenvector t ht m) m = 1 := by
  let φ : ℂ → ℂ := fun w ↦ ((1 - (t : ℂ) * w) ^ (m + 1))⁻¹
  have hφ : AnalyticAt ℂ φ 0 :=
    (((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow (m + 1)).inv
      (by simp))
  have heq : toFunC (generalizedCesaroEigenvector t ht m) =ᶠ[𝓝 (0 : ℂ)]
      fun w ↦ w ^ m * φ w := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
    rw [toFunC_generalizedCesaroEigenvector t ht m (mem_ball_zero_iff.mp hw), div_eq_mul_inv]
  have hfac : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [taylorCoeff_def, heq.iteratedDeriv_eq m, (iteratedDeriv_pow_mul_zero hφ m).2]
  dsimp [φ]
  simp [hfac]

/-- Every eigenvector $g_m$ is nonzero in $H(\mathbb{D})$. -/
theorem generalizedCesaroEigenvector_ne_zero (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    generalizedCesaroEigenvector t ht m ≠ 0 := by
  intro h0
  have hm := congrArg (fun f ↦ taylorCoeff f m) h0
  simp at hm

/-- Every eigenvector $g_m$ is nonzero in $VH(\mathbb{D})$. -/
theorem generalizedCesaroEigenvectorLog_ne_zero (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    generalizedCesaroEigenvectorLog t ht m ≠ 0 := by
  intro h0
  apply generalizedCesaroEigenvector_ne_zero t ht m
  rw [← toHolomorphic_generalizedCesaroEigenvectorLog, h0,
    LogGrowthHolomorphic.toHolomorphic_zero]

/-- For every $t \in [0, 1)$ and $m \in \mathbb{N}$, the Taylor coefficients of $g_m$ belong to
$\ell^1(\mathbb{N})$ (since $g_m$ extends holomorphically beyond $\overline{\mathbb{D}}$). -/
theorem summable_norm_taylorCoeff_generalizedCesaroEigenvector (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    Summable fun n : ℕ ↦ ‖taylorCoeff (generalizedCesaroEigenvector t ht m) n‖ := by
  let R : ℝ := 2 / (1 + t)
  have h1t_pos : 0 < 1 + t := by linarith [ht.1]
  have hR_gt1 : 1 < R := by
    dsimp [R]
    rw [one_lt_div h1t_pos]
    linarith [ht.2]
  let r₁ : ℝ := (1 + R) / 2
  have hr₁_gt1 : 1 < r₁ := by dsimp [r₁]; linarith
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁_gt1
  have hr₁_ltR : r₁ < R := by dsimp [r₁]; linarith
  let G : ℂ → ℂ := fun z ↦ z ^ m / (1 - (t : ℂ) * z) ^ (m + 1)
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) R) := by
    refine (differentiable_id.pow m).differentiableOn.div
      (((differentiable_const 1).sub
        ((differentiable_const (t : ℂ)).mul differentiable_id)).pow (m + 1)).differentiableOn ?_
    intro z hz
    have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
    have htz : ‖(t : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hmul : t * ‖z‖ ≤ t * R := mul_le_mul_of_nonneg_left hzR.le ht.1
      have htR : t * R < 1 := by
        dsimp [R]
        rw [mul_div_assoc', div_lt_one h1t_pos]
        linarith [ht.2]
      exact hmul.trans_lt htR
    exact pow_ne_zero (m + 1) (one_sub_ne_zero_of_norm_lt_one htz)
  have hr₁_mem : (r₁ : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le]
    exact hr₁_ltR
  have hsumG := Complex.hasSum_taylorSeries_on_ball hG_diff hr₁_mem
  have heq0 : toFunC (generalizedCesaroEigenvector t ht m) =ᶠ[𝓝 (0 : ℂ)] G := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
    exact toFunC_generalizedCesaroEigenvector t ht m (mem_ball_zero_iff.mp hw)
  have hsum : HasSum
      (fun n : ℕ ↦ taylorCoeff (generalizedCesaroEigenvector t ht m) n * (r₁ : ℂ) ^ n)
      (G (r₁ : ℂ)) := by
    refine hsumG.congr_fun fun n ↦ ?_
    simp only [taylorCoeff_def, heq0.iteratedDeriv_eq n, sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  have htend : Tendsto
      (fun n : ℕ ↦ ‖taylorCoeff (generalizedCesaroEigenvector t ht m) n * (r₁ : ℂ) ^ n‖)
      atTop (𝓝 0) := by
    simpa using hsum.summable.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 one_pos
  have hgeom : Summable fun n : ℕ ↦ (r₁⁻¹) ^ n :=
    summable_geometric_of_lt_one (inv_nonneg.mpr hr₁_pos.le) (inv_lt_one_of_one_lt₀ hr₁_gt1)
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_nat_add_iff N).mpr hgeom)
  have h1 := hN (n + N) (Nat.le_add_left N n)
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le] at h1
  calc ‖taylorCoeff (generalizedCesaroEigenvector t ht m) (n + N)‖
      = (‖taylorCoeff (generalizedCesaroEigenvector t ht m) (n + N)‖ * r₁ ^ (n + N)) *
          (r₁⁻¹) ^ (n + N) := by
        rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr₁_pos.ne'), mul_one]
    _ ≤ 1 * (r₁⁻¹) ^ (n + N) :=
        mul_le_mul_of_nonneg_right h1.le (pow_nonneg (inv_nonneg.mpr hr₁_pos.le) _)
    _ = (r₁⁻¹) ^ (n + N) := one_mul _

/-- Eigenvalue identity $C_t g_m = \frac{1}{m+1} g_m$ on $H(\mathbb{D})$ for $t \in [0, 1)$ and
$m \in \mathbb{N}$. -/
theorem generalizedCesaroHolomorphicCLM_eigenvector (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht)
      (generalizedCesaroEigenvector t ht m) =
        ((1 : ℂ) / ((m + 1 : ℕ) : ℂ)) • generalizedCesaroEigenvector t ht m := by
  let ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
  let gm := generalizedCesaroEigenvector t ht m
  let μ : ℂ := (1 : ℂ) / ((m + 1 : ℕ) : ℂ)
  let D : ℂ → ℂ := fun w ↦
    w * toFunC (generalizedCesaroHolomorphicCLM t ht' gm) w -
      μ * (w / (1 - (t : ℂ) * w)) ^ (m + 1)
  have hD_diff : DifferentiableOn ℂ D (ball (0 : ℂ) 1) := by
    refine (differentiable_id.differentiableOn.mul
      (differentiableOn_toFunC (generalizedCesaroHolomorphicCLM t ht' gm))).sub ?_
    refine (((differentiable_id.differentiableOn.div
      ((differentiable_const 1).sub
        ((differentiable_const (t : ℂ)).mul differentiable_id)).differentiableOn ?_).pow
      (m + 1)).const_mul μ)
    intro w hw
    exact one_sub_ofReal_mul_ne_zero ht' (mem_ball_zero_iff.mp hw)
  have hD_deriv : ∀ w ∈ ball (0 : ℂ) 1, deriv D w = 0 := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hne : 1 - (t : ℂ) * w ≠ 0 := one_sub_ofReal_mul_ne_zero ht' hw1
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hL := hasDerivAt_mul_toFunC_generalizedCesaroHolomorphicCLM t ht' gm hw1
    have hden_d : HasDerivAt (fun u : ℂ ↦ (1 : ℂ) - (t : ℂ) * u) (-(t : ℂ)) w := by
      simpa using ((hasDerivAt_id w).const_mul (t : ℂ)).const_sub (1 : ℂ)
    have hquot : HasDerivAt (fun u : ℂ ↦ u / (1 - (t : ℂ) * u))
        ((1 * (1 - (t : ℂ) * w) - w * (-(t : ℂ))) / (1 - (t : ℂ) * w) ^ 2) w :=
      (hasDerivAt_id w).div hden_d hne
    have hpow := (hquot.pow (m + 1)).const_mul μ
    have hR : HasDerivAt (fun u : ℂ ↦ μ * (u / (1 - (t : ℂ) * u)) ^ (m + 1))
        (toFunC gm w / (1 - (t : ℂ) * w)) w := by
      convert hpow using 1
      rw [toFunC_generalizedCesaroEigenvector t ht m hw1, div_pow]
      dsimp [μ]
      field_simp [hne, hm1]
      ring
    exact (hL.sub hR).deriv.trans (sub_self _)
  ext z hz
  rw [toFunC_smul]
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [toFunC_generalizedCesaroHolomorphicCLM_zero,
      toFunC_generalizedCesaroEigenvector t ht m (by simp)]
    rcases m with _ | k
    · dsimp [μ]; simp
    · simp
  · have hDz := eq_zero_of_deriv_eq_zero_on_ball hD_diff hD_deriv (by simp [D]) hz
    have heq : z * toFunC (generalizedCesaroHolomorphicCLM t ht' gm) z =
        z * (μ * toFunC gm z) := by
      calc z * toFunC (generalizedCesaroHolomorphicCLM t ht' gm) z
          = μ * (z / (1 - (t : ℂ) * z)) ^ (m + 1) := sub_eq_zero.mp hDz
        _ = z * (μ * (z ^ m / (1 - (t : ℂ) * z) ^ (m + 1))) := by
            rw [div_pow, pow_succ']; ring
        _ = z * (μ * toFunC gm z) := by
            rw [toFunC_generalizedCesaroEigenvector t ht m hz]
    exact mul_left_cancel₀ hz0 heq

/-- Eigenvalue identity $C_t g_m = \frac{1}{m+1} g_m$ in $VH(\mathbb{D})$ for $t \in [0, 1)$ and
$m \in \mathbb{N}$. -/
theorem generalizedCesaroLogCLM_eigenvector (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    generalizedCesaroLogCLM t ht (generalizedCesaroEigenvectorLog t ht m) =
      ((1 : ℂ) / ((m + 1 : ℕ) : ℂ)) • generalizedCesaroEigenvectorLog t ht m := by
  apply LogGrowthHolomorphic.ext
  rw [toHolomorphic_generalizedCesaroLogCLM, LogGrowthHolomorphic.toHolomorphic_smul,
    toHolomorphic_generalizedCesaroEigenvectorLog]
  exact generalizedCesaroHolomorphicCLM_eigenvector t ht m

/-- Geometric series expansion $g_0(z) = \sum_{n=0}^\infty t^n z^n$ on $\mathbb{D}$ for
$t \in [0, 1)$. -/
theorem hasSum_generalizedCesaroEigenvector_zero (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (t : ℂ) ^ n * z ^ n)
      (toFunC (generalizedCesaroEigenvector t ht 0) z) := by
  rw [toFunC_generalizedCesaroEigenvector t ht 0 hz, pow_zero, pow_one, one_div]
  refine (hasSum_geometric_of_norm_lt_one
    (norm_ofReal_mul_lt_one (Ico_subset_Icc_self ht) hz)).congr_fun fun k ↦ ?_
  rw [mul_pow]

/-- Power-series coefficients of $g_0(z) = (1 - t z)^{-1}$: $\widehat{g_0}(n) = t^n$. -/
@[simp, grind =]
theorem taylorCoeff_generalizedCesaroEigenvector_zero (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1)
    (n : ℕ) :
    taylorCoeff (generalizedCesaroEigenvector t ht 0) n = (t : ℂ) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have heig := congrArg (fun f ↦ taylorCoeff f n)
      (generalizedCesaroHolomorphicCLM_eigenvector t ht 0)
    simp only [Nat.zero_add, Nat.cast_one, div_self one_ne_zero, one_smul,
      taylorCoeff_generalizedCesaroHolomorphicCLM, discreteGeneralizedCesaro_apply] at heig
    rcases n with _ | m
    · simp
    · have hsum_lt : ∑ k ∈ Finset.range (m + 1),
          (t : ℂ) ^ (m + 1 - k) * taylorCoeff (generalizedCesaroEigenvector t ht 0) k =
          ((m + 1 : ℕ) : ℂ) * (t : ℂ) ^ (m + 1) := by
        calc ∑ k ∈ Finset.range (m + 1),
              (t : ℂ) ^ (m + 1 - k) * taylorCoeff (generalizedCesaroEigenvector t ht 0) k
            = ∑ k ∈ Finset.range (m + 1), (t : ℂ) ^ (m + 1) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hlt : k < m + 1 := Finset.mem_range.mp hk
              rw [ih k hlt, ← pow_add, Nat.sub_add_cancel hlt.le]
          _ = ((m + 1 : ℕ) : ℂ) * (t : ℂ) ^ (m + 1) := by simp
      rw [Finset.sum_range_succ (n := m + 1), hsum_lt, Nat.sub_self, pow_zero, one_mul] at heig
      have hm2 : ((m + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlin : (((m + 1 + 1 : ℕ) : ℂ) - 1) *
          taylorCoeff (generalizedCesaroEigenvector t ht 0) (m + 1) =
          ((m + 1 : ℕ) : ℂ) * (t : ℂ) ^ (m + 1) := by
        have hmul := congrArg (fun z : ℂ ↦ ((m + 1 + 1 : ℕ) : ℂ) * z) heig.symm
        rw [mul_div_cancel₀ _ hm2] at hmul
        linear_combination hmul
      have hcast : ((m + 1 + 1 : ℕ) : ℂ) - 1 = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast] at hlin
      exact mul_left_cancel₀ hm1 hlin

/-- Any nonzero eigenvector of $C_t$ on $H(\mathbb{D})$ ($t \in [0, 1]$) has eigenvalue
$\frac{1}{m+1}$ for some $m \in \mathbb{N}$. -/
theorem exists_eigenvalue_of_generalizedCesaroHolomorphicCLM {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {f : HolomorphicOnDisc} (hf : f ≠ 0) {μ : ℂ}
    (heig : generalizedCesaroHolomorphicCLM t ht f = μ • f) :
    ∃ m : ℕ, μ = (1 : ℂ) / ((m + 1 : ℕ) : ℂ) := by
  classical
  have hex : ∃ n : ℕ, taylorCoeff f n ≠ 0 := by
    by_contra! hall
    exact hf (ext_taylorCoeff fun n ↦ by rw [hall n, taylorCoeff_zero])
  let m : ℕ := Nat.find hex
  have hm_ne : taylorCoeff f m ≠ 0 := Nat.find_spec hex
  have hm_min : ∀ k < m, taylorCoeff f k = 0 := fun k hk ↦
    not_not.mp (Nat.find_min hex hk)
  have hcoeff := congrArg (fun g ↦ taylorCoeff g m) heig
  rw [taylorCoeff_generalizedCesaroHolomorphicCLM, discreteGeneralizedCesaro_apply,
    taylorCoeff_smul, Finset.sum_range_succ] at hcoeff
  have hzero_sum : ∑ k ∈ Finset.range m, (t : ℂ) ^ (m - k) * taylorCoeff f k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [hm_min k (Finset.mem_range.mp hk), mul_zero]
  rw [hzero_sum, zero_add, Nat.sub_self, pow_zero, one_mul] at hcoeff
  refine ⟨m, ?_⟩
  apply mul_right_cancel₀ hm_ne
  rw [← hcoeff, one_div_mul_eq_div]

/-- Strong-induction uniqueness on $H(\mathbb{D})$: if $C_t h = \frac{1}{m+1} h$ and
$\widehat{h}(m) = 0$, then $h = 0$. -/
theorem eq_zero_of_generalizedCesaroHolomorphicCLM_eigenvector_of_taylorCoeff_eq_zero {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {m : ℕ} {h : HolomorphicOnDisc}
    (heig : generalizedCesaroHolomorphicCLM t ht h = ((1 : ℂ) / ((m + 1 : ℕ) : ℂ)) • h)
    (hm0 : taylorCoeff h m = 0) : h = 0 := by
  apply ext_taylorCoeff
  intro n
  rw [taylorCoeff_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnm : n = m
    · exact hnm ▸ hm0
    · have hcoeff := congrArg (fun g ↦ taylorCoeff g n) heig
      rw [taylorCoeff_generalizedCesaroHolomorphicCLM, discreteGeneralizedCesaro_apply,
        taylorCoeff_smul, Finset.sum_range_succ] at hcoeff
      have hzero_sum : ∑ k ∈ Finset.range n, (t : ℂ) ^ (n - k) * taylorCoeff h k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), mul_zero]
      rw [hzero_sum, zero_add, Nat.sub_self, pow_zero, one_mul] at hcoeff
      have hdiff : ((1 : ℂ) / ((m + 1 : ℕ) : ℂ) - (1 : ℂ) / ((n + 1 : ℕ) : ℂ)) *
          taylorCoeff h n = 0 := by
        rw [sub_mul, ← hcoeff, one_div_mul_eq_div, sub_self]
      have hne_coeff : (1 : ℂ) / ((m + 1 : ℕ) : ℂ) - (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ≠ 0 := by
        intro hsub
        have heq_inv := sub_eq_zero.mp hsub
        rw [one_div, one_div, inv_inj] at heq_inv
        have hnat : m + 1 = n + 1 := Nat.cast_injective heq_inv
        exact hnm (Nat.succ.inj hnat).symm
      exact (mul_eq_zero.mp hdiff).resolve_left hne_coeff

/-- Every solution of $C_t f = \frac{1}{m+1} f$ in $H(\mathbb{D})$ ($t \in [0, 1)$) is a scalar
multiple $f = \widehat{f}(m) g_m$ of `generalizedCesaroEigenvector t ht m`. -/
theorem eq_smul_generalizedCesaroEigenvector {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {m : ℕ}
    {f : HolomorphicOnDisc}
    (heig : generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f =
      ((1 : ℂ) / ((m + 1 : ℕ) : ℂ)) • f) :
    f = taylorCoeff f m • generalizedCesaroEigenvector t ht m := by
  let ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
  let h : HolomorphicOnDisc := f - taylorCoeff f m • generalizedCesaroEigenvector t ht m
  have hh_eig : generalizedCesaroHolomorphicCLM t ht' h =
      ((1 : ℂ) / ((m + 1 : ℕ) : ℂ)) • h := by
    dsimp [h]
    rw [map_sub, map_smul, heig, generalizedCesaroHolomorphicCLM_eigenvector t ht m,
      smul_comm, smul_sub]
  have hh_m : taylorCoeff h m = 0 := by
    change taylorCoeffCLM m (f - taylorCoeff f m • generalizedCesaroEigenvector t ht m) = 0
    rw [map_sub, map_smul, taylorCoeffCLM_apply, taylorCoeffCLM_apply,
      taylorCoeff_generalizedCesaroEigenvector_self, smul_eq_mul, mul_one, sub_self]
  exact sub_eq_zero.mp
    (eq_zero_of_generalizedCesaroHolomorphicCLM_eigenvector_of_taylorCoeff_eq_zero ht' hh_eig
      hh_m)

/-- For $t \in [0, 1)$ and $m \in \mathbb{N}$, the eigenspace
$\ker(\frac{1}{m+1} I - C_t)$ in $H(\mathbb{D})$ is spanned by $g_m$. -/
theorem ker_sub_generalizedCesaroHolomorphicCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    LinearMap.ker
      (((((1 : ℂ) / ((m + 1 : ℕ) : ℂ)) • ContinuousLinearMap.id ℂ HolomorphicOnDisc -
        generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht)) :
          HolomorphicOnDisc →L[ℂ] HolomorphicOnDisc) :
          HolomorphicOnDisc →ₗ[ℂ] HolomorphicOnDisc) =
      Submodule.span ℂ {generalizedCesaroEigenvector t ht m} := by
  ext f
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  change ((1 : ℂ) / ((m + 1 : ℕ) : ℂ)) • f -
      generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f = 0 ↔
    ∃ c : ℂ, c • generalizedCesaroEigenvector t ht m = f
  constructor
  · intro hf
    have heig : generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f =
        ((1 : ℂ) / ((m + 1 : ℕ) : ℂ)) • f := (sub_eq_zero.mp hf).symm
    exact ⟨taylorCoeff f m, (eq_smul_generalizedCesaroEigenvector ht heig).symm⟩
  · rintro ⟨c, rfl⟩
    rw [map_smul, generalizedCesaroHolomorphicCLM_eigenvector t ht m, smul_comm, sub_self]

/-- For $t \in [0, 1)$ and $m \in \mathbb{N}$, the eigenspace
$\ker(\frac{1}{m+1} I - C_t)$ in $VH(\mathbb{D})$ is spanned by $g_m$. -/
theorem ker_sub_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    LinearMap.ker
      (((((1 : ℂ) / ((m + 1 : ℕ) : ℂ)) • ContinuousLinearMap.id ℂ LogGrowthHolomorphic -
        generalizedCesaroLogCLM t ht) :
          LogGrowthHolomorphic →L[ℂ] LogGrowthHolomorphic) :
          LogGrowthHolomorphic →ₗ[ℂ] LogGrowthHolomorphic) =
      Submodule.span ℂ {generalizedCesaroEigenvectorLog t ht m} := by
  ext f
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  change ((1 : ℂ) / ((m + 1 : ℕ) : ℂ)) • f - generalizedCesaroLogCLM t ht f = 0 ↔
    ∃ c : ℂ, c • generalizedCesaroEigenvectorLog t ht m = f
  constructor
  · intro hf
    have heig : generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f.toHolomorphic =
        ((1 : ℂ) / ((m + 1 : ℕ) : ℂ)) • f.toHolomorphic := by
      have h0 := congrArg LogGrowthHolomorphic.toHolomorphic (sub_eq_zero.mp hf).symm
      simpa using h0
    refine ⟨taylorCoeff f.toHolomorphic m, ?_⟩
    apply LogGrowthHolomorphic.ext
    rw [LogGrowthHolomorphic.toHolomorphic_smul, toHolomorphic_generalizedCesaroEigenvectorLog]
    exact (eq_smul_generalizedCesaroEigenvector ht heig).symm
  · rintro ⟨c, rfl⟩
    rw [map_smul, generalizedCesaroLogCLM_eigenvector t ht m, smul_comm, sub_self]

/-- Each eigenspace $\ker(\frac{1}{m+1} I - C_t)$ in $VH(\mathbb{D})$ is one-dimensional. -/
theorem finrank_ker_sub_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    Module.finrank ℂ
      (LinearMap.ker
        (((((1 : ℂ) / ((m + 1 : ℕ) : ℂ)) • ContinuousLinearMap.id ℂ LogGrowthHolomorphic -
          generalizedCesaroLogCLM t ht) :
            LogGrowthHolomorphic →L[ℂ] LogGrowthHolomorphic) :
            LogGrowthHolomorphic →ₗ[ℂ] LogGrowthHolomorphic)) = 1 := by
  rw [ker_sub_generalizedCesaroLogCLM t ht m]
  exact finrank_span_singleton (generalizedCesaroEigenvectorLog_ne_zero t ht m)

/-- Point spectrum of $C_t : H(\mathbb{D}) \to H(\mathbb{D})$ for $t \in [0, 1)$:
$\sigma_{\mathrm{pt}}(C_t; H(\mathbb{D})) = \{\frac{1}{m+1} : m \in \mathbb{N}\}$. -/
theorem pointSpectrum_generalizedCesaroHolomorphicCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    pointSpectrum (generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht)) =
      Set.range (fun m : ℕ ↦ (1 : ℂ) / ((m + 1 : ℕ) : ℂ)) := by
  ext μ
  rw [mem_pointSpectrum_iff_exists_ne_zero, Set.mem_range]
  constructor
  · rintro ⟨f, hf0, heig⟩
    obtain ⟨m, rfl⟩ := exists_eigenvalue_of_generalizedCesaroHolomorphicCLM
      (Ico_subset_Icc_self ht) hf0 heig
    exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨generalizedCesaroEigenvector t ht m,
      generalizedCesaroEigenvector_ne_zero t ht m,
      generalizedCesaroHolomorphicCLM_eigenvector t ht m⟩

/-- Point spectrum of $C_t : VH(\mathbb{D}) \to VH(\mathbb{D})$ for $t \in [0, 1)$:
$\sigma_{\mathrm{pt}}(C_t; VH(\mathbb{D})) = \{\frac{1}{m+1} : m \in \mathbb{N}\}$. -/
theorem pointSpectrum_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    pointSpectrum (generalizedCesaroLogCLM t ht) =
      Set.range (fun m : ℕ ↦ (1 : ℂ) / ((m + 1 : ℕ) : ℂ)) := by
  ext μ
  rw [mem_pointSpectrum_iff_exists_ne_zero, Set.mem_range]
  constructor
  · rintro ⟨f, hf0, heig⟩
    have hf_hol : f.toHolomorphic ≠ 0 := fun h0 ↦ hf0 (LogGrowthHolomorphic.ext h0)
    have heig_hol : generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht)
        f.toHolomorphic = μ • f.toHolomorphic := by
      simpa using congrArg LogGrowthHolomorphic.toHolomorphic heig
    obtain ⟨m, rfl⟩ := exists_eigenvalue_of_generalizedCesaroHolomorphicCLM
      (Ico_subset_Icc_self ht) hf_hol heig_hol
    exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨generalizedCesaroEigenvectorLog t ht m,
      generalizedCesaroEigenvectorLog_ne_zero t ht m,
      generalizedCesaroLogCLM_eigenvector t ht m⟩

/-- Zero belongs to the spectrum $\sigma(C_t; VH(\mathbb{D}))$ for every $t \in [0, 1)$
(since $C_t(VH(\mathbb{D})) \subseteq H_{v_1}^\infty \subsetneq VH(\mathbb{D})$, so $C_t$ is not
surjective on $VH(\mathbb{D})$). -/
theorem zero_mem_lchsSpectrum_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    (0 : ℂ) ∈ lchsSpectrum (generalizedCesaroLogCLM t ht) := by
  rw [mem_lchsSpectrum_iff]
  intro hres
  obtain ⟨e, he⟩ := mem_lchsResolventSet_iff_exists_equiv.mp hres
  have hsurj : Surjective (generalizedCesaroLogCLM t ht) := fun x ↦ by
    refine ⟨-(e.symm x), ?_⟩
    have hx := e.apply_symm_apply x
    have he_app : e (e.symm x) = -generalizedCesaroLogCLM t ht (e.symm x) := by
      have h := DFunLike.congr_fun he (e.symm x)
      simpa using h
    rw [map_neg, ← he_app, hx]
  let f₀ : WeightedHolomorphicInfty (logWeight 0) :=
    ⟨⟨logOneSubPow 0,
      (mem_weightedInftySubmodule_iff (logWeight 0)).mpr (memWeightedInfty_logOneSubPow 0)⟩⟩
  have hf₀ : f₀.toHolomorphic = logOneSubPow 0 := rfl
  let w : LogGrowthHolomorphic := logGrowthStepCLM 1 (cesaroLogStepCLM 0 f₀)
  obtain ⟨u, hu⟩ := hsurj w
  obtain ⟨y, hy⟩ := range_generalizedCesaroLogCLM_subset_stepZero t ht ⟨u, hu⟩
  have hy_hol : y.toHolomorphic = cesaroHolomorphicCLM (logOneSubPow 0) := by
    have h := congrArg LogGrowthHolomorphic.toHolomorphic hy
    simpa [w, hf₀] using h
  have hmem : MemWeightedInfty (logWeight 0) (cesaroHolomorphicCLM (logOneSubPow 0)) := by
    rw [← hy_hol]
    exact (mem_weightedInftySubmodule_iff (logWeight 0)).mp y.toSubtype.2
  exact not_memWeightedInfty_cesaro_logOneSubPow 0 hmem

/-- Full spectrum of $C_t : VH(\mathbb{D}) \to VH(\mathbb{D})$ for $t \in [0, 1)$:
$\sigma(C_t; VH(\mathbb{D})) = \{\frac{1}{m+1} : m \in \mathbb{N}\} \cup \{0\}$. -/
theorem lchsSpectrum_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    lchsSpectrum (generalizedCesaroLogCLM t ht) =
      Set.range (fun m : ℕ ↦ (1 : ℂ) / ((m + 1 : ℕ) : ℂ)) ∪ {0} := by
  ext μ
  by_cases hμ0 : μ = 0
  · subst hμ0
    simp [zero_mem_lchsSpectrum_generalizedCesaroLogCLM t ht]
  · rw [(isCompactLCHSOp_generalizedCesaroLogCLM t ht).mem_lchsSpectrum_iff_mem_pointSpectrum hμ0,
      pointSpectrum_generalizedCesaroLogCLM t ht]
    simp [hμ0]

/-- Combined point-spectrum and full-spectrum characterization of
$C_t : VH(\mathbb{D}) \to VH(\mathbb{D})$ for every $t \in [0, 1)$. -/
theorem spectrumGeneralizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    pointSpectrum (generalizedCesaroLogCLM t ht) =
        Set.range (fun m : ℕ ↦ (1 : ℂ) / ((m + 1 : ℕ) : ℂ)) ∧
      lchsSpectrum (generalizedCesaroLogCLM t ht) =
        Set.range (fun m : ℕ ↦ (1 : ℂ) / ((m + 1 : ℕ) : ℂ)) ∪ {0} :=
  ⟨pointSpectrum_generalizedCesaroLogCLM t ht, lchsSpectrum_generalizedCesaroLogCLM t ht⟩

end SpectrumOnVH

end Papers.arxiv_2409_11371
