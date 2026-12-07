module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Gonzalez Martinez, Juan Ricardo
   Muñoz, "Feedback boundary stabilization for the Hirota-Satsuma system with time-delay",
   arXiv:2408.15705, https://arxiv.org/abs/2408.15705. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15705.KatoSpace
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Nonlinear Forcing Operators for the Coupled Hirota–Satsuma System

This module establishes the bilinear and quadratic nonlinear source-term estimates for the
coupled Hirota–Satsuma system on `(0, L)` (`arXiv:2408.15705v2`, Proposition `pr:nl.Sou` and
equations `\eqref{eq:nl.Sou.1}`, `\eqref{eq:HS}`, `\eqref{eq:HS.2}`):

1. **Spatial $H^1 \times H^1 \to L^2$ product-derivative map**: using $H^1(0, L) \hookrightarrow
   L^\infty(0, L)$ (`TauCeti.W1p.intervalRepresentativeL`), `h1DerivMul` and `h1DerivMulCLM`
   realize `(u, v) ↦ u v_x ∈ L²(0, L)` with bound `sobolevLInftyConst L * ‖u‖ * ‖v‖`.
2. **Spatial nonlinearity on `[H¹(0, L)]²`**: `spatialNonlinearityBil` and `spatialNonlinearity`
   realize `(u, v) ↦ (u u_x + v v_x, u v_x) ∈ X₀` with explicit quadratic and Lipschitz bounds.
3. **Bochner and Kato-space $L^1(0, T; X_0)$ nonlinearities (Proposition `pr:nl.Sou`)**:
   `bochnerNonlinearity` and `katoNonlinearity` satisfy continuity (`continuous_katoNonlinearity`),
   quadratic growth (`norm_katoNonlinearity_le`), and `\eqref{eq:nl.Sou.1}`
   (`norm_katoNonlinearity_sub_le` and `exists_pos_lipschitz_katoNonlinearity`).
4. **Exact signed PDE forcing**: `hsForcing` and `katoHSForcing` encode
   `(3(u u_x + v v_x), -3 u v_x) ∈ L¹(0, T; X₀)` from `\eqref{eq:HS}` and `\eqref{eq:HS.2}`.

## Main declarations

* `Papers.«arxiv-2408.15705».sobolevLInftyConst`, `Papers.«arxiv-2408.15705».h1DerivMul`,
  `Papers.«arxiv-2408.15705».h1DerivMulCLM`: 1D $H^1 \hookrightarrow L^\infty$ constant and
  continuous bilinear map `(u, v) ↦ u v_x`.
* `Papers.«arxiv-2408.15705».spatialNonlinearityBil`,
  `Papers.«arxiv-2408.15705».spatialNonlinearity`: spatial nonlinearity `(u u_x + v v_x, u v_x)`.
* `Papers.«arxiv-2408.15705».bochnerNonlinearity`,
  `Papers.«arxiv-2408.15705».katoNonlinearity`,
  `Papers.«arxiv-2408.15705».continuous_katoNonlinearity`,
  `Papers.«arxiv-2408.15705».norm_katoNonlinearity_sub_le`,
  `Papers.«arxiv-2408.15705».exists_pos_lipschitz_katoNonlinearity`: Proposition `pr:nl.Sou` and
  estimate `\eqref{eq:nl.Sou.1}`.
* `Papers.«arxiv-2408.15705».hsForcing`, `Papers.«arxiv-2408.15705».katoHSForcing`: exact signed
  Hirota–Satsuma PDE forcing `(3(u u_x + v v_x), -3 u v_x)` and its Lipschitz/quadratic bounds.

## Source correspondence

* `main.tex` (`arXiv:2408.15705v2`):
  * `\label{pr:nl.Sou}` and `\label{eq:nl.Sou.1}`: `Papers.«arxiv-2408.15705».bochnerNonlinearity`,
    `Papers.«arxiv-2408.15705».katoNonlinearity`,
    `Papers.«arxiv-2408.15705».continuous_katoNonlinearity`,
    `Papers.«arxiv-2408.15705».norm_katoNonlinearity_sub_le`, and
    `Papers.«arxiv-2408.15705».exists_pos_lipschitz_katoNonlinearity`.
  * `\label{eq:HS}` and `\label{eq:HS.2}`: `Papers.«arxiv-2408.15705».hsForcing`,
    `Papers.«arxiv-2408.15705».katoHSForcing`, and
    `Papers.«arxiv-2408.15705».norm_katoHSForcing_sub_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_15705

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

/-! ### 1. Spatial $H^1 \times H^1 \to L^2$ product-derivative bilinear map -/

/-- Explicit $H^1(0, L) \hookrightarrow L^\infty(0, L)$ embedding constant `(L⁻¹ + 1) * √L`. -/
def sobolevLInftyConst (L : ℝ) : ℝ := (L⁻¹ + 1) * Real.sqrt L

/-- Positivity of `sobolevLInftyConst L` for `0 < L`. -/
theorem sobolevLInftyConst_pos {L : ℝ} (hL : 0 < L) : 0 < sobolevLInftyConst L := by
  unfold sobolevLInftyConst; positivity

/-- Quantitative $L^\infty(0, L)$ bound for the continuous representative of `u ∈ SpatialH1 L`. -/
theorem norm_intervalRepresentativeL_le_sobolevLInftyConst {L : ℝ} (hL : 0 < L)
    (u : SpatialH1 L) :
    ‖TauCeti.W1p.intervalRepresentativeL hL u‖ ≤ sobolevLInftyConst L * ‖u‖ := by
  have hrhs : ((L - 0)⁻¹ + 1) *
      (ENNReal.ofReal (L - 0) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
      sobolevLInftyConst L := by
    have hpow : (1 - 1 / (2 : ℝ≥0∞).toReal : ℝ) = 1 / 2 := by norm_num
    rw [sub_zero, hpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hL.le,
      ← Real.sqrt_eq_rpow, sobolevLInftyConst]
  simpa only [hrhs] using TauCeti.W1p.norm_intervalRepresentativeL_le hL u

/-- Almost-everywhere $L^\infty(0, L)$ bound `|W1p.value u x| ≤ sobolevLInftyConst L * ‖u‖`. -/
theorem ae_abs_value_le_sobolevLInftyConst {L : ℝ} (hL : 0 < L) (u : SpatialH1 L) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 L), |TauCeti.W1p.value u x| ≤ sobolevLInftyConst L * ‖u‖ := by
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL u] with x hx
  rw [hx, ← Real.norm_eq_abs]
  exact (ContinuousMap.norm_coe_le_norm _ _).trans
    (norm_intervalRepresentativeL_le_sobolevLInftyConst hL u)

private lemma memLp_h1DerivMul {L : ℝ} (hL : 0 < L) (u v : SpatialH1 L) :
    MemLp (fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.gradient v x) 2
      (volume.restrict (Ioo 0 L)) := by
  refine (Lp.memLp (TauCeti.W1p.gradient v)).of_le_mul (c := sobolevLInftyConst L * ‖u‖)
    ((Lp.aestronglyMeasurable (TauCeti.W1p.value u)).mul
      (Lp.aestronglyMeasurable (TauCeti.W1p.gradient v))) ?_
  filter_upwards [ae_abs_value_le_sobolevLInftyConst hL u] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- Product-derivative map `(u, v) ↦ u v_x` from `SpatialH1 L × SpatialH1 L` to `SpatialL2 L`. -/
def h1DerivMul {L : ℝ} (hL : 0 < L) (u v : SpatialH1 L) : SpatialL2 L :=
  (memLp_h1DerivMul hL u v).toLp _

/-- Almost-everywhere representation of `h1DerivMul hL u v` on `(0, L)`. -/
theorem h1DerivMul_ae {L : ℝ} (hL : 0 < L) (u v : SpatialH1 L) :
    h1DerivMul hL u v =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.gradient v x :=
  (memLp_h1DerivMul hL u v).coeFn_toLp

/-- Quantitative $L^2(0, L)$ bound `‖h1DerivMul hL u v‖ ≤ sobolevLInftyConst L * ‖u‖ * ‖v‖`. -/
theorem norm_h1DerivMul_le {L : ℝ} (hL : 0 < L) (u v : SpatialH1 L) :
    ‖h1DerivMul hL u v‖ ≤ sobolevLInftyConst L * ‖u‖ * ‖v‖ := by
  have hc : 0 ≤ sobolevLInftyConst L * ‖u‖ :=
    mul_nonneg (sobolevLInftyConst_pos hL).le (norm_nonneg u)
  have h1 : ‖h1DerivMul hL u v‖ ≤ ‖(sobolevLInftyConst L * ‖u‖) • TauCeti.W1p.gradient v‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h1DerivMul_ae hL u v, ae_abs_value_le_sobolevLInftyConst hL u,
      Lp.coeFn_smul (sobolevLInftyConst L * ‖u‖) (TauCeti.W1p.gradient v)] with x hm hx hs
    rw [hm, hs, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h2 : ‖(sobolevLInftyConst L * ‖u‖) • TauCeti.W1p.gradient v‖ =
      sobolevLInftyConst L * ‖u‖ * ‖TauCeti.W1p.gradient v‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc]
  exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le v) hc))

private lemma h1DerivMul_add_left {L : ℝ} (hL : 0 < L) (u₁ u₂ v : SpatialH1 L) :
    h1DerivMul hL (u₁ + u₂) v = h1DerivMul hL u₁ v + h1DerivMul hL u₂ v := by
  refine Lp.ext ?_
  filter_upwards [h1DerivMul_ae hL (u₁ + u₂) v, h1DerivMul_ae hL u₁ v, h1DerivMul_ae hL u₂ v,
    TauCeti.W1p.value_add_ae u₁ u₂,
    Lp.coeFn_add (h1DerivMul hL u₁ v) (h1DerivMul hL u₂ v)] with x h12 h1 h2 hv ha
  rw [h12, ha, Pi.add_apply, h1, h2, hv, Pi.add_apply, add_mul]

private lemma h1DerivMul_smul_left {L : ℝ} (hL : 0 < L) (c : ℝ) (u v : SpatialH1 L) :
    h1DerivMul hL (c • u) v = c • h1DerivMul hL u v := by
  refine Lp.ext ?_
  filter_upwards [h1DerivMul_ae hL (c • u) v, h1DerivMul_ae hL u v,
    TauCeti.W1p.value_smul_ae c u, Lp.coeFn_smul c (h1DerivMul hL u v)] with x hc hu hv hs
  rw [hc, hs, Pi.smul_apply, smul_eq_mul, hu, hv, Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma h1DerivMul_add_right {L : ℝ} (hL : 0 < L) (u v₁ v₂ : SpatialH1 L) :
    h1DerivMul hL u (v₁ + v₂) = h1DerivMul hL u v₁ + h1DerivMul hL u v₂ := by
  refine Lp.ext ?_
  have hg : ⇑(TauCeti.W1p.gradient (v₁ + v₂)) =ᵐ[volume.restrict (Ioo 0 L)]
      ⇑(TauCeti.W1p.gradient v₁) + ⇑(TauCeti.W1p.gradient v₂) := by
    simpa only [← TauCeti.W1p.gradientL_apply, map_add, TopologicalSpace.Opens.coe_mk] using
      Lp.coeFn_add (TauCeti.W1p.gradient v₁) (TauCeti.W1p.gradient v₂)
  filter_upwards [h1DerivMul_ae hL u (v₁ + v₂), h1DerivMul_ae hL u v₁, h1DerivMul_ae hL u v₂,
    hg, Lp.coeFn_add (h1DerivMul hL u v₁) (h1DerivMul hL u v₂)] with x h12 h1 h2 hgadd ha
  rw [h12, ha, Pi.add_apply, h1, h2, hgadd, Pi.add_apply, mul_add]

private lemma h1DerivMul_smul_right {L : ℝ} (hL : 0 < L) (c : ℝ) (u v : SpatialH1 L) :
    h1DerivMul hL u (c • v) = c • h1DerivMul hL u v := by
  refine Lp.ext ?_
  have hg : ⇑(TauCeti.W1p.gradient (c • v)) =ᵐ[volume.restrict (Ioo 0 L)]
      c • ⇑(TauCeti.W1p.gradient v) := by
    simpa only [← TauCeti.W1p.gradientL_apply, map_smul, TopologicalSpace.Opens.coe_mk] using
      Lp.coeFn_smul c (TauCeti.W1p.gradient v)
  filter_upwards [h1DerivMul_ae hL u (c • v), h1DerivMul_ae hL u v, hg,
    Lp.coeFn_smul c (h1DerivMul hL u v)] with x hcv hv hgs hs
  rw [hcv, hs, Pi.smul_apply, smul_eq_mul, hv, hgs, Pi.smul_apply, smul_eq_mul]; ring

/-- Continuous bilinear product-derivative map `SpatialH1 L →L[ℝ] SpatialH1 L →L[ℝ] SpatialL2 L`
sending `(u, v)` to `u v_x`. -/
def h1DerivMulCLM {L : ℝ} (hL : 0 < L) : SpatialH1 L →L[ℝ] SpatialH1 L →L[ℝ] SpatialL2 L :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (h1DerivMul hL) (h1DerivMul_add_left hL) (h1DerivMul_smul_left hL)
      (h1DerivMul_add_right hL) (h1DerivMul_smul_right hL))
    (sobolevLInftyConst L) (norm_h1DerivMul_le hL)

/-- Application formula for `h1DerivMulCLM`. -/
@[grind =] theorem h1DerivMulCLM_apply {L : ℝ} (hL : 0 < L) (u v : SpatialH1 L) :
    h1DerivMulCLM hL u v = h1DerivMul hL u v :=
  LinearMap.mkContinuous₂_apply _ (norm_h1DerivMul_le hL) u v

/-- Almost-everywhere spatial representation of `h1DerivMulCLM hL u v` on `(0, L)`. -/
theorem h1DerivMulCLM_ae {L : ℝ} (hL : 0 < L) (u v : SpatialH1 L) :
    h1DerivMulCLM hL u v =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.gradient v x := by
  rw [h1DerivMulCLM_apply]; exact h1DerivMul_ae hL u v

/-- Bilinear $L^2(0, L)$ norm estimate for `h1DerivMulCLM`. -/
theorem norm_h1DerivMulCLM_le {L : ℝ} (hL : 0 < L) (u v : SpatialH1 L) :
    ‖h1DerivMulCLM hL u v‖ ≤ sobolevLInftyConst L * ‖u‖ * ‖v‖ := by
  rw [h1DerivMulCLM_apply]; exact norm_h1DerivMul_le hL u v

/-! ### 2. Coupled spatial nonlinearity `(u u_x + v v_x, u v_x)` on `[H¹(0, L)]²` -/

/-- Explicit quadratic spatial nonlinearity constant `√2 * sobolevLInftyConst L`. -/
def spatialNonlinearityConst (L : ℝ) : ℝ := Real.sqrt 2 * sobolevLInftyConst L

/-- Positivity of `spatialNonlinearityConst L` for `0 < L`. -/
theorem spatialNonlinearityConst_pos {L : ℝ} (hL : 0 < L) : 0 < spatialNonlinearityConst L :=
  mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sobolevLInftyConst_pos hL)

private def spatialNonlinearityBilLinear {L : ℝ} (hL : 0 < L) :
    SpatialH1Pair L →ₗ[ℝ] SpatialH1Pair L →ₗ[ℝ] SpatialPairL2 L :=
  LinearMap.mk₂ ℝ
    (fun p₁ p₂ ↦ SpatialPairL2.mkPair
      (h1DerivMulCLM hL (SpatialH1Pair.fst p₁) (SpatialH1Pair.fst p₂) +
        h1DerivMulCLM hL (SpatialH1Pair.snd p₁) (SpatialH1Pair.snd p₂))
      (h1DerivMulCLM hL (SpatialH1Pair.fst p₁) (SpatialH1Pair.snd p₂)))
    (fun p₁ p₂ q ↦ by
      ext1
      · simp only [SpatialPairL2.fst_mkPair, SpatialPairL2.fst_add, SpatialH1Pair.fst_add,
          SpatialH1Pair.snd_add, map_add, add_apply]; abel
      · simp only [SpatialPairL2.snd_mkPair, SpatialPairL2.snd_add, SpatialH1Pair.fst_add,
          map_add, add_apply])
    (fun c p q ↦ by
      ext1 <;> simp only [SpatialPairL2.fst_mkPair, SpatialPairL2.snd_mkPair,
        SpatialPairL2.fst_smul, SpatialPairL2.snd_smul, SpatialH1Pair.fst_smul,
        SpatialH1Pair.snd_smul, map_smul, smul_apply, smul_add])
    (fun p q₁ q₂ ↦ by
      ext1
      · simp only [SpatialPairL2.fst_mkPair, SpatialPairL2.fst_add, SpatialH1Pair.fst_add,
          SpatialH1Pair.snd_add, map_add]; abel
      · simp only [SpatialPairL2.snd_mkPair, SpatialPairL2.snd_add, SpatialH1Pair.snd_add,
          map_add])
    (fun c p q ↦ by
      ext1 <;> simp only [SpatialPairL2.fst_mkPair, SpatialPairL2.snd_mkPair,
        SpatialPairL2.fst_smul, SpatialPairL2.snd_smul, SpatialH1Pair.fst_smul,
        SpatialH1Pair.snd_smul, map_smul, smul_add])

private lemma norm_spatialNonlinearityBilLinear_le {L : ℝ} (hL : 0 < L)
    (p₁ p₂ : SpatialH1Pair L) :
    ‖spatialNonlinearityBilLinear hL p₁ p₂‖ ≤ spatialNonlinearityConst L * ‖p₁‖ * ‖p₂‖ := by
  set C := sobolevLInftyConst L
  set u₁ := SpatialH1Pair.fst p₁; set v₁ := SpatialH1Pair.snd p₁
  set u₂ := SpatialH1Pair.fst p₂; set v₂ := SpatialH1Pair.snd p₂
  have hC : 0 ≤ C := (sobolevLInftyConst_pos hL).le
  have h11 := norm_h1DerivMulCLM_le hL u₁ u₂
  have h22 := norm_h1DerivMulCLM_le hL v₁ v₂
  have h12 := norm_h1DerivMulCLM_le hL u₁ v₂
  have hp1 : ‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 = ‖p₁‖ ^ 2 := (SpatialH1Pair.norm_sq_eq p₁).symm
  have hp2 : ‖u₂‖ ^ 2 + ‖v₂‖ ^ 2 = ‖p₂‖ ^ 2 := (SpatialH1Pair.norm_sq_eq p₂).symm
  have hf : ‖h1DerivMulCLM hL u₁ u₂ + h1DerivMulCLM hL v₁ v₂‖ ^ 2 ≤
      C ^ 2 * ‖p₁‖ ^ 2 * ‖p₂‖ ^ 2 := by
    have htri : ‖h1DerivMulCLM hL u₁ u₂ + h1DerivMulCLM hL v₁ v₂‖ ≤
        C * (‖u₁‖ * ‖u₂‖ + ‖v₁‖ * ‖v₂‖) := (norm_add_le _ _).trans (by linarith)
    have hcs : (‖u₁‖ * ‖u₂‖ + ‖v₁‖ * ‖v₂‖) ^ 2 ≤ ‖p₁‖ ^ 2 * ‖p₂‖ ^ 2 := by
      rw [← hp1, ← hp2]; nlinarith [sq_nonneg (‖u₁‖ * ‖v₂‖ - ‖v₁‖ * ‖u₂‖)]
    have hnn : 0 ≤ C * (‖u₁‖ * ‖u₂‖ + ‖v₁‖ * ‖v₂‖) := by positivity
    nlinarith [norm_nonneg (h1DerivMulCLM hL u₁ u₂ + h1DerivMulCLM hL v₁ v₂), sq_nonneg C]
  have hg : ‖h1DerivMulCLM hL u₁ v₂‖ ^ 2 ≤ C ^ 2 * ‖p₁‖ ^ 2 * ‖p₂‖ ^ 2 := by
    have hnn : 0 ≤ C * ‖u₁‖ * ‖v₂‖ := by positivity
    have hsq2 : ‖h1DerivMulCLM hL u₁ v₂‖ ^ 2 ≤ C ^ 2 * (‖u₁‖ ^ 2 * ‖v₂‖ ^ 2) := by
      nlinarith [norm_nonneg (h1DerivMulCLM hL u₁ v₂)]
    have hprod : ‖u₁‖ ^ 2 * ‖v₂‖ ^ 2 ≤ ‖p₁‖ ^ 2 * ‖p₂‖ ^ 2 :=
      mul_le_mul (by linarith [sq_nonneg ‖v₁‖]) (by linarith [sq_nonneg ‖u₂‖])
        (sq_nonneg _) (sq_nonneg _)
    nlinarith [sq_nonneg C]
  have hsq : ‖spatialNonlinearityBilLinear hL p₁ p₂‖ ^ 2 ≤
      (spatialNonlinearityConst L * ‖p₁‖ * ‖p₂‖) ^ 2 := by
    change ‖SpatialPairL2.mkPair _ _‖ ^ 2 ≤ _
    rw [SpatialPairL2.norm_sq_mkPair, spatialNonlinearityConst, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num)]
    linarith
  have hnn : 0 ≤ spatialNonlinearityConst L * ‖p₁‖ * ‖p₂‖ :=
    mul_nonneg (mul_nonneg (spatialNonlinearityConst_pos hL).le (norm_nonneg p₁)) (norm_nonneg p₂)
  nlinarith [norm_nonneg (spatialNonlinearityBilLinear hL p₁ p₂)]

/-- Continuous bilinear spatial nonlinearity `((u₁, v₁), (u₂, v₂)) ↦ (u₁ u₂ₓ + v₁ v₂ₓ, u₁ v₂ₓ)`
from `SpatialH1Pair L` to `SpatialPairL2 L`. -/
def spatialNonlinearityBil {L : ℝ} (hL : 0 < L) :
    SpatialH1Pair L →L[ℝ] SpatialH1Pair L →L[ℝ] SpatialPairL2 L :=
  LinearMap.mkContinuous₂ (spatialNonlinearityBilLinear hL) (spatialNonlinearityConst L)
    (norm_spatialNonlinearityBilLinear_le hL)

@[simp, grind =] theorem spatialNonlinearityBil_apply {L : ℝ} (hL : 0 < L)
    (p₁ p₂ : SpatialH1Pair L) :
    spatialNonlinearityBil hL p₁ p₂ =
      SpatialPairL2.mkPair
        (h1DerivMulCLM hL (SpatialH1Pair.fst p₁) (SpatialH1Pair.fst p₂) +
          h1DerivMulCLM hL (SpatialH1Pair.snd p₁) (SpatialH1Pair.snd p₂))
        (h1DerivMulCLM hL (SpatialH1Pair.fst p₁) (SpatialH1Pair.snd p₂)) :=
  LinearMap.mkContinuous₂_apply _ (norm_spatialNonlinearityBilLinear_le hL) p₁ p₂

/-- Bilinear bound `‖spatialNonlinearityBil hL p₁ p₂‖ ≤ spatialNonlinearityConst L * ‖p₁‖ * ‖p₂‖`.
-/
theorem norm_spatialNonlinearityBil_le {L : ℝ} (hL : 0 < L) (p₁ p₂ : SpatialH1Pair L) :
    ‖spatialNonlinearityBil hL p₁ p₂‖ ≤ spatialNonlinearityConst L * ‖p₁‖ * ‖p₂‖ :=
  norm_spatialNonlinearityBilLinear_le hL p₁ p₂

/-- Coupled quadratic spatial nonlinearity `(u, v) ↦ (u u_x + v v_x, u v_x)`. -/
def spatialNonlinearity {L : ℝ} (hL : 0 < L) (p : SpatialH1Pair L) : SpatialPairL2 L :=
  spatialNonlinearityBil hL p p

@[simp, grind =] theorem spatialNonlinearity_zero {L : ℝ} (hL : 0 < L) :
    spatialNonlinearity hL 0 = 0 := by simp [spatialNonlinearity]

/-- Almost-everywhere spatial formula for the first component `(u u_x + v v_x)`. -/
theorem fst_spatialNonlinearity_ae {L : ℝ} (hL : 0 < L) (p : SpatialH1Pair L) :
    SpatialPairL2.fst (spatialNonlinearity hL p) =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦
      TauCeti.W1p.value (SpatialH1Pair.fst p) x * TauCeti.W1p.gradient (SpatialH1Pair.fst p) x +
        TauCeti.W1p.value (SpatialH1Pair.snd p) x *
          TauCeti.W1p.gradient (SpatialH1Pair.snd p) x := by
  have hfst : SpatialPairL2.fst (spatialNonlinearity hL p) =
      h1DerivMulCLM hL (SpatialH1Pair.fst p) (SpatialH1Pair.fst p) +
        h1DerivMulCLM hL (SpatialH1Pair.snd p) (SpatialH1Pair.snd p) := by
    simp [spatialNonlinearity]
  rw [hfst]
  filter_upwards [Lp.coeFn_add (h1DerivMulCLM hL (SpatialH1Pair.fst p) (SpatialH1Pair.fst p))
      (h1DerivMulCLM hL (SpatialH1Pair.snd p) (SpatialH1Pair.snd p)),
    h1DerivMulCLM_ae hL (SpatialH1Pair.fst p) (SpatialH1Pair.fst p),
    h1DerivMulCLM_ae hL (SpatialH1Pair.snd p) (SpatialH1Pair.snd p)] with x hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2]

/-- Almost-everywhere spatial formula for the second component `(u v_x)`. -/
theorem snd_spatialNonlinearity_ae {L : ℝ} (hL : 0 < L) (p : SpatialH1Pair L) :
    SpatialPairL2.snd (spatialNonlinearity hL p) =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦
      TauCeti.W1p.value (SpatialH1Pair.fst p) x * TauCeti.W1p.gradient (SpatialH1Pair.snd p) x := by
  have hsnd : SpatialPairL2.snd (spatialNonlinearity hL p) =
      h1DerivMulCLM hL (SpatialH1Pair.fst p) (SpatialH1Pair.snd p) := by simp [spatialNonlinearity]
  rw [hsnd]; exact h1DerivMulCLM_ae hL (SpatialH1Pair.fst p) (SpatialH1Pair.snd p)

/-- Local Lipschitz bound for `spatialNonlinearity` on `[H¹(0, L)]²`. -/
theorem norm_spatialNonlinearity_sub_le {L : ℝ} (hL : 0 < L) (p₁ p₂ : SpatialH1Pair L) :
    ‖spatialNonlinearity hL p₁ - spatialNonlinearity hL p₂‖ ≤
      spatialNonlinearityConst L * (‖p₁‖ + ‖p₂‖) * ‖p₁ - p₂‖ := by
  have hsub : spatialNonlinearity hL p₁ - spatialNonlinearity hL p₂ =
      spatialNonlinearityBil hL (p₁ - p₂) p₁ + spatialNonlinearityBil hL p₂ (p₁ - p₂) := by
    rw [spatialNonlinearity, spatialNonlinearity, map_sub, sub_apply, map_sub]; abel
  rw [hsub]
  have h1 := norm_spatialNonlinearityBil_le hL (p₁ - p₂) p₁
  have h2 := norm_spatialNonlinearityBil_le hL p₂ (p₁ - p₂)
  linarith [norm_add_le (spatialNonlinearityBil hL (p₁ - p₂) p₁)
    (spatialNonlinearityBil hL p₂ (p₁ - p₂))]

/-- Quadratic bound `‖spatialNonlinearity hL p‖ ≤ spatialNonlinearityConst L * ‖p‖ ^ 2`. -/
theorem norm_spatialNonlinearity_le {L : ℝ} (hL : 0 < L) (p : SpatialH1Pair L) :
    ‖spatialNonlinearity hL p‖ ≤ spatialNonlinearityConst L * ‖p‖ ^ 2 := by
  simpa only [spatialNonlinearity, sq, mul_assoc] using norm_spatialNonlinearityBil_le hL p p

/-! ### 3. Bochner $L^2(0, T; [H¹]²) \to L^1(0, T; X₀)$ nonlinearity and Kato space estimate -/

private lemma memLp_bochnerNonlinearityBil {L T : ℝ} (hL : 0 < L)
    (p q : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :
    MemLp (fun t ↦ spatialNonlinearityBil hL (p t) (q t)) 1 (volume.restrict (Ioo 0 T)) := by
  rw [memLp_one_iff_integrable]
  have hm := (spatialNonlinearityBil hL).aestronglyMeasurable_comp₂
    (Lp.aestronglyMeasurable p) (Lp.aestronglyMeasurable q)
  have hint : Integrable (fun t ↦ spatialNonlinearityConst L * (‖p t‖ * ‖q t‖))
      (volume.restrict (Ioo 0 T)) :=
    ((Lp.memLp p).norm.integrable_mul (Lp.memLp q).norm).const_mul _
  refine hint.mono' hm (Eventually.of_forall fun t ↦ ?_)
  simpa only [mul_assoc] using norm_spatialNonlinearityBil_le hL (p t) (q t)

private lemma integral_norm_mul_le_bochner {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    (p q : Lp E 2 μ) : ∫ t, ‖p t‖ * ‖q t‖ ∂μ ≤ ‖p‖ * ‖q‖ := by
  let np : Lp ℝ 2 μ := (Lp.memLp p).norm.toLp _
  let nq : Lp ℝ 2 μ := (Lp.memLp q).norm.toLp _
  have hnp : ‖p‖ = ‖np‖ := by
    dsimp only [np]; rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable p), ← Lp.norm_def]
  have hnq : ‖q‖ = ‖nq‖ := by
    dsimp only [nq]; rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable q), ← Lp.norm_def]
  have hinner : ∫ t, ‖p t‖ * ‖q t‖ ∂μ = ⟪np, nq⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp p).norm.coeFn_toLp, (Lp.memLp q).norm.coeFn_toLp] with t hp hq
    dsimp only [np, nq]
    rw [hp, hq, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm]
  rw [hinner, hnp, hnq]; exact real_inner_le_norm np nq

private def bochnerBilFun {L T : ℝ} (hL : 0 < L)
    (p q : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :
    Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)) :=
  (memLp_bochnerNonlinearityBil hL p q).toLp _

private lemma bochnerBilFun_ae {L T : ℝ} (hL : 0 < L)
    (p q : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :
    bochnerBilFun hL p q =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ spatialNonlinearityBil hL (p t) (q t) :=
  (memLp_bochnerNonlinearityBil hL p q).coeFn_toLp

private lemma norm_bochnerBilFun_le {L T : ℝ} (hL : 0 < L)
    (p q : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :
    ‖bochnerBilFun hL p q‖ ≤ spatialNonlinearityConst L * ‖p‖ * ‖q‖ := by
  rw [L1.norm_eq_integral_norm]
  have hae : (fun t ↦ ‖bochnerBilFun hL p q t‖) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ ‖spatialNonlinearityBil hL (p t) (q t)‖ := by
    filter_upwards [bochnerBilFun_ae hL p q] with t ht; rw [ht]
  have hint1 : Integrable (fun t ↦ ‖spatialNonlinearityBil hL (p t) (q t)‖)
      (volume.restrict (Ioo 0 T)) :=
    (memLp_one_iff_integrable.mp (memLp_bochnerNonlinearityBil hL p q)).norm
  have hint2 : Integrable (fun t ↦ spatialNonlinearityConst L * (‖p t‖ * ‖q t‖))
      (volume.restrict (Ioo 0 T)) :=
    ((Lp.memLp p).norm.integrable_mul (Lp.memLp q).norm).const_mul _
  calc
    ∫ t, ‖bochnerBilFun hL p q t‖ ∂volume.restrict (Ioo 0 T)
        = ∫ t, ‖spatialNonlinearityBil hL (p t) (q t)‖ ∂volume.restrict (Ioo 0 T) :=
            integral_congr_ae hae
    _ ≤ ∫ t, spatialNonlinearityConst L * (‖p t‖ * ‖q t‖) ∂volume.restrict (Ioo 0 T) :=
        integral_mono_ae hint1 hint2 (Eventually.of_forall fun t ↦ by
          simpa only [mul_assoc] using norm_spatialNonlinearityBil_le hL (p t) (q t))
    _ = spatialNonlinearityConst L * ∫ t, ‖p t‖ * ‖q t‖ ∂volume.restrict (Ioo 0 T) :=
        integral_const_mul _ _
    _ ≤ spatialNonlinearityConst L * (‖p‖ * ‖q‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_mul_le_bochner p q)
          (spatialNonlinearityConst_pos hL).le
    _ = spatialNonlinearityConst L * ‖p‖ * ‖q‖ := by ring

private lemma bochnerBilFun_add_left {L T : ℝ} (hL : 0 < L)
    (p₁ p₂ q : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :
    bochnerBilFun hL (p₁ + p₂) q = bochnerBilFun hL p₁ q + bochnerBilFun hL p₂ q := by
  refine Lp.ext ?_
  filter_upwards [bochnerBilFun_ae hL (p₁ + p₂) q, bochnerBilFun_ae hL p₁ q,
    bochnerBilFun_ae hL p₂ q, Lp.coeFn_add p₁ p₂,
    Lp.coeFn_add (bochnerBilFun hL p₁ q) (bochnerBilFun hL p₂ q)] with t h12 h1 h2 hp ha
  rw [h12, ha, Pi.add_apply, h1, h2, hp, Pi.add_apply, map_add, add_apply]

private lemma bochnerBilFun_smul_left {L T : ℝ} (hL : 0 < L) (c : ℝ)
    (p q : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :
    bochnerBilFun hL (c • p) q = c • bochnerBilFun hL p q := by
  refine Lp.ext ?_
  filter_upwards [bochnerBilFun_ae hL (c • p) q, bochnerBilFun_ae hL p q,
    Lp.coeFn_smul c p, Lp.coeFn_smul c (bochnerBilFun hL p q)] with t hc hp hs1 hs2
  rw [hc, hs2, Pi.smul_apply, hp, hs1, Pi.smul_apply, map_smul, smul_apply]

private lemma bochnerBilFun_add_right {L T : ℝ} (hL : 0 < L)
    (p q₁ q₂ : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :
    bochnerBilFun hL p (q₁ + q₂) = bochnerBilFun hL p q₁ + bochnerBilFun hL p q₂ := by
  refine Lp.ext ?_
  filter_upwards [bochnerBilFun_ae hL p (q₁ + q₂), bochnerBilFun_ae hL p q₁,
    bochnerBilFun_ae hL p q₂, Lp.coeFn_add q₁ q₂,
    Lp.coeFn_add (bochnerBilFun hL p q₁) (bochnerBilFun hL p q₂)] with t h12 h1 h2 hq ha
  rw [h12, ha, Pi.add_apply, h1, h2, hq, Pi.add_apply, map_add]

private lemma bochnerBilFun_smul_right {L T : ℝ} (hL : 0 < L) (c : ℝ)
    (p q : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :
    bochnerBilFun hL p (c • q) = c • bochnerBilFun hL p q := by
  refine Lp.ext ?_
  filter_upwards [bochnerBilFun_ae hL p (c • q), bochnerBilFun_ae hL p q,
    Lp.coeFn_smul c q, Lp.coeFn_smul c (bochnerBilFun hL p q)] with t hc hq hs1 hs2
  rw [hc, hs2, Pi.smul_apply, hq, hs1, Pi.smul_apply, map_smul]

/-- Continuous bilinear Bochner lift `L²(0, T; [H¹]²) →L[ℝ] L²(0, T; [H¹]²) →L[ℝ] L¹(0, T; X₀)`
of `spatialNonlinearityBil hL`. -/
def bochnerNonlinearityBil {L T : ℝ} (hL : 0 < L) :
    Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T)) →L[ℝ]
      Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T)) →L[ℝ]
      Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (bochnerBilFun hL) (bochnerBilFun_add_left hL) (bochnerBilFun_smul_left hL)
      (bochnerBilFun_add_right hL) (bochnerBilFun_smul_right hL))
    (spatialNonlinearityConst L) (norm_bochnerBilFun_le hL)

/-- Bilinear $L^1(0, T; X_0)$ bound `‖bochnerNonlinearityBil hL p q‖ ≤ C_nl(L) * ‖p‖ * ‖q‖`. -/
theorem norm_bochnerNonlinearityBil_le {L T : ℝ} (hL : 0 < L)
    (p q : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :
    ‖bochnerNonlinearityBil hL p q‖ ≤ spatialNonlinearityConst L * ‖p‖ * ‖q‖ :=
  norm_bochnerBilFun_le hL p q

/-- Quadratic Bochner nonlinearity `L²(0, T; [H¹]²) → L¹(0, T; X₀)` sending `(u, v)` to
`(u u_x + v v_x, u v_x)` (Proposition `pr:nl.Sou`). -/
def bochnerNonlinearity {L T : ℝ} (hL : 0 < L)
    (p : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :
    Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)) :=
  bochnerNonlinearityBil hL p p

/-- Almost-everywhere time evaluation `bochnerNonlinearity hL p t = spatialNonlinearity hL (p t)`.
-/
theorem bochnerNonlinearity_apply_ae {L T : ℝ} (hL : 0 < L)
    (p : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :
    (bochnerNonlinearity hL p : ℝ → SpatialPairL2 L) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ spatialNonlinearity hL (p t) :=
  bochnerBilFun_ae hL p p

@[simp, grind =] theorem bochnerNonlinearity_zero {L T : ℝ} (hL : 0 < L) :
    bochnerNonlinearity hL (0 : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) = 0 := by
  simp [bochnerNonlinearity]

/-- Bilinear Lipschitz estimate for `bochnerNonlinearity` in `L¹(0, T; X₀)`. -/
theorem norm_bochnerNonlinearity_sub_le {L T : ℝ} (hL : 0 < L)
    (p₁ p₂ : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :
    ‖bochnerNonlinearity hL p₁ - bochnerNonlinearity hL p₂‖ ≤
      spatialNonlinearityConst L * (‖p₁‖ + ‖p₂‖) * ‖p₁ - p₂‖ := by
  have hsub : bochnerNonlinearity hL p₁ - bochnerNonlinearity hL p₂ =
      bochnerNonlinearityBil hL (p₁ - p₂) p₁ + bochnerNonlinearityBil hL p₂ (p₁ - p₂) := by
    rw [bochnerNonlinearity, bochnerNonlinearity, map_sub, sub_apply, map_sub]; abel
  rw [hsub]
  have h1 := norm_bochnerNonlinearityBil_le hL (p₁ - p₂) p₁
  have h2 := norm_bochnerNonlinearityBil_le hL p₂ (p₁ - p₂)
  linarith [norm_add_le (bochnerNonlinearityBil hL (p₁ - p₂) p₁)
    (bochnerNonlinearityBil hL p₂ (p₁ - p₂))]

/-- Quadratic $L^1(0, T; X_0)$ bound `‖bochnerNonlinearity hL p‖ ≤ C_nl(L) * ‖p‖ ^ 2`. -/
theorem norm_bochnerNonlinearity_le {L T : ℝ} (hL : 0 < L)
    (p : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :
    ‖bochnerNonlinearity hL p‖ ≤ spatialNonlinearityConst L * ‖p‖ ^ 2 := by
  simpa only [bochnerNonlinearity, sq, mul_assoc] using norm_bochnerNonlinearityBil_le hL p p

/-- Continuity of `bochnerNonlinearity hL : L²(0, T; [H¹]²) → L¹(0, T; X₀)`. -/
theorem continuous_bochnerNonlinearity {L T : ℝ} (hL : 0 < L) :
    Continuous (bochnerNonlinearity (T := T) hL) :=
  (bochnerNonlinearityBil (T := T) hL).continuous₂.comp₂ continuous_id continuous_id

/-- Explicit Lipschitz constant `spatialNonlinearityConst L * (T + 1)` on `KatoSpace L T`. -/
def katoNonlinearityConst (L T : ℝ) : ℝ := spatialNonlinearityConst L * (T + 1)

/-- Positivity of `katoNonlinearityConst L T` when `0 < L` and `0 < T`. -/
theorem katoNonlinearityConst_pos {L T : ℝ} (hL : 0 < L) [Fact (0 < T)] :
    0 < katoNonlinearityConst L T :=
  mul_pos (spatialNonlinearityConst_pos hL) (by linarith [(Fact.out : 0 < T)])

/-- Nonlinearity `(u, v) ∈ KatoSpace L T ↦ (u u_x + v v_x, u v_x) ∈ L¹(0, T; X₀)`
(Proposition `pr:nl.Sou`). -/
def katoNonlinearity {L T : ℝ} (hL : 0 < L) [Fact (0 < T)] (w : KatoSpace L T) :
    Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)) :=
  bochnerNonlinearity hL w.sobolev

@[simp, grind =] theorem katoNonlinearity_apply {L T : ℝ} (hL : 0 < L) [Fact (0 < T)]
    (w : KatoSpace L T) :
    katoNonlinearity hL w = bochnerNonlinearity hL w.sobolev := by rfl

/-- Vanishing of `katoNonlinearity` at `0 : KatoSpace L T`. -/
@[grind =] theorem katoNonlinearity_zero {L T : ℝ} (hL : 0 < L) [Fact (0 < T)] :
    katoNonlinearity hL (0 : KatoSpace L T) = 0 := by
  rw [katoNonlinearity_apply, KatoSpace.sobolev_zero, bochnerNonlinearity_zero]

/-- Almost-everywhere evaluation of `katoNonlinearity hL w` on `(0, T)`. -/
theorem katoNonlinearity_apply_ae {L T : ℝ} (hL : 0 < L) [Fact (0 < T)] (w : KatoSpace L T) :
    (katoNonlinearity hL w : ℝ → SpatialPairL2 L) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ spatialNonlinearity hL (w.sobolev t) :=
  bochnerNonlinearity_apply_ae hL w.sobolev

/-- Set-integral representation of `‖katoNonlinearity hL w₁ - katoNonlinearity hL w₂‖` matching
the LHS of `\eqref{eq:nl.Sou.1}`. -/
theorem norm_katoNonlinearity_sub_eq_integral {L T : ℝ} (hL : 0 < L) [Fact (0 < T)]
    (w₁ w₂ : KatoSpace L T) :
    ‖katoNonlinearity hL w₁ - katoNonlinearity hL w₂‖ =
      ∫ t in Ioo 0 T, ‖spatialNonlinearity hL (w₁.sobolev t) -
        spatialNonlinearity hL (w₂.sobolev t)‖ := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (katoNonlinearity hL w₁) (katoNonlinearity hL w₂),
    katoNonlinearity_apply_ae hL w₁, katoNonlinearity_apply_ae hL w₂] with t hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2]

/-- **Equation `\eqref{eq:nl.Sou.1}` (`Prop pr:nl.Sou`)**: local Lipschitz estimate in
`L¹(0, T; X₀)` on `KatoSpace L T` with explicit constant `katoNonlinearityConst L T > 0`. -/
theorem norm_katoNonlinearity_sub_le {L T : ℝ} (hL : 0 < L) [Fact (0 < T)]
    (w₁ w₂ : KatoSpace L T) :
    ‖katoNonlinearity hL w₁ - katoNonlinearity hL w₂‖ ≤
      katoNonlinearityConst L T * (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖ := by
  have hT : 0 ≤ T + 1 := by linarith [(Fact.out : 0 < T)]
  have hs1 := KatoSpace.norm_sobolev_le_mul_norm w₁
  have hs2 := KatoSpace.norm_sobolev_le_mul_norm w₂
  have hs12 : ‖w₁.sobolev - w₂.sobolev‖ ≤ Real.sqrt (T + 1) * ‖w₁ - w₂‖ := by
    simpa only [KatoSpace.sobolev_sub] using KatoSpace.norm_sobolev_le_mul_norm (w₁ - w₂)
  have hC := (spatialNonlinearityConst_pos hL).le
  calc
    ‖katoNonlinearity hL w₁ - katoNonlinearity hL w₂‖
        ≤ spatialNonlinearityConst L * (‖w₁.sobolev‖ + ‖w₂.sobolev‖) *
            ‖w₁.sobolev - w₂.sobolev‖ :=
          norm_bochnerNonlinearity_sub_le hL w₁.sobolev w₂.sobolev
    _ ≤ spatialNonlinearityConst L *
          (Real.sqrt (T + 1) * ‖w₁‖ + Real.sqrt (T + 1) * ‖w₂‖) *
          (Real.sqrt (T + 1) * ‖w₁ - w₂‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) hC) hs12
          (norm_nonneg _) (mul_nonneg hC (by positivity))
    _ = spatialNonlinearityConst L * (Real.sqrt (T + 1) * Real.sqrt (T + 1)) *
          (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖ := by ring
    _ = katoNonlinearityConst L T * (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖ := by
        rw [Real.mul_self_sqrt hT, katoNonlinearityConst]

/-- Quadratic estimate `‖katoNonlinearity hL w‖ ≤ katoNonlinearityConst L T * ‖w‖ ^ 2`. -/
theorem norm_katoNonlinearity_le {L T : ℝ} (hL : 0 < L) [Fact (0 < T)] (w : KatoSpace L T) :
    ‖katoNonlinearity hL w‖ ≤ katoNonlinearityConst L T * ‖w‖ ^ 2 := by
  simpa only [katoNonlinearity_zero, sub_zero, norm_zero, add_zero, sq, mul_assoc] using
    norm_katoNonlinearity_sub_le hL w 0

/-- Continuity of `katoNonlinearity hL : KatoSpace L T → L¹(0, T; X₀)` (`Prop pr:nl.Sou`). -/
theorem continuous_katoNonlinearity {L T : ℝ} (hL : 0 < L) [Fact (0 < T)] :
    Continuous (katoNonlinearity (T := T) hL) := by
  have hsob : Continuous (KatoSpace.sobolev : KatoSpace L T → _) := by
    have heq : (KatoSpace.sobolevCLM : KatoSpace L T → _) = KatoSpace.sobolev :=
      funext KatoSpace.sobolevCLM_apply
    simpa only [heq] using (KatoSpace.sobolevCLM (L := L) (T := T)).continuous
  exact (continuous_bochnerNonlinearity hL).comp hsob

/-- **Proposition `pr:nl.Sou` (`\eqref{eq:nl.Sou.1}`)**: existence of `K > 0` satisfying the
bilinear local-Lipschitz estimate in `L¹(0, T; X₀)` on `KatoSpace L T`. -/
theorem exists_pos_lipschitz_katoNonlinearity {L T : ℝ} (hL : 0 < L) [Fact (0 < T)] :
    ∃ K > 0, ∀ w₁ w₂ : KatoSpace L T,
      ‖katoNonlinearity hL w₁ - katoNonlinearity hL w₂‖ ≤ K * (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖ :=
  ⟨katoNonlinearityConst L T, katoNonlinearityConst_pos hL, norm_katoNonlinearity_sub_le hL⟩

/-! ### 4. Exact signed Hirota–Satsuma PDE forcing `(3(u u_x + v v_x), -3 u v_x)` -/

/-- Continuous linear sign-and-scaling operator `(f₁, f₂) ↦ (3 f₁, -3 f₂)` on `SpatialPairL2 L`
converting `(u u_x + v v_x, u v_x)` into the RHS of `\eqref{eq:HS}` / `\eqref{eq:HS.2}`. -/
def hsSignCLM (L : ℝ) : SpatialPairL2 L →L[ℝ] SpatialPairL2 L :=
  LinearMap.mkContinuous
    { toFun := fun uv ↦
        SpatialPairL2.mkPair ((3 : ℝ) • SpatialPairL2.fst uv) ((-3 : ℝ) • SpatialPairL2.snd uv)
      map_add' := fun uv₁ uv₂ ↦ by
        ext1 <;> simp only [SpatialPairL2.fst_mkPair, SpatialPairL2.snd_mkPair,
          SpatialPairL2.fst_add, SpatialPairL2.snd_add, smul_add]
      map_smul' := fun c uv ↦ by
        ext1 <;> simp only [SpatialPairL2.fst_mkPair, SpatialPairL2.snd_mkPair,
          SpatialPairL2.fst_smul, SpatialPairL2.snd_smul, RingHom.id_apply] <;>
          exact smul_comm _ c _ }
    3
    (fun uv ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖SpatialPairL2.mkPair ((3 : ℝ) • SpatialPairL2.fst uv)
          ((-3 : ℝ) • SpatialPairL2.snd uv)‖ ^ 2 = (3 * ‖uv‖) ^ 2 := by
        rw [SpatialPairL2.norm_sq_mkPair, mul_pow, SpatialPairL2.norm_sq_eq, norm_smul, norm_smul]
        norm_num; ring
      nlinarith [norm_nonneg (SpatialPairL2.mkPair ((3 : ℝ) • SpatialPairL2.fst uv)
        ((-3 : ℝ) • SpatialPairL2.snd uv)), norm_nonneg uv])

@[simp, grind =] theorem fst_hsSignCLM {L : ℝ} (uv : SpatialPairL2 L) :
    SpatialPairL2.fst (hsSignCLM L uv) = (3 : ℝ) • SpatialPairL2.fst uv := by simp [hsSignCLM]

@[simp, grind =] theorem snd_hsSignCLM {L : ℝ} (uv : SpatialPairL2 L) :
    SpatialPairL2.snd (hsSignCLM L uv) = (-3 : ℝ) • SpatialPairL2.snd uv := by simp [hsSignCLM]

/-- Operator norm bound `‖hsSignCLM L‖ ≤ 3`. -/
theorem norm_hsSignCLM_le (L : ℝ) : ‖hsSignCLM L‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- Exact spatial Hirota–Satsuma forcing `(3(u u_x + v v_x), -3 u v_x)` on `SpatialH1Pair L`
matching `\eqref{eq:HS}` and `\eqref{eq:HS.2}`. -/
def hsForcing {L : ℝ} (hL : 0 < L) (p : SpatialH1Pair L) : SpatialPairL2 L :=
  hsSignCLM L (spatialNonlinearity hL p)

/-- Explicit pair representation `(3 • (u u_x + v v_x), (-3) • u v_x)` of `hsForcing hL p`. -/
theorem hsForcing_eq_mkPair {L : ℝ} (hL : 0 < L) (p : SpatialH1Pair L) :
    hsForcing hL p =
      SpatialPairL2.mkPair
        ((3 : ℝ) • (h1DerivMulCLM hL (SpatialH1Pair.fst p) (SpatialH1Pair.fst p) +
          h1DerivMulCLM hL (SpatialH1Pair.snd p) (SpatialH1Pair.snd p)))
        ((-3 : ℝ) • h1DerivMulCLM hL (SpatialH1Pair.fst p) (SpatialH1Pair.snd p)) := by
  ext1 <;> simp [hsForcing, spatialNonlinearity]

@[simp, grind =] theorem hsForcing_zero {L : ℝ} (hL : 0 < L) : hsForcing hL 0 = 0 := by
  simp [hsForcing]

/-- Almost-everywhere spatial formula `3 * (u u_x + v v_x)` for the first component of
`hsForcing hL p`. -/
theorem fst_hsForcing_ae {L : ℝ} (hL : 0 < L) (p : SpatialH1Pair L) :
    SpatialPairL2.fst (hsForcing hL p) =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦
      3 * (TauCeti.W1p.value (SpatialH1Pair.fst p) x *
          TauCeti.W1p.gradient (SpatialH1Pair.fst p) x +
        TauCeti.W1p.value (SpatialH1Pair.snd p) x *
          TauCeti.W1p.gradient (SpatialH1Pair.snd p) x) := by
  rw [hsForcing, fst_hsSignCLM]
  filter_upwards [Lp.coeFn_smul (3 : ℝ) (SpatialPairL2.fst (spatialNonlinearity hL p)),
    fst_spatialNonlinearity_ae hL p] with x hsmul hae
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hae]

/-- Almost-everywhere spatial formula `-3 * (u v_x)` for the second component of
`hsForcing hL p`. -/
theorem snd_hsForcing_ae {L : ℝ} (hL : 0 < L) (p : SpatialH1Pair L) :
    SpatialPairL2.snd (hsForcing hL p) =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦
      -3 * (TauCeti.W1p.value (SpatialH1Pair.fst p) x *
        TauCeti.W1p.gradient (SpatialH1Pair.snd p) x) := by
  rw [hsForcing, snd_hsSignCLM]
  filter_upwards [Lp.coeFn_smul (-3 : ℝ) (SpatialPairL2.snd (spatialNonlinearity hL p)),
    snd_spatialNonlinearity_ae hL p] with x hsmul hae
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hae]

/-- Exact signed Hirota–Satsuma PDE forcing `(3(u u_x + v v_x), -3 u v_x) ∈ L¹(0, T; X₀)` on
`KatoSpace L T` (`\eqref{eq:HS}` and `\eqref{eq:HS.2}`). -/
def katoHSForcing {L T : ℝ} (hL : 0 < L) [Fact (0 < T)] (w : KatoSpace L T) :
    Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)) :=
  (hsSignCLM L).compLpL 1 (volume.restrict (Ioo 0 T)) (katoNonlinearity hL w)

@[simp, grind =] theorem katoHSForcing_zero {L T : ℝ} (hL : 0 < L) [Fact (0 < T)] :
    katoHSForcing hL (0 : KatoSpace L T) = 0 := by
  rw [katoHSForcing, katoNonlinearity_zero, map_zero]

/-- Almost-everywhere time evaluation `katoHSForcing hL w t = hsForcing hL (w.sobolev t)`. -/
theorem katoHSForcing_apply_ae {L T : ℝ} (hL : 0 < L) [Fact (0 < T)] (w : KatoSpace L T) :
    (katoHSForcing hL w : ℝ → SpatialPairL2 L) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ hsForcing hL (w.sobolev t) := by
  rw [katoHSForcing]
  filter_upwards [(hsSignCLM L).coeFn_compLpL (katoNonlinearity hL w),
    katoNonlinearity_apply_ae hL w] with t h1 h2
  rw [h1, h2]; rfl

/-- Local Lipschitz bound for `katoHSForcing hL` in `L¹(0, T; X₀)` on `KatoSpace L T`. -/
theorem norm_katoHSForcing_sub_le {L T : ℝ} (hL : 0 < L) [Fact (0 < T)]
    (w₁ w₂ : KatoSpace L T) :
    ‖katoHSForcing hL w₁ - katoHSForcing hL w₂‖ ≤
      3 * katoNonlinearityConst L T * (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖ := by
  rw [katoHSForcing, katoHSForcing, ← map_sub]
  have h1 : ‖(hsSignCLM L).compLpL 1 (volume.restrict (Ioo 0 T))
      (katoNonlinearity hL w₁ - katoNonlinearity hL w₂)‖ ≤
      3 * ‖katoNonlinearity hL w₁ - katoNonlinearity hL w₂‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.norm_compLpL_le (hsSignCLM L)).trans (norm_hsSignCLM_le L))
        (norm_nonneg _))
  have h2 := norm_katoNonlinearity_sub_le hL w₁ w₂
  linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3)]

/-- Quadratic bound `‖katoHSForcing hL w‖ ≤ 3 * katoNonlinearityConst L T * ‖w‖ ^ 2`. -/
theorem norm_katoHSForcing_le {L T : ℝ} (hL : 0 < L) [Fact (0 < T)] (w : KatoSpace L T) :
    ‖katoHSForcing hL w‖ ≤ 3 * katoNonlinearityConst L T * ‖w‖ ^ 2 := by
  simpa only [katoHSForcing_zero, sub_zero, norm_zero, add_zero, sq, mul_assoc] using
    norm_katoHSForcing_sub_le hL w 0

/-- Continuity of `katoHSForcing hL : KatoSpace L T → L¹(0, T; X₀)`. -/
theorem continuous_katoHSForcing {L T : ℝ} (hL : 0 < L) [Fact (0 < T)] :
    Continuous (katoHSForcing (T := T) hL) :=
  ((hsSignCLM L).compLpL 1 (volume.restrict (Ioo 0 T))).continuous.comp
    (continuous_katoNonlinearity hL)

end Papers.arxiv_2408_15705

end
