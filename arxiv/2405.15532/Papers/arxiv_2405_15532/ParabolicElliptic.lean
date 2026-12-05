module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSpectrum
public import Papers.arxiv_2405_15532.Trajectory

import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainLipschitz
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# 2D Smooth-Domain Sobolev Embeddings, Poincaré–Wirtinger, and Neumann `H²` Lift

This module establishes the 2D smooth-domain Sobolev embeddings (`H²(𝒰) ↪ L^∞(𝒰)`,
`H¹(𝒰) ↪ L⁴(𝒰)`, trilinear `L²(𝒰) × H¹(𝒰) × H¹(𝒰) → L¹(𝒰)`), the mean-zero
Poincaré–Wirtinger inequality, Green's identity on `H²_N(𝒰)`, and the homogeneous Neumann
elliptic lift `R = (-Δ_N + I)⁻¹ : L²(𝒰) →L[ℝ] H²_N(𝒰)` for `arXiv:2405.15532v1`, proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.15532».exists_ae_abs_le_of_wkp_two_dim2`, `exists_l4_bound_w1p_dim2`,
  `exists_trilinear_l2_w1p_dim2`, `exists_mean_poincare_w1p_dim2`: 2D Sobolev & Poincaré bounds.
- `Papers.«arxiv-2405.15532».neumannCompatibleW2p_inner_gradient_eq_dim2`,
  `exists_neumannEllipticLift_dim2`: Green's identity and Neumann resolvent lift `L² →L[ℝ] H²_N`.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 2 (`\label{E2.3}`–`\label{E2.4}`), Section 3 (`\label{S3}`), Section 6 (`\label{S6}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology TauCeti TauCeti.PDE
  PaperLib.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology ZeroAtInfty

/-! ### Section 1: 2D Smooth-Domain Sobolev and Poincaré Estimates -/

/-- Two-dimensional Sobolev embedding `H²(𝒰) ↪ L^∞(𝒰)` on a smooth bounded domain `𝒰 ⊂ ℝ²`:
there exists `C > 0` such that `|u(x)| ≤ C ‖u‖_{H²(𝒰)}` almost everywhere on `𝒰`. -/
theorem exists_ae_abs_le_of_wkp_two_dim2
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Wkp volume 𝒰 2 2,
      ∀ᵐ x ∂volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        |(Wkp.value 2 u : EuclideanSpace ℝ (Fin 2) → ℝ) x| ≤ C * ‖u‖ := by
  obtain ⟨E, hres, _⟩ := exists_smoothDomainSeeleyExtension (by norm_num : 2 ≤ 2) h𝒰
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) < 2 * 2 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  let emb : Wkp volume 𝒰 2 2 →L[ℝ] C₀(EuclideanSpace ℝ (Fin 2), ℝ) :=
    (Wkp.toZeroAtInfty hdim).comp (E 2)
  refine ⟨‖emb‖ + 1, by positivity, fun u ↦ ?_⟩
  have hval_res : (Wkp.value 2 u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (E 2 u) : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    simpa only [hres 2 u] using Wkp.value_restrictL_ae (le_top : 𝒰 ≤ ⊤) 2 (E 2 u)
  have hval_c0 : (Wkp.value 2 (E 2 u) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (emb u : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    ae_restrict_of_ae (Wkp.value_ae_eq_toZeroAtInfty hdim (E 2 u))
  filter_upwards [hval_res, hval_c0] with x hx1 hx2
  rw [hx1, hx2, ← Real.norm_eq_abs]
  calc ‖emb u x‖
      = ‖(emb u).toBCF x‖ := rfl
    _ ≤ ‖(emb u).toBCF‖ := BoundedContinuousFunction.norm_coe_le_norm (emb u).toBCF x
    _ = ‖emb u‖ := ZeroAtInftyContinuousMap.norm_toBCF_eq_norm
    _ ≤ ‖emb‖ * ‖u‖ := emb.le_opNorm u
    _ ≤ (‖emb‖ + 1) * ‖u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)

/-- Two-dimensional subcritical Sobolev embedding `H¹(𝒰) ↪ L⁴(𝒰)` on a smooth bounded domain. -/
theorem exists_l4_bound_w1p_dim2
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : W1p volume 𝒰 2,
      MemLp (W1p.value v) 4 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      eLpNorm (W1p.value v) 4 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        ENNReal.ofReal C * ‖v‖ₑ := by
  have hgap : (2 : ℝ≥0∞)⁻¹ < (4 : ℝ≥0∞)⁻¹ + ((2 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [Nat.cast_two, add_comm]
    exact ENNReal.lt_add_right (ENNReal.inv_ne_top.mpr (by norm_num))
      (ENNReal.inv_ne_zero.mpr (by norm_num))
  obtain ⟨C₀, hC₀⟩ := exists_subcritical_sobolev_eLpNorm_le (by norm_num : 1 ≤ 2) h𝒰
    (s := 4) (by norm_num) hgap
  refine ⟨(C₀ : ℝ) + 1, by positivity, fun v ↦ ?_⟩
  have hle : eLpNorm (W1p.value v) 4 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      ENNReal.ofReal ((C₀ : ℝ) + 1) * ‖v‖ₑ := by
    refine (hC₀ v).trans (mul_le_mul_left ?_ ‖v‖ₑ)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top), hle⟩

private lemma exists_memLp_sq_two_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 4 μ) {B : ℝ} (hB : 0 ≤ B)
    (hle : eLpNorm f 4 μ ≤ ENNReal.ofReal B) :
    ∃ hmem : MemLp (fun x ↦ f x ^ 2) 2 μ, ‖hmem.toLp (fun x ↦ f x ^ 2)‖ ≤ B ^ 2 := by
  have hf_meas : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun x ↦ f x ^ 2) μ := hf_meas.pow 2
  have hint_eq : (∫⁻ x, ‖f x ^ 2‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) =
      ∫⁻ x, ‖f x‖ₑ ^ (4 : ℝ≥0∞).toReal ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [eNorm_pow, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      show (4 : ℝ≥0∞).toReal = 4 by norm_num, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have heLp_eq : eLpNorm (fun x ↦ f x ^ 2) 2 μ = eLpNorm f 4 μ ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
        (by norm_num : (4 : ℝ≥0∞) ≠ ⊤) hf_meas, hint_eq, ← ENNReal.rpow_mul]
    norm_num
  have hmem : MemLp (fun x ↦ f x ^ 2) 2 μ := by
    rw [MemLp, heLp_eq]
    exact ENNReal.rpow_lt_top_of_nonneg zero_le_two hf.eLpNorm_lt_top.ne
  refine ⟨hmem, ?_⟩
  rw [Lp.norm_toLp, heLp_eq]
  have hle2 : eLpNorm f 4 μ ^ (2 : ℝ) ≤ ENNReal.ofReal (B ^ 2) := by
    have hpow : ENNReal.ofReal (B ^ 2) = ENNReal.ofReal B ^ (2 : ℝ) := by
      rw [show (B ^ 2 : ℝ) = B ^ (2 : ℝ) by norm_num, ENNReal.ofReal_rpow_of_nonneg hB zero_le_two]
    rw [hpow]
    exact ENNReal.rpow_le_rpow hle zero_le_two
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg B) hle2

/-- Trilinear `L²(𝒰) × H¹(𝒰) × H¹(𝒰) → L¹(𝒰)` estimate on a smooth bounded 2D domain:
`∫_𝒰 |u v w| ≤ C ‖u‖_{L²(𝒰)} ‖v‖_{H¹(𝒰)} ‖w‖_{H¹(𝒰)}`. -/
theorem exists_trilinear_l2_w1p_dim2
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : SpatialL2 𝒰) (v w : W1p volume 𝒰 2),
        Integrable (fun x ↦ |u x * W1p.value v x * W1p.value w x|)
          (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
          |u x * W1p.value v x * W1p.value w x|) ≤ C * ‖u‖ * ‖v‖ * ‖w‖ := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨C₀, hC₀_pos, hL4⟩ := exists_l4_bound_w1p_dim2 h𝒰
  refine ⟨C₀ ^ 2, by positivity, fun u v w ↦ ?_⟩
  have hv4 : eLpNorm (W1p.value v) 4 μ ≤ ENNReal.ofReal (C₀ * ‖v‖) := by
    refine (hL4 v).2.trans_eq ?_
    rw [ENNReal.ofReal_mul hC₀_pos.le, ofReal_norm]
  have hw4 : eLpNorm (W1p.value w) 4 μ ≤ ENNReal.ofReal (C₀ * ‖w‖) := by
    refine (hL4 w).2.trans_eq ?_
    rw [ENNReal.ofReal_mul hC₀_pos.le, ofReal_norm]
  obtain ⟨hv2, hv2_bd⟩ := exists_memLp_sq_two_of_memLp_four (hL4 v).1 (by positivity) hv4
  obtain ⟨hw2, hw2_bd⟩ := exists_memLp_sq_two_of_memLp_four (hL4 w).1 (by positivity) hw4
  let v2Lp := hv2.toLp (fun x ↦ W1p.value v x ^ 2)
  let w2Lp := hw2.toLp (fun x ↦ W1p.value w x ^ 2)
  have hvw_meas : AEStronglyMeasurable (fun x ↦ |W1p.value v x * W1p.value w x|) μ :=
    ((Lp.aestronglyMeasurable (W1p.value v)).mul (Lp.aestronglyMeasurable (W1p.value w))).norm
  have hvw_mem : MemLp (fun x ↦ |W1p.value v x * W1p.value w x|) 2 μ := by
    rw [memLp_two_iff_integrable_sq hvw_meas]
    refine (hv2.integrable_mul hw2).congr (.of_forall fun x ↦ ?_)
    change W1p.value v x ^ 2 * W1p.value w x ^ 2 = |W1p.value v x * W1p.value w x| ^ 2
    rw [sq_abs, mul_pow]
  let vwLp := hvw_mem.toLp (fun x ↦ |W1p.value v x * W1p.value w x|)
  have hvw_norm : ‖vwLp‖ ≤ C₀ ^ 2 * ‖v‖ * ‖w‖ := by
    have hsq : ‖vwLp‖ ^ 2 ≤ (C₀ ^ 2 * ‖v‖ * ‖w‖) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq vwLp]
      have heq : ∫ x, ‖vwLp x‖ ^ 2 ∂μ = ⟪v2Lp, w2Lp⟫_ℝ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hvw_mem.coeFn_toLp, hv2.coeFn_toLp, hw2.coeFn_toLp] with x h1 h2 h3
        change ‖vwLp x‖ ^ 2 = ⟪v2Lp x, w2Lp x⟫_ℝ
        rw [h1, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, h2, h3, RCLike.inner_apply,
          conj_trivial, mul_comm]
      rw [heq]
      calc ⟪v2Lp, w2Lp⟫_ℝ
          ≤ ‖v2Lp‖ * ‖w2Lp‖ := real_inner_le_norm v2Lp w2Lp
        _ ≤ (C₀ * ‖v‖) ^ 2 * (C₀ * ‖w‖) ^ 2 :=
            mul_le_mul hv2_bd hw2_bd (norm_nonneg _) (sq_nonneg _)
        _ = (C₀ ^ 2 * ‖v‖ * ‖w‖) ^ 2 := by ring
    nlinarith [norm_nonneg vwLp, show 0 ≤ C₀ ^ 2 * ‖v‖ * ‖w‖ by positivity]
  have hu_abs : MemLp (fun x ↦ |u x|) 2 μ := (Lp.memLp u).norm
  let uLp := hu_abs.toLp (fun x ↦ |u x|)
  have hu_norm : ‖uLp‖ ≤ ‖u‖ :=
    Lp.norm_le_norm_of_ae_le (hu_abs.coeFn_toLp.mono fun x hx ↦ by
      rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])
  have hint_prod : Integrable (fun x ↦ uLp x * vwLp x) μ :=
    (Lp.memLp uLp).integrable_mul (Lp.memLp vwLp)
  have hae_eq : (fun x ↦ uLp x * vwLp x) =ᵐ[μ]
      fun x ↦ |u x * W1p.value v x * W1p.value w x| := by
    filter_upwards [hu_abs.coeFn_toLp, hvw_mem.coeFn_toLp] with x hu1 hvw1
    rw [hu1, hvw1, ← abs_mul, ← mul_assoc]
  refine ⟨hint_prod.congr hae_eq, ?_⟩
  have hint_eq : (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      |u x * W1p.value v x * W1p.value w x|) = ⟪uLp, vwLp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (hae_eq.symm.mono fun x hx ↦ ?_)
    dsimp only at hx
    change |u x * W1p.value v x * W1p.value w x| = ⟪uLp x, vwLp x⟫_ℝ
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint_eq]
  calc ⟪uLp, vwLp⟫_ℝ
      ≤ ‖uLp‖ * ‖vwLp‖ := real_inner_le_norm uLp vwLp
    _ ≤ ‖u‖ * (C₀ ^ 2 * ‖v‖ * ‖w‖) :=
        mul_le_mul hu_norm hvw_norm (norm_nonneg _) (norm_nonneg _)
    _ = C₀ ^ 2 * ‖u‖ * ‖v‖ * ‖w‖ := by ring

/-- Mean-zero Poincaré–Wirtinger inequality on a smooth bounded connected 2D domain `𝒰 ⊂ ℝ²`. -/
theorem exists_mean_poincare_w1p_dim2
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ u : W1p volume 𝒰 2,
      let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
        h𝒰.isFiniteMeasure_restrict
      ‖W1p.value u - Lp.const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
          (⨍ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), W1p.value u x)‖ ≤
        C_P * ‖W1p.gradient u‖ := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    h𝒰.isFiniteMeasure_restrict
  obtain ⟨C, hC_nn, hPW⟩ := exists_poincare_wirtinger_smoothDomain (by norm_num : 2 ≤ 2) h𝒰
  exact ⟨C + 1, by positivity, fun u ↦
    (hPW u).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩

/-! ### Section 2: Homogeneous Neumann `H²` Elliptic Lift and Green's Identity -/

/-- Green's identity on `H¹(𝒰)` for any homogeneous Neumann compatible `W ∈ H²_N(𝒰)`:
`⟪∇W, ∇v⟫_{L²(𝒰)} = -⟪Δ_w W, v⟫_{L²(𝒰)}` for all `v ∈ H¹(𝒰)`. -/
theorem neumannCompatibleW2p_inner_gradient_eq_dim2
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {W : Wkp volume 𝒰 2 2} (hW : IsNeumannCompatibleW2p 𝒰 2 W)
    (v : W1p volume 𝒰 2) :
    ⟪W1p.gradient (Wkp.firstOrder 1 W), W1p.gradient v⟫_ℝ =
      -⟪wkpWeakLaplacian W, W1p.value v⟫_ℝ := by
  obtain ⟨E, hres, _⟩ := exists_smoothDomainSeeleyExtension (by decide : 2 ≤ 2) h𝒰
  let resL : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 2 →L[ℝ] W1p volume 𝒰 2 :=
    W1p.restrictL (le_top : 𝒰 ≤ ⊤)
  let Φ₁ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 2 →L[ℝ] ℝ :=
    (innerSL ℝ (W1p.gradient (Wkp.firstOrder 1 W))).comp (W1p.gradientL.comp resL)
  let Φ₂ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 2 →L[ℝ] ℝ :=
    -((innerSL ℝ (wkpWeakLaplacian W)).comp (W1p.valueL.comp resL))
  have hdense : DenseRange (W1p.ofTestFunctionₗ volume
      (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 2) :=
    W1p.denseRange_ofTestFunctionₗ_top (mu := volume)
      (E := EuclideanSpace ℝ (Fin 2)) (p := 2) ENNReal.ofNat_ne_top
  have heq : (Φ₁ : W1p volume ⊤ 2 → ℝ) = Φ₂ :=
    hdense.equalizer Φ₁.continuous Φ₂.continuous <| funext fun φ ↦ by
      let vφ := resL (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
      have hval_ae : (W1p.value vφ : EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] φ :=
        W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : 𝒰 ≤ ⊤) φ
      have hgrad_ae : (W1p.gradient vφ : EuclideanSpace ℝ (Fin 2) → _)
          =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] gradient (φ : _ → ℝ) := by
        refine (W1p.gradient_restrictL_ae (le_top : 𝒰 ≤ ⊤) _).trans ?_
        refine ae_restrict_of_ae_restrict_of_subset (subset_univ _) ?_
        rw [W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae 2 φ
      simp only [Function.comp_apply, Φ₁, Φ₂, neg_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, W1p.gradientL_apply, W1p.valueL_apply]
      rw [L2.inner_def, L2.inner_def]
      have hL : (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
            ⟪W1p.gradient (Wkp.firstOrder 1 W) x, W1p.gradient vφ x⟫_ℝ) =
          ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
            ⟪W1p.gradient (Wkp.firstOrder 1 W) x, gradient (φ : _ → ℝ) x⟫_ℝ :=
        integral_congr_ae (hgrad_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      have hR : (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
            ⟪wkpWeakLaplacian W x, W1p.value vφ x⟫_ℝ) =
          ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
            wkpWeakLaplacian W x * φ x :=
        integral_congr_ae (hval_ae.mono fun x hx ↦ by
          dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm])
      rw [hL, hR]
      exact hW φ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
  let vTop : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 2 := E 1 v
  have hEv : resL vTop = v := by
    refine W1p.ext_value (Lp.ext ?_)
    have hA := W1p.value_restrictL_ae (le_top : 𝒰 ≤ ⊤) vTop
    have hB := Wkp.value_restrictL_ae (le_top : 𝒰 ≤ ⊤) 1 (E 1 v)
    rw [hres 1 v, Wkp.value_one v, Wkp.value_one (E 1 v)] at hB
    exact hA.trans hB.symm
  have hv : Φ₁ vTop = Φ₂ vTop := congrFun heq vTop
  simpa only [Φ₁, Φ₂, neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    W1p.gradientL_apply, W1p.valueL_apply, hEv] using hv

private lemma inner_spatialL2_eq_integral {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (w z : SpatialL2 𝒰) :
    ⟪w, z⟫_ℝ = ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), w x * z x := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp only [RCLike.inner_apply, conj_trivial, mul_comm])

/-- Continuous homogeneous Neumann elliptic lift `R = (-Δ_N + I)⁻¹ : L²(𝒰) →L[ℝ] H²(𝒰)` on a
smooth bounded 2D domain `𝒰`, satisfying `Wkp.firstOrder 1 (R g) = neumannResolventMap 𝒰 g`,
`R g - Δ_w (R g) = g` in `L²(𝒰)`, and `IsNeumannCompatibleW2p 𝒰 2 (R g)`. -/
theorem exists_neumannEllipticLift_dim2
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ R : SpatialL2 𝒰 →L[ℝ] Wkp volume 𝒰 2 2,
      (∀ g : SpatialL2 𝒰, Wkp.firstOrder 1 (R g) = neumannResolventMap 𝒰 g) ∧
      (∀ g : SpatialL2 𝒰, Wkp.value 2 (R g) - wkpWeakLaplacian (R g) = g) ∧
      ∀ g : SpatialL2 𝒰, IsNeumannCompatibleW2p 𝒰 2 (R g) := by
  have := isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  obtain ⟨R, hR_first₀⟩ := exists_neumannResolventLift (by decide : 2 ≤ 2) h𝒰 0
  have hR_first : ∀ g : SpatialL2 𝒰, Wkp.firstOrder 1 (R g) = neumannResolventMap 𝒰 g :=
    fun g ↦ by simpa only [Wkp.value_zero] using hR_first₀ g
  have hR_pde : ∀ g : SpatialL2 𝒰, Wkp.value 2 (R g) - wkpWeakLaplacian (R g) = g := by
    intro g
    let res : SpatialL2 𝒰 := Wkp.value 2 (R g) - wkpWeakLaplacian (R g) - g
    have hres_int : IntegrableOn (res : EuclideanSpace ℝ (Fin 2) → ℝ)
        (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) volume :=
      (Lp.memLp res).integrable one_le_two
    have hzero_ae := 𝒰.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      hres_int.locallyIntegrableOn fun φ₀ hφ_smooth hφ_supp hφ_sub ↦ by
        let φ : 𝓓(𝒰, ℝ) := ⟨φ₀, hφ_smooth, hφ_supp, hφ_sub⟩
        let vφ : W1p volume 𝒰 2 := W1p.ofTestFunctionₗ volume 𝒰 2 φ
        have hv_val : (W1p.value vφ : EuclideanSpace ℝ (Fin 2) → ℝ)
            =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] φ₀ := by
          rw [W1p.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae 2 φ
        have hv_grad : (W1p.gradient vφ : EuclideanSpace ℝ (Fin 2) → _)
            =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] gradient φ₀ := by
          rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae 2 φ
        have hweak := neumannResolventMap_weak 𝒰 g vφ
        rw [← hR_first g, Wkp.value_firstOrder 1 (R g), ← inner_spatialL2_eq_integral,
          ← inner_spatialL2_eq_integral] at hweak
        have hwd := (Wkp.hasWeakFDerivOn_iteratedGradient 0 (R g))
          |>.integral_inner_gradient_eq_neg_integral_smul_trace φ
        rw [Wkp.iteratedGradient_zero] at hwd
        have hfirst_eq : Wkp.lowerOrder 1 (R g) = Wkp.firstOrder 1 (R g) := by
          rw [Wkp.firstOrder_succ 0, Wkp.firstOrder_zero]
        rw [hfirst_eq] at hwd
        change (∫ x, ⟪gradient φ₀ x, W1p.gradient (Wkp.firstOrder 1 (R g)) x⟫_ℝ ∂volume) =
          -∫ x, φ₀ x • LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
            (Wkp.iteratedGradient 1 (R g) x) ∂volume at hwd
        have hgrad_set : (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
              ⟪W1p.gradient (Wkp.firstOrder 1 (R g)) x, W1p.gradient vφ x⟫_ℝ) =
            ∫ x, ⟪gradient φ₀ x, W1p.gradient (Wkp.firstOrder 1 (R g)) x⟫_ℝ ∂volume := by
          have h1 : (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
                ⟪W1p.gradient (Wkp.firstOrder 1 (R g)) x, W1p.gradient vφ x⟫_ℝ) =
              ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
                ⟪gradient φ₀ x, W1p.gradient (Wkp.firstOrder 1 (R g)) x⟫_ℝ :=
            integral_congr_ae (hv_grad.mono fun x hx ↦ by dsimp only; rw [hx, real_inner_comm])
          rw [h1]
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
          have hzero_nhd : φ₀ =ᶠ[𝓝 x] 0 :=
            notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (hφ_sub h))
          have hg0 : gradient φ₀ x = 0 :=
            hzero_nhd.gradient_eq.trans (gradient_fun_const x (0 : ℝ))
          rw [hg0, inner_zero_left]
        have hlap_set : (∫ x, φ₀ x • LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
              (Wkp.iteratedGradient 1 (R g) x) ∂volume) =
            ⟪wkpWeakLaplacian (R g), W1p.value vφ⟫_ℝ := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφ_sub h)), zero_smul],
            inner_spatialL2_eq_integral]
          exact integral_congr_ae
            (((wkpWeakLaplacian_apply_ae (R g)).and hv_val).mono fun x ⟨hx1, hx2⟩ ↦ by
              dsimp only at hx1 ⊢; rw [← hx1, hx2, smul_eq_mul, mul_comm])
        rw [hgrad_set, hwd, hlap_set] at hweak
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφ_sub h)), zero_smul]]
        have hres_eq : (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), φ₀ x • res x) =
            ⟪res, W1p.value vφ⟫_ℝ := by
          rw [inner_spatialL2_eq_integral]
          exact integral_congr_ae (hv_val.mono fun x hx ↦ by
            dsimp only; rw [hx, smul_eq_mul, mul_comm])
        rw [hres_eq]
        dsimp only [res]
        rw [inner_sub_left, inner_sub_left]
        linarith
    have hres_zero : (res : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] 0 :=
      (ae_restrict_iff' 𝒰.isOpen.measurableSet).mpr hzero_ae
    have hres0 : res = 0 := Lp.ext (hres_zero.trans
      (Lp.coeFn_zero ℝ 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))).symm)
    exact sub_eq_zero.mp hres0
  refine ⟨R, hR_first, hR_pde, fun g ψ hψ _ ↦ ?_⟩
  obtain ⟨v, hv_val, hv_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := 𝒰) (p := 2) isOpen_univ hψ.contDiffOn h𝒰.isCompact_closure
    subset_closure (subset_univ _)
  have hweak := neumannResolventMap_weak 𝒰 g v
  rw [← hR_first g, Wkp.value_firstOrder 1 (R g), ← inner_spatialL2_eq_integral,
    ← inner_spatialL2_eq_integral] at hweak
  have hgrad_eq : (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪W1p.gradient (Wkp.firstOrder 1 (R g)) x, W1p.gradient v x⟫_ℝ) =
      ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪W1p.gradient (Wkp.firstOrder 1 (R g)) x, gradient ψ x⟫_ℝ :=
    integral_congr_ae (hv_grad.mono fun x hx ↦ by dsimp only; rw [hx])
  have hlap_int : (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        wkpWeakLaplacian (R g) x * ψ x) = ⟪wkpWeakLaplacian (R g), W1p.value v⟫_ℝ := by
    rw [inner_spatialL2_eq_integral]
    exact integral_congr_ae (hv_val.mono fun x hx ↦ by dsimp only; rw [hx])
  have hlap_eq : g - Wkp.value 2 (R g) = -wkpWeakLaplacian (R g) := by
    nth_rw 1 [← hR_pde g]; abel
  have hinner_lap : ⟪g, W1p.value v⟫_ℝ - ⟪Wkp.value 2 (R g), W1p.value v⟫_ℝ =
      -⟪wkpWeakLaplacian (R g), W1p.value v⟫_ℝ := by
    rw [← inner_sub_left, hlap_eq, inner_neg_left]
  rw [← hgrad_eq, hlap_int]
  linarith

end Papers.arxiv_2405_15532
