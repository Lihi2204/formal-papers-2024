/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Carbajal, José Luis Romero, "Model
   agnostic signal encoding by leaky integrate and fire, performance and uncertainty",
   arXiv:2412.12994, https://arxiv.org/abs/2412.12994, DOI:
   https://doi.org/10.1016/j.acha.2026.101856. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.EssSup
public import Papers.arxiv_2412_12994.Models

import PaperLib.Analysis.Fourier.InghamInequality.Upper
import PaperLib.Analysis.Fourier.InghamInequality.Lower
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Spline-Like Spaces with Free Nodes and Intended-Domain Model Witnesses

This module formalizes Section 4.2 (`\label{prop_2}`, `\eqref{eq_P1}`–`\eqref{eq_P6}`) of
Carbajal–Romero (`arXiv:2412.12994`) in Lean with standard Lean axioms, together with concrete
intended-domain non-vacuity witnesses for both `ShiftInvariantClass` (`propo:example-SIS`) and
`SplineFreeNodesClass` (`prop_2`):

1. **Separated-node `L²` synthesis (`summable_shiftLp_of_separated`)**:
   Under minimal node separation `δ ≥ 1` and generator Fourier decay
   `‖\hat{φ}(ξ)‖ ≤ D (1 + |ξ|)^{-s-1}` (`D, s > 0`), the shifted synthesis series
   `∑ k, c_k φ(· - λ_k)` converges unconditionally in `L²(ℝ)` for every `c ∈ ℓ²(ℤ)`.
2. **Spline-like class with free nodes (`SplineFreeNodesClass`)**:
   Signals `f ∈ L²(ℝ)` with `‖f‖₂ ≤ 1` admitting an `ℓ²` free-node expansion
   `f = ∑ k, c_k φ(· - λ_k)` with `StrictMono λ`, minimal separation `δ > 1`, lower Fourier bound
   `essInf_{ξ ∈ [-1/2, 1/2]} ‖\hat{φ}(ξ)‖ = τ > 0`, and upper decay envelope `D (1 + |ξ|)^{-s-1}`.
3. **Approximate bandwidth estimate (`hasApproxBandwidth_splineFreeNodes_explicit`,
   `hasApproxBandwidth_splineFreeNodes`)**:
   Using quantitative Ingham upper and lower frame bounds (`InghamInequality.Upper` and `.Lower`),
   density from finitely supported truncations via Plancherel/Fatou convergence, and End Note 2,
   every `f ∈ SplineFreeNodesClass τ δ s D` has `L¹` Fourier transform `fHat` and approximate
   bandwidth `Ω` at tolerance `θ > 0` whenever
   `⌊Ω⌋ ≥ C_s · D^{1/s} · (τ · θ · min(√(δ - 1), 1))^{-1/s}`.
4. **Non-vacuity witnesses (`exists_mem_shiftInvariantClass_witness`,
   `exists_mem_splineFreeNodesClass_witness`)**:
   Concrete inhabitations constructed from the smooth cutoff `Gevrey.gevreyFreqCutoff`.

## Main declarations

- `Papers.«arxiv-2412.12994».besselNormSq_shiftLp_finset_le`
- `Papers.«arxiv-2412.12994».summable_shiftLp_of_separated`
- `Papers.«arxiv-2412.12994».SplineFreeNodesClass`,
  `Papers.«arxiv-2412.12994».splineFreeNodesClass_def`,
  `Papers.«arxiv-2412.12994».mem_splineFreeNodesClass_iff`
- `Papers.«arxiv-2412.12994».hasApproxBandwidth_splineFreeNodes_explicit`
- `Papers.«arxiv-2412.12994».hasApproxBandwidth_splineFreeNodes`
- `Papers.«arxiv-2412.12994».exists_mem_shiftInvariantClass_witness`
- `Papers.«arxiv-2412.12994».exists_mem_splineFreeNodesClass_witness`
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped BigOperators FourierTransform ComplexConjugate ENNReal Pointwise

namespace Papers.arxiv_2412_12994

open Gevrey

/-! ### Section 1: Bessel Bound and Unconditional `L²` Convergence for Separated Shifts -/

private lemma iUnion_Ioc_intCast_eq_univ' :
    (⋃ ℓ : ℤ, Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1)) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
  exact ⟨⌈x⌉ - 1, by push_cast; linarith [Int.ceil_lt_add_one x],
    by push_cast; linarith [Int.le_ceil x]⟩

private lemma pairwiseDisjoint_Ioc_intCast' :
    Pairwise fun i j : ℤ ↦
      Disjoint (Set.Ioc (i : ℝ) ((i : ℝ) + 1)) (Set.Ioc (j : ℝ) ((j : ℝ) + 1)) := by
  intro i j hij
  wlog hlt : i < j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Set.disjoint_iff]
  intro ξ ⟨h1, h2⟩
  have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
  linarith [h1.2, h2.1]

private noncomputable def freeExpSum (S : Finset ℤ) (c : ℤ → ℂ) (lam : ℤ → ℝ) (ξ : ℝ) : ℂ :=
  ∑ k ∈ S, c k * modulateFun (lam k) ξ

private lemma freeExpSum_eq (S : Finset ℤ) (c : ℤ → ℂ) (lam : ℤ → ℝ) (ξ : ℝ) :
    freeExpSum S c lam ξ =
      ∑ k ∈ S, c k * Complex.exp (-2 * Real.pi * Complex.I * ((lam k * ξ : ℝ) : ℂ)) :=
  Finset.sum_congr rfl fun k _ ↦ by
    have hmod : modulateFun (lam k) ξ =
        Complex.exp (-2 * Real.pi * Complex.I * ((lam k * ξ : ℝ) : ℂ)) := rfl
    rw [hmod]

private lemma continuous_freeExpSum (S : Finset ℤ) (c : ℤ → ℂ) (lam : ℤ → ℝ) :
    Continuous (freeExpSum S c lam) := by
  rw [show freeExpSum S c lam =
      fun ξ ↦ ∑ k ∈ S, c k * Complex.exp (-2 * Real.pi * Complex.I * ((lam k * ξ : ℝ) : ℂ)) from
    funext (freeExpSum_eq S c lam)]
  fun_prop

private lemma ae_coeFn_fourier_finset_shiftLp (S : Finset ℤ) (c : ℤ → ℂ) (lam : ℤ → ℝ)
    (φLp : Lp ℂ 2 (volume : Measure ℝ)) :
    ((𝓕 (∑ k ∈ S, c k • shiftLp (lam k) φLp) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ freeExpSum S c lam ξ *
        ((𝓕 φLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    have hf0 : (𝓕 (0 : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ)) = 0 := by
      change (Lp.fourierTransformₗᵢ ℝ ℂ) 0 = 0
      exact map_zero _
    rw [hf0]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ hξ
    rw [hξ]
    simp [freeExpSum]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have hF_eq : (𝓕 (c a • shiftLp (lam a) φLp + ∑ k ∈ S, c k • shiftLp (lam k) φLp) :
        Lp ℂ 2 (volume : Measure ℝ)) =
        c a • 𝓕 (shiftLp (lam a) φLp) + 𝓕 (∑ k ∈ S, c k • shiftLp (lam k) φLp) :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).map_add _ _ |>.trans (by
        congr 1; exact (Lp.fourierTransformₗᵢ ℝ ℂ).map_smul _ _)
    rw [hF_eq]
    have hadd := Lp.coeFn_add (c a • 𝓕 (shiftLp (lam a) φLp))
      (𝓕 (∑ k ∈ S, c k • shiftLp (lam k) φLp))
    have hsm := Lp.coeFn_smul (c a) (𝓕 (shiftLp (lam a) φLp))
    filter_upwards [hadd, hsm, coeFn_fourier_shiftLp (lam a) φLp, ih] with ξ ha1 hsm1 hsh1 hih
    rw [ha1, Pi.add_apply, hsm1, Pi.smul_apply, hsh1, hih, smul_eq_mul]
    simp only [freeExpSum, Finset.sum_insert ha, add_mul, mul_assoc]

/-- Quantitative finite-sum Bessel norm bound for `δ`-separated shifts (`δ ≥ 1`) when
`‖\hat{φ}(ξ)‖ ≤ D * (1 + |ξ|)^(-s - 1)` a.e. (`0 < D`, `0 < s`). -/
theorem besselNormSq_shiftLp_finset_le {δ D s : ℝ} (hδ : 1 ≤ δ) (hD : 0 < D) (hs : 0 < s)
    {lam : ℤ → ℝ} (hsep : ∀ j k : ℤ, j ≠ k → δ ≤ |lam j - lam k|)
    {φLp : Lp ℂ 2 (volume : Measure ℝ)}
    (hbd : ∀ᵐ ξ ∂(volume : Measure ℝ),
      ‖((𝓕 φLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ≤ D * (1 + |ξ|) ^ (-s - 1))
    (S : Finset ℤ) (c : ℤ → ℂ) :
    ‖∑ k ∈ S, c k • shiftLp (lam k) φLp‖ ^ 2 ≤
      (2 * (δ + 1) / δ) * (2 * D ^ 2 * (1 + 1 / s)) * ∑ k ∈ S, ‖c k‖ ^ 2 := by
  let f_S : Lp ℂ 2 (volume : Measure ℝ) := ∑ k ∈ S, c k • shiftLp (lam k) φLp
  let φHat : ℝ → ℂ := ((𝓕 φLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
  let h : ℝ → ℂ := fun ξ ↦ freeExpSum S c lam ξ * φHat ξ
  let C_c : ℝ := ∑ k ∈ S, ‖c k‖ ^ 2
  have hnorm_eq : ‖f_S‖ ^ 2 = ∫ ξ : ℝ, ‖h ξ‖ ^ 2 := by
    have hpl : ‖f_S‖ = ‖(𝓕 f_S : Lp ℂ 2 (volume : Measure ℝ))‖ :=
      ((Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f_S).symm
    rw [hpl, lp_two_norm_sq_eq_integral]
    exact integral_congr_ae ((ae_coeFn_fourier_finset_shiftLp S c lam φLp).mono fun ξ hξ ↦ by
      dsimp only [h]; rw [hξ])
  have hm_h : AEStronglyMeasurable h (volume : Measure ℝ) :=
    (continuous_freeExpSum S c lam).aestronglyMeasurable.mul (Lp.aestronglyMeasurable (𝓕 φLp))
  have hm2_loc : ∀ ℓ : ℤ, MemLp h 2 (volume.restrict (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1))) := by
    intro ℓ
    let M_loc : ℝ := D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)
    have hcont_m : MemLp (freeExpSum S c lam) 2
        (volume.restrict (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1))) := by
      have hm_int_m2 : IntegrableOn (fun ξ : ℝ ↦ ‖freeExpSum S c lam ξ‖ ^ 2)
          (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1)) volume :=
        ((continuous_freeExpSum S c lam).norm.pow 2).integrableOn_Ioc
      exact (memLp_two_iff_integrable_sq_norm
        (continuous_freeExpSum S c lam).aestronglyMeasurable.restrict).mpr hm_int_m2
    refine hcont_m.of_le_mul hm_h.restrict (c := M_loc) ?_
    filter_upwards [ae_restrict_of_ae hbd, ae_restrict_mem measurableSet_Ioc] with ξ hξ1 hξ2
    calc ‖h ξ‖ = ‖freeExpSum S c lam ξ‖ * ‖φHat ξ‖ := norm_mul _ _
      _ ≤ ‖freeExpSum S c lam ξ‖ * (D * (1 + |ξ|) ^ (-s - 1)) :=
          mul_le_mul_of_nonneg_left hξ1 (norm_nonneg _)
      _ ≤ ‖freeExpSum S c lam ξ‖ * M_loc :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (unitIdx_rpow_le_on_Ioc hs hξ2) hD.le) (norm_nonneg _)
      _ = M_loc * ‖freeExpSum S c lam ξ‖ := mul_comm _ _
  have hint_sq_loc : ∀ ℓ : ℤ,
      IntegrableOn (fun ξ : ℝ ↦ ‖h ξ‖ ^ 2) (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1)) volume := fun ℓ ↦
    (memLp_two_iff_integrable_sq_norm (hm2_loc ℓ).aestronglyMeasurable).mp (hm2_loc ℓ)
  have hloc_bd : ∀ ℓ : ℤ,
      ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖ ^ 2 ≤
        (2 * (δ + 1) / δ) * (D ^ 2 * C_c) * ((1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ^ 2 := by
    intro ℓ
    let M_loc : ℝ := D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)
    have hm_int2 : IntegrableOn (fun ξ : ℝ ↦ M_loc ^ 2 * ‖freeExpSum S c lam ξ‖ ^ 2)
        (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1)) volume :=
      (((continuous_freeExpSum S c lam).norm.pow 2).integrableOn_Ioc).const_mul _
    have hpt : ∀ᵐ ξ ∂(volume.restrict (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1))),
        ‖h ξ‖ ^ 2 ≤ M_loc ^ 2 * ‖freeExpSum S c lam ξ‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae hbd, ae_restrict_mem measurableSet_Ioc] with ξ hξ1 hξ2
      have h1 : ‖h ξ‖ ≤ M_loc * ‖freeExpSum S c lam ξ‖ := by
        calc ‖h ξ‖ = ‖freeExpSum S c lam ξ‖ * ‖φHat ξ‖ := norm_mul _ _
          _ ≤ ‖freeExpSum S c lam ξ‖ * (D * (1 + |ξ|) ^ (-s - 1)) :=
              mul_le_mul_of_nonneg_left hξ1 (norm_nonneg _)
          _ ≤ ‖freeExpSum S c lam ξ‖ * M_loc :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (unitIdx_rpow_le_on_Ioc hs hξ2) hD.le) (norm_nonneg _)
          _ = M_loc * ‖freeExpSum S c lam ξ‖ := mul_comm _ _
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hing : ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖freeExpSum S c lam ξ‖ ^ 2 ≤
        (2 * (δ + 1) / δ) * C_c := by
      rw [← integral_Icc_eq_integral_Ioc]
      simp_rw [freeExpSum_eq]
      exact Fourier.ingham_upper_bound_ge_one_neg S c lam hδ
        (fun j _ k _ hne ↦ hsep j k hne) (ℓ : ℝ)
    calc ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖ ^ 2
        ≤ ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), M_loc ^ 2 * ‖freeExpSum S c lam ξ‖ ^ 2 :=
          integral_mono_ae (hint_sq_loc ℓ) hm_int2 hpt
      _ = M_loc ^ 2 * ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖freeExpSum S c lam ξ‖ ^ 2 :=
          integral_const_mul _ _
      _ ≤ M_loc ^ 2 * ((2 * (δ + 1) / δ) * C_c) :=
          mul_le_mul_of_nonneg_left hing (sq_nonneg _)
      _ = (2 * (δ + 1) / δ) * (D ^ 2 * C_c) * ((1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ^ 2 := by
          simp only [M_loc]; ring
  have hlin : ∫⁻ ξ : ℝ, ‖h ξ‖ₑ ^ 2 ∂(volume : Measure ℝ) < ⊤ := by
    have hcov := lintegral_iUnion (μ := (volume : Measure ℝ)) (fun _ : ℤ ↦ measurableSet_Ioc)
      pairwiseDisjoint_Ioc_intCast' (fun ξ : ℝ ↦ ENNReal.ofReal (‖h ξ‖ ^ 2))
    rw [iUnion_Ioc_intCast_eq_univ', Measure.restrict_univ] at hcov
    have hterm : ∀ ℓ : ℤ,
        ∫⁻ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ENNReal.ofReal (‖h ξ‖ ^ 2) ≤
          ENNReal.ofReal ((2 * (δ + 1) / δ) * (D ^ 2 * C_c) *
            ((1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ^ 2) := fun ℓ ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_sq_loc ℓ) (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hloc_bd ℓ)
    have hsum_maj : Summable fun ℓ : ℤ ↦
        (2 * (δ + 1) / δ) * (D ^ 2 * C_c) * ((1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ^ 2 :=
      (summable_unitIdx_rpow_sq hs).mul_left _
    have heq_enorm : (fun ξ : ℝ ↦ ‖h ξ‖ₑ ^ 2) = fun ξ : ℝ ↦ ENNReal.ofReal (‖h ξ‖ ^ 2) := by
      ext ξ
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [heq_enorm, hcov]
    refine (tsum_le_tsum hterm).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_maj]
    exact ENNReal.ofReal_lt_top
  have hint_sq : Integrable (fun ξ : ℝ ↦ ‖h ξ‖ ^ 2) volume := by
    refine ⟨hm_h.norm.pow 2, ?_⟩
    have heq_enorm : (fun ξ : ℝ ↦ ‖‖h ξ‖ ^ 2‖ₑ) = fun ξ : ℝ ↦ ‖h ξ‖ₑ ^ 2 := by
      ext ξ
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ← ofReal_norm,
        ENNReal.ofReal_pow (norm_nonneg _)]
    simpa only [HasFiniteIntegral, heq_enorm] using hlin
  have hhas := hasSum_integral_iUnion (fun _ : ℤ ↦ measurableSet_Ioc)
    pairwiseDisjoint_Ioc_intCast' (by rw [iUnion_Ioc_intCast_eq_univ']; exact hint_sq.integrableOn)
  rw [iUnion_Ioc_intCast_eq_univ', setIntegral_univ] at hhas
  have hsum_maj : Summable fun ℓ : ℤ ↦
      (2 * (δ + 1) / δ) * (D ^ 2 * C_c) * ((1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ^ 2 :=
    (summable_unitIdx_rpow_sq hs).mul_left _
  have hle_sq : ∑' ℓ : ℤ, ((1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ^ 2 ≤
      ∑' ℓ : ℤ, (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) := by
    refine Summable.tsum_le_tsum (fun ℓ ↦ ?_) (summable_unitIdx_rpow_sq hs)
      (summable_unitIdx_rpow hs)
    have h1 : 1 ≤ 1 + (unitIdx ℓ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (unitIdx ℓ)]
    have hle1 : (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 1 + (unitIdx ℓ : ℝ)) (-s - 1)]
  calc ‖f_S‖ ^ 2 = ∫ ξ : ℝ, ‖h ξ‖ ^ 2 := hnorm_eq
    _ = ∑' ℓ : ℤ, ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖ ^ 2 := hhas.tsum_eq.symm
    _ ≤ ∑' ℓ : ℤ, (2 * (δ + 1) / δ) * (D ^ 2 * C_c) * ((1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ^ 2 :=
        Summable.tsum_le_tsum hloc_bd hhas.summable hsum_maj
    _ = (2 * (δ + 1) / δ) * (D ^ 2 * C_c) * ∑' ℓ : ℤ, ((1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ^ 2 :=
        tsum_mul_left
    _ ≤ (2 * (δ + 1) / δ) * (D ^ 2 * C_c) * (2 * (1 + 1 / s)) := by
        have hC_nn : 0 ≤ C_c := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        exact mul_le_mul_of_nonneg_left (hle_sq.trans (tsum_unitIdx_rpow_le hs)) (by positivity)
    _ = (2 * (δ + 1) / δ) * (2 * D ^ 2 * (1 + 1 / s)) * ∑ k ∈ S, ‖c k‖ ^ 2 := by
        dsimp only [C_c]; ring

/-- Unconditional convergence in `L²(ℝ)` (`\eqref{eq_P1}`) for `δ`-separated translation nodes
(`1 ≤ δ`), Fourier decay envelope `‖\hat{φ}(ξ)‖ ≤ D (1 + |ξ|)^{-s-1}`, and `c ∈ ℓ²(ℤ)`. -/
theorem summable_shiftLp_of_separated {δ D s : ℝ} (hδ : 1 ≤ δ) (hD : 0 < D) (hs : 0 < s)
    {lam : ℤ → ℝ} (hsep : ∀ j k : ℤ, j ≠ k → δ ≤ |lam j - lam k|)
    {φLp : Lp ℂ 2 (volume : Measure ℝ)}
    (hbd : ∀ᵐ ξ ∂(volume : Measure ℝ),
      ‖((𝓕 φLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ≤ D * (1 + |ξ|) ^ (-s - 1))
    {c : ℤ → ℂ} (hc : Summable fun k : ℤ ↦ ‖c k‖ ^ 2) :
    Summable fun k : ℤ ↦ c k • shiftLp (lam k) φLp := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  let M_b : ℝ := (2 * (δ + 1) / δ) * (2 * D ^ 2 * (1 + 1 / s))
  have hMb_pos : 0 < M_b := by positivity
  rcases summable_iff_vanishing_norm.mp hc (ε ^ 2 / M_b) (div_pos (sq_pos_of_pos hε) hMb_pos) with
    ⟨T, hT⟩
  refine ⟨T, fun S hS ↦ ?_⟩
  have hup := besselNormSq_shiftLp_finset_le hδ hD hs hsep hbd S c
  have hlt : ∑ k ∈ S, ‖c k‖ ^ 2 < ε ^ 2 / M_b := by
    have h1 := hT S hS
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
  have hsq : ‖∑ k ∈ S, c k • shiftLp (lam k) φLp‖ ^ 2 < ε ^ 2 := by
    calc ‖∑ k ∈ S, c k • shiftLp (lam k) φLp‖ ^ 2
        ≤ M_b * ∑ k ∈ S, ‖c k‖ ^ 2 := hup
      _ < M_b * (ε ^ 2 / M_b) := mul_lt_mul_of_pos_left hlt hMb_pos
      _ = ε ^ 2 := mul_div_cancel₀ _ hMb_pos.ne'
  nlinarith [norm_nonneg (∑ k ∈ S, c k • shiftLp (lam k) φLp)]

/-! ### Section 2: Spline-Like Class with Free Nodes and Proposition `prop_2` -/

/-- The class `\mathcal{C}_{\mathrm{free}}(\tau, \delta, s, D)` of spline-like signals with free
translation nodes (`\eqref{eq_P1}`–`\eqref{eq_P4}`): `f ∈ L²(ℝ)` with `‖f‖₂ ≤ 1` admitting an
`ℓ²` expansion `f = ∑ k : ℤ, c k • φ(· - λ_k)` where `lam` is strictly increasing with minimal
separation `δ > 1`, `essInf_{[-1/2, 1/2]} ‖\hat{φ}‖ = τ > 0`, and
`‖\hat{φ}(ξ)‖ ≤ D (1 + |ξ|)^{-s-1}` (`D, s > 0`). -/
def SplineFreeNodesClass (τ δ s D : ℝ) : Set (ℝ → ℂ) :=
  {f | 0 < τ ∧ 1 < δ ∧ 0 < s ∧ 0 < D ∧
    ∃ (φ : ℝ → ℂ) (hφ : MemLp φ 2 (volume : Measure ℝ)) (lam : ℤ → ℝ) (c : ℤ → ℂ),
      StrictMono lam ∧
      sInf {r : ℝ | ∃ j k : ℤ, j ≠ k ∧ r = |lam k - lam j|} = δ ∧
      essInf
          (fun ξ : ℝ ↦ ‖((𝓕 (hφ.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖)
          ((volume : Measure ℝ).restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) = τ ∧
      (∀ᵐ ξ ∂(volume : Measure ℝ),
        ‖((𝓕 (hφ.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ≤ D * (1 + |ξ|) ^ (-s - 1)) ∧
      Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) ∧
      ∃ hf2 : MemLp f 2 (volume : Measure ℝ),
        HasSum (fun k : ℤ ↦ c k • shiftLp (lam k) (hφ.toLp φ)) (hf2.toLp f) ∧ ‖hf2.toLp f‖ ≤ 1}

theorem splineFreeNodesClass_def (τ δ s D : ℝ) :
    SplineFreeNodesClass τ δ s D =
      {f | 0 < τ ∧ 1 < δ ∧ 0 < s ∧ 0 < D ∧
        ∃ (φ : ℝ → ℂ) (hφ : MemLp φ 2 (volume : Measure ℝ)) (lam : ℤ → ℝ) (c : ℤ → ℂ),
          StrictMono lam ∧
          sInf {r : ℝ | ∃ j k : ℤ, j ≠ k ∧ r = |lam k - lam j|} = δ ∧
          essInf
              (fun ξ : ℝ ↦ ‖((𝓕 (hφ.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖)
              ((volume : Measure ℝ).restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) = τ ∧
          (∀ᵐ ξ ∂(volume : Measure ℝ),
            ‖((𝓕 (hφ.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ≤
              D * (1 + |ξ|) ^ (-s - 1)) ∧
          Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) ∧
          ∃ hf2 : MemLp f 2 (volume : Measure ℝ),
            HasSum (fun k : ℤ ↦ c k • shiftLp (lam k) (hφ.toLp φ)) (hf2.toLp f) ∧
            ‖hf2.toLp f‖ ≤ 1} := rfl

@[simp, grind =]
theorem mem_splineFreeNodesClass_iff {τ δ s D : ℝ} {f : ℝ → ℂ} :
    f ∈ SplineFreeNodesClass τ δ s D ↔
      0 < τ ∧ 1 < δ ∧ 0 < s ∧ 0 < D ∧
        ∃ (φ : ℝ → ℂ) (hφ : MemLp φ 2 (volume : Measure ℝ)) (lam : ℤ → ℝ) (c : ℤ → ℂ),
          StrictMono lam ∧
          sInf {r : ℝ | ∃ j k : ℤ, j ≠ k ∧ r = |lam k - lam j|} = δ ∧
          essInf
              (fun ξ : ℝ ↦ ‖((𝓕 (hφ.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖)
              ((volume : Measure ℝ).restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) = τ ∧
          (∀ᵐ ξ ∂(volume : Measure ℝ),
            ‖((𝓕 (hφ.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ≤
              D * (1 + |ξ|) ^ (-s - 1)) ∧
          Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) ∧
          ∃ hf2 : MemLp f 2 (volume : Measure ℝ),
            HasSum (fun k : ℤ ↦ c k • shiftLp (lam k) (hφ.toLp φ)) (hf2.toLp f) ∧
            ‖hf2.toLp f‖ ≤ 1 := Iff.rfl

private lemma finite_truncation_Ioc_bound {τ δ D s : ℝ} (hτ : 0 < τ) (hδ : 1 < δ) (hD : 0 < D)
    (hs : 0 < s) {lam : ℤ → ℝ} (hsep : ∀ j k : ℤ, j ≠ k → δ ≤ |lam j - lam k|)
    {φLp : Lp ℂ 2 (volume : Measure ℝ)}
    (hτ_ae : ∀ᵐ ξ ∂((volume : Measure ℝ).restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))),
      τ ≤ ‖((𝓕 φLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖)
    (hbd : ∀ᵐ ξ ∂(volume : Measure ℝ),
      ‖((𝓕 φLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ≤ D * (1 + |ξ|) ^ (-s - 1))
    (S : Finset ℤ) (c : ℤ → ℂ) (ℓ : ℤ) :
    ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1),
        ‖((𝓕 (∑ k ∈ S, c k • shiftLp (lam k) φLp) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ≤
      (16 / (Real.pi * τ * min (Real.sqrt (δ - 1)) 1)) * D *
        (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖∑ k ∈ S, c k • shiftLp (lam k) φLp‖ := by
  let f_S : Lp ℂ 2 (volume : Measure ℝ) := ∑ k ∈ S, c k • shiftLp (lam k) φLp
  let m_S : ℝ → ℂ := freeExpSum S c lam
  let φHat : ℝ → ℂ := ((𝓕 φLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
  let h : ℝ → ℂ := fun ξ ↦ m_S ξ * φHat ξ
  have hF_ae : ((𝓕 f_S : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] h :=
    ae_coeFn_fourier_finset_shiftLp S c lam φLp
  have hF_norm_sq : ∫ ξ : ℝ, ‖h ξ‖ ^ 2 = ‖f_S‖ ^ 2 := by
    have hpl : ‖f_S‖ = ‖(𝓕 f_S : Lp ℂ 2 (volume : Measure ℝ))‖ :=
      ((Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f_S).symm
    rw [hpl, lp_two_norm_sq_eq_integral]
    exact integral_congr_ae (hF_ae.symm.mono fun ξ hξ ↦ congrArg (‖·‖ ^ 2) hξ)
  have hh_mem2 : MemLp h 2 (volume : Measure ℝ) :=
    (Lp.memLp (𝓕 f_S)).ae_eq hF_ae
  have hm_sq_norm_Icc : ∀ a : ℝ,
      IntegrableOn (fun ξ : ℝ ↦ ‖m_S ξ‖ ^ 2) (Set.Icc a (a + 1)) volume := fun a ↦
    ((continuous_freeExpSum S c lam).norm.pow 2).continuousOn.integrableOn_Icc
  have hh_sq_int : Integrable (fun ξ : ℝ ↦ ‖h ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hh_mem2.aestronglyMeasurable).mp hh_mem2
  have hlow_Icc : τ ^ 2 * ∫ ξ in Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖m_S ξ‖ ^ 2 ≤ ‖f_S‖ ^ 2 := by
    have hpt_half : ∀ᵐ ξ ∂((volume : Measure ℝ).restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))),
        τ ^ 2 * ‖m_S ξ‖ ^ 2 ≤ ‖h ξ‖ ^ 2 := by
      filter_upwards [hτ_ae] with ξ hξ
      have h1 : τ * ‖m_S ξ‖ ≤ ‖h ξ‖ := by
        calc τ * ‖m_S ξ‖ ≤ ‖φHat ξ‖ * ‖m_S ξ‖ := mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
          _ = ‖h ξ‖ := by dsimp only [h]; rw [norm_mul, mul_comm]
      have h2 := pow_le_pow_left₀ (mul_nonneg hτ.le (norm_nonneg _)) h1 2
      simpa only [mul_pow] using h2
    have hIcc_eq : Set.Icc (-1 / 2 : ℝ) (-1 / 2 + 1) = Set.Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
    have hm_half : IntegrableOn (fun ξ : ℝ ↦ τ ^ 2 * ‖m_S ξ‖ ^ 2)
        (Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
      (hIcc_eq ▸ hm_sq_norm_Icc (-1 / 2 : ℝ)).const_mul _
    calc τ ^ 2 * ∫ ξ in Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖m_S ξ‖ ^ 2
        = ∫ ξ in Set.Icc (-1 / 2 : ℝ) (1 / 2), τ ^ 2 * ‖m_S ξ‖ ^ 2 :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ ξ in Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖h ξ‖ ^ 2 :=
          integral_mono_ae hm_half hh_sq_int.integrableOn hpt_half
      _ ≤ ∫ ξ : ℝ, ‖h ξ‖ ^ 2 :=
          setIntegral_le_integral hh_sq_int (.of_forall fun _ ↦ sq_nonneg _)
      _ = ‖f_S‖ ^ 2 := hF_norm_sq
  have hsum_c_le : Fourier.inghamLowerConst δ * ∑ k ∈ S, ‖c k‖ ^ 2 ≤
      ∫ ξ in Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖m_S ξ‖ ^ 2 := by
    have hIcc_eq : Set.Icc (-1 / 2 : ℝ) (-1 / 2 + 1) = Set.Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
    rw [← hIcc_eq]
    simp_rw [m_S, freeExpSum_eq]
    exact Fourier.ingham_lower_bound_neg S c lam hδ (fun j _ k _ hne ↦ hsep j k hne) (-1 / 2)
  have hm_Ioc_bd : ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖m_S ξ‖ ^ 2 ≤
      ((256 / Real.pi ^ 2) / (min (δ - 1) 1 * τ ^ 2)) * ‖f_S‖ ^ 2 := by
    have hupper : ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖m_S ξ‖ ^ 2 ≤
        (2 * (δ + 1) / δ) * ∑ k ∈ S, ‖c k‖ ^ 2 := by
      rw [← integral_Icc_eq_integral_Ioc]
      simp_rw [m_S, freeExpSum_eq]
      exact Fourier.ingham_upper_bound_ge_one_neg S c lam hδ.le
        (fun j _ k _ hne ↦ hsep j k hne) (ℓ : ℝ)
    have hlow_pos : 0 < Fourier.inghamLowerConst δ := Fourier.inghamLowerConst_pos hδ
    have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ
    have hsum_nn : 0 ≤ ∑ k ∈ S, ‖c k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmin_pos : 0 < min (δ - 1) 1 := lt_min (by linarith) one_pos
    have hsum_le_f : ∑ k ∈ S, ‖c k‖ ^ 2 ≤
        ‖f_S‖ ^ 2 / (Fourier.inghamLowerConst δ * τ ^ 2) := by
      rw [le_div_iff₀ (mul_pos hlow_pos hτ2_pos)]
      calc (∑ k ∈ S, ‖c k‖ ^ 2) * (Fourier.inghamLowerConst δ * τ ^ 2)
          = τ ^ 2 * (Fourier.inghamLowerConst δ * ∑ k ∈ S, ‖c k‖ ^ 2) := by ring
        _ ≤ τ ^ 2 * ∫ ξ in Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖m_S ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_c_le hτ2_pos.le
        _ ≤ ‖f_S‖ ^ 2 := hlow_Icc
    have hratio : (2 * (δ + 1) / δ) / (Fourier.inghamLowerConst δ * τ ^ 2) ≤
        (256 / Real.pi ^ 2) / (min (δ - 1) 1 * τ ^ 2) := by
      rw [← div_div, ← div_div]
      exact div_le_div_of_nonneg_right
        (Fourier.inghamUpperConst_div_inghamLowerConst_le hδ) hτ2_pos.le
    calc ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖m_S ξ‖ ^ 2
        ≤ (2 * (δ + 1) / δ) * ∑ k ∈ S, ‖c k‖ ^ 2 := hupper
      _ ≤ (2 * (δ + 1) / δ) * (‖f_S‖ ^ 2 / (Fourier.inghamLowerConst δ * τ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le_f (by positivity)
      _ = ((2 * (δ + 1) / δ) / (Fourier.inghamLowerConst δ * τ ^ 2)) * ‖f_S‖ ^ 2 := by ring
      _ ≤ ((256 / Real.pi ^ 2) / (min (δ - 1) 1 * τ ^ 2)) * ‖f_S‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
  have hh_loc_sq_bd : ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖ ^ 2 ≤
      ((16 / (Real.pi * τ * min (Real.sqrt (δ - 1)) 1)) * D *
        (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖f_S‖) ^ 2 := by
    let M_loc : ℝ := D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)
    have hpt : ∀ᵐ ξ ∂((volume : Measure ℝ).restrict (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1))),
        ‖h ξ‖ ^ 2 ≤ M_loc ^ 2 * ‖m_S ξ‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae hbd, ae_restrict_mem measurableSet_Ioc] with ξ hξ1 hξ2
      have h1 : ‖h ξ‖ ≤ M_loc * ‖m_S ξ‖ := by
        calc ‖h ξ‖ = ‖m_S ξ‖ * ‖φHat ξ‖ := norm_mul _ _
          _ ≤ ‖m_S ξ‖ * (D * (1 + |ξ|) ^ (-s - 1)) :=
              mul_le_mul_of_nonneg_left hξ1 (norm_nonneg _)
          _ ≤ ‖m_S ξ‖ * M_loc :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (unitIdx_rpow_le_on_Ioc hs hξ2) hD.le) (norm_nonneg _)
          _ = M_loc * ‖m_S ξ‖ := mul_comm _ _
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hm_int2 : IntegrableOn (fun ξ : ℝ ↦ M_loc ^ 2 * ‖m_S ξ‖ ^ 2)
        (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1)) volume :=
      ((hm_sq_norm_Icc (ℓ : ℝ)).mono_set Set.Ioc_subset_Icc_self).const_mul _
    have hmin_sq : (min (Real.sqrt (δ - 1)) 1) ^ 2 = min (δ - 1) 1 := by
      rcases le_total (Real.sqrt (δ - 1)) 1 with hle | hle
      · rw [min_eq_left hle, Real.sq_sqrt (by linarith)]
        have hle1 : δ - 1 ≤ 1 := by
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
          rwa [Real.sq_sqrt (by linarith), one_pow] at hsq
        rw [min_eq_left hle1]
      · rw [min_eq_right hle, one_pow]
        have h1le : 1 ≤ δ - 1 := by
          have hsq := pow_le_pow_left₀ zero_le_one hle 2
          rwa [Real.sq_sqrt (by linarith), one_pow] at hsq
        rw [min_eq_right h1le]
    have hconst_sq : (16 / (Real.pi * τ * min (Real.sqrt (δ - 1)) 1)) ^ 2 =
        (256 / Real.pi ^ 2) / (min (δ - 1) 1 * τ ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, hmin_sq]
      ring
    calc ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖ ^ 2
        ≤ ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), M_loc ^ 2 * ‖m_S ξ‖ ^ 2 :=
          integral_mono_ae hh_sq_int.integrableOn hm_int2 hpt
      _ = M_loc ^ 2 * ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖m_S ξ‖ ^ 2 :=
          integral_const_mul _ _
      _ ≤ M_loc ^ 2 * (((256 / Real.pi ^ 2) / (min (δ - 1) 1 * τ ^ 2)) * ‖f_S‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hm_Ioc_bd (sq_nonneg _)
      _ = ((16 / (Real.pi * τ * min (Real.sqrt (δ - 1)) 1)) * D *
            (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖f_S‖) ^ 2 := by
          rw [← hconst_sq]
          simp only [M_loc]
          ring
  have hcs : ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖ ≤
      (16 / (Real.pi * τ * min (Real.sqrt (δ - 1)) 1)) * D *
        (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖f_S‖ := by
    have hmin_pos : 0 < min (Real.sqrt (δ - 1)) 1 :=
      lt_min (Real.sqrt_pos.mpr (by linarith)) one_pos
    calc ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖
        ≤ Real.sqrt (∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖ ^ 2) :=
          integral_norm_Ioc_le_sqrt (hh_mem2.restrict _)
      _ ≤ Real.sqrt (((16 / (Real.pi * τ * min (Real.sqrt (δ - 1)) 1)) * D *
            (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖f_S‖) ^ 2) := Real.sqrt_le_sqrt hh_loc_sq_bd
      _ = (16 / (Real.pi * τ * min (Real.sqrt (δ - 1)) 1)) * D *
            (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖f_S‖ := Real.sqrt_sq (by positivity)
  have hint_eq : ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1),
      ‖((𝓕 f_S : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ =
      ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖ :=
    integral_congr_ae (ae_restrict_of_ae (hF_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ]))
  exact hint_eq ▸ hcs

private lemma splineFreeNodes_subseq_limit {τ δ D s : ℝ} (hτ : 0 < τ) (hδ : 1 < δ) (hD : 0 < D)
    (hs : 0 < s) {lam : ℤ → ℝ} (hsep : ∀ j k : ℤ, j ≠ k → δ ≤ |lam j - lam k|)
    {φLp fLp : Lp ℂ 2 (volume : Measure ℝ)}
    (hτ_ae : ∀ᵐ ξ ∂((volume : Measure ℝ).restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))),
      τ ≤ ‖((𝓕 φLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖)
    (hbd : ∀ᵐ ξ ∂(volume : Measure ℝ),
      ‖((𝓕 φLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ≤ D * (1 + |ξ|) ^ (-s - 1))
    {c : ℤ → ℂ} (hf_has : HasSum (fun k : ℤ ↦ c k • shiftLp (lam k) φLp) fLp) :
    let fHat : ℝ → ℂ := ((𝓕 fLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
    let C₁ : ℝ := 16 / (Real.pi * τ * min (Real.sqrt (δ - 1)) 1)
    Integrable fHat volume ∧
      ∀ ℓ : ℤ, ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖fHat ξ‖ ≤
        C₁ * D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖fLp‖ := by
  intro fHat C₁
  let S : ℕ → Finset ℤ := fun n ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hS_tendsto : Tendsto S atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro A
    by_cases hA : A.Nonempty
    · let N : ℕ := (A.sup' hA Int.natAbs)
      refine ⟨N, fun n hn k hk ↦ ?_⟩
      rw [Finset.mem_Icc]
      have hle : k.natAbs ≤ N := Finset.le_sup' Int.natAbs hk
      omega
    · refine ⟨0, fun _ _ k hk ↦ absurd (Finset.nonempty_iff_ne_empty.mpr ?_) hA⟩
      exact Finset.ne_empty_of_mem hk
  let f_n : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦ ∑ k ∈ S n, c k • shiftLp (lam k) φLp
  have hf_n_tend : Tendsto f_n atTop (𝓝 fLp) := hf_has.comp hS_tendsto
  have hF_n_tend : Tendsto (fun n ↦ (𝓕 (f_n n) : Lp ℂ 2 (volume : Measure ℝ))) atTop
      (𝓝 (𝓕 fLp : Lp ℂ 2 (volume : Measure ℝ))) :=
    ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.tendsto fLp).comp hf_n_tend
  have hm_tend : TendstoInMeasure (volume : Measure ℝ)
      (fun n ↦ ((𝓕 (f_n n) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)) atTop fHat :=
    tendstoInMeasure_of_tendsto_Lp hF_n_tend
  obtain ⟨ns, hns_mono, hae_conv⟩ := hm_tend.exists_seq_tendsto_ae
  have hnorm_tend : Tendsto (fun j ↦ ‖f_n (ns j)‖) atTop (𝓝 ‖fLp‖) :=
    (hf_n_tend.norm).comp hns_mono.tendsto_atTop
  let g_enn : ℕ → ℝ → ℝ≥0∞ := fun j ξ ↦
    ‖((𝓕 (f_n (ns j)) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ₑ
  have hg_meas : ∀ j : ℕ, Measurable (g_enn j) := fun j ↦
    (Lp.stronglyMeasurable (𝓕 (f_n (ns j)))).measurable.eNorm
  have hae_liminf : ∀ᵐ ξ ∂(volume : Measure ℝ), ‖fHat ξ‖ₑ ≤ liminf (fun j ↦ g_enn j ξ) atTop := by
    filter_upwards [hae_conv] with ξ hξ
    have htend_e : Tendsto (fun j ↦ g_enn j ξ) atTop (𝓝 ‖fHat ξ‖ₑ) :=
      (continuous_eNorm.tendsto (fHat ξ)).comp hξ
    exact htend_e.liminf_eq.ge
  have hIoc_enn : ∀ ℓ : ℤ,
      ∫⁻ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖fHat ξ‖ₑ ≤
        ENNReal.ofReal (C₁ * D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖fLp‖) := by
    intro ℓ
    have h1 : ∫⁻ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖fHat ξ‖ₑ ≤
        ∫⁻ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), liminf (fun j ↦ g_enn j ξ) atTop :=
      lintegral_mono_ae (ae_restrict_of_ae hae_liminf)
    have h2 : ∫⁻ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), liminf (fun j ↦ g_enn j ξ) atTop ≤
        liminf (fun j ↦ ∫⁻ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), g_enn j ξ) atTop :=
      lintegral_liminf_le hg_meas
    have hterm_j : ∀ j : ℕ,
        ∫⁻ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), g_enn j ξ ≤
          ENNReal.ofReal (C₁ * D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖f_n (ns j)‖) := by
      intro j
      have hint_j : IntegrableOn
          (fun ξ ↦ ((𝓕 (f_n (ns j)) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
          (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1)) volume :=
        memLp_one_iff_integrable.mp
          (((Lp.memLp (𝓕 (f_n (ns j)))).restrict (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1))).mono_exponent
            one_le_two)
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hint_j]
      exact ENNReal.ofReal_le_ofReal
        (finite_truncation_Ioc_bound hτ hδ hD hs hsep hτ_ae hbd (S (ns j)) c ℓ)
    have hrhs_tend : Tendsto (fun j ↦
          ENNReal.ofReal (C₁ * D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖f_n (ns j)‖)) atTop
        (𝓝 (ENNReal.ofReal (C₁ * D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖fLp‖))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hnorm_tend.const_mul _)
    have h3 : liminf (fun j ↦ ∫⁻ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), g_enn j ξ) atTop ≤
        liminf (fun j ↦
          ENNReal.ofReal (C₁ * D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖f_n (ns j)‖)) atTop :=
      liminf_le_liminf (.of_forall hterm_j)
    rw [hrhs_tend.liminf_eq] at h3
    exact h1.trans (h2.trans h3)
  have hint_fHat : Integrable fHat volume := by
    refine ⟨Lp.aestronglyMeasurable (𝓕 fLp), ?_⟩
    have hcov := lintegral_iUnion (μ := (volume : Measure ℝ)) (fun _ : ℤ ↦ measurableSet_Ioc)
      pairwiseDisjoint_Ioc_intCast' (fun ξ : ℝ ↦ ‖fHat ξ‖ₑ)
    rw [iUnion_Ioc_intCast_eq_univ', Measure.restrict_univ] at hcov
    have hsum_maj : Summable fun ℓ : ℤ ↦
        C₁ * D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖fLp‖ := by
      have heq : (fun ℓ : ℤ ↦ C₁ * D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖fLp‖) =
          fun ℓ : ℤ ↦ (C₁ * D * ‖fLp‖) * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) := by
        ext ℓ; ring
      rw [heq]
      exact (summable_unitIdx_rpow hs).mul_left _
    have hC1_nn : 0 ≤ C₁ := by
      have hmin_pos : 0 < min (Real.sqrt (δ - 1)) 1 :=
        lt_min (Real.sqrt_pos.mpr (by linarith)) one_pos
      dsimp only [C₁]; positivity
    change ∫⁻ ξ : ℝ, ‖fHat ξ‖ₑ < ⊤
    rw [hcov]
    refine (tsum_le_tsum hIoc_enn).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_maj]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_fHat, fun ℓ ↦ ?_⟩
  have h1 := hIoc_enn ℓ
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint_fHat.integrableOn] at h1
  have hC1_nn : 0 ≤ C₁ := by
    have hmin_pos : 0 < min (Real.sqrt (δ - 1)) 1 :=
      lt_min (Real.sqrt_pos.mpr (by linarith)) one_pos
    dsimp only [C₁]; positivity
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

/-- **Proposition `prop_2`** (explicit constant): every signal `f ∈ SplineFreeNodesClass τ δ s D`
admits an `L¹` Fourier transform `fHat` with approximate bandwidth `Ω` at tolerance `θ > 0` whenever
`((32 / (Real.pi * s)) * D / (τ * θ * min (Real.sqrt (δ - 1)) 1)) ^ (1 / s) ≤ (⌊Ω⌋ : ℝ)`. -/
theorem hasApproxBandwidth_splineFreeNodes_explicit {τ δ s D θ Ω : ℝ} {f : ℝ → ℂ}
    (hf : f ∈ SplineFreeNodesClass τ δ s D) (hθ : 0 < θ)
    (hΩ : ((32 / (Real.pi * s)) * D / (τ * θ * min (Real.sqrt (δ - 1)) 1)) ^ (1 / s) ≤
      (⌊Ω⌋ : ℝ)) :
    ∃ fHat : ℝ → ℂ, HasFourierTransformL1 f fHat ∧ HasApproxBandwidth fHat Ω θ := by
  rcases hf with ⟨hτ, hδ, hs, hD, φ, hφ, lam, c, hlam, hinf, hτ_ess, hbd, _, hf2, hf_has, hf_norm⟩
  let φLp : Lp ℂ 2 (volume : Measure ℝ) := hφ.toLp φ
  let fLp : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f
  let φHat : ℝ → ℂ := ((𝓕 φLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
  let fHat : ℝ → ℂ := ((𝓕 fLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
  let minTerm : ℝ := min (Real.sqrt (δ - 1)) 1
  have hmin_pos : 0 < minTerm := lt_min (Real.sqrt_pos.mpr (by linarith)) one_pos
  have hden_pos : 0 < τ * θ * minTerm := by positivity
  have hrhs_pos : 0 < ((32 / (Real.pi * s)) * D / (τ * θ * minTerm)) ^ (1 / s) :=
    Real.rpow_pos_of_pos (div_pos (mul_pos (div_pos (by norm_num)
      (mul_pos Real.pi_pos hs)) hD) hden_pos) _
  have hfloor_int : (1 : ℤ) ≤ ⌊Ω⌋ := Int.cast_pos.mp (hrhs_pos.trans_le hΩ)
  let M : ℕ := ⌊Ω⌋.toNat
  have hM : 1 ≤ M := by omega
  have hM_cast : (M : ℝ) = (⌊Ω⌋ : ℝ) := by
    simp only [M]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ ⌊Ω⌋)
  have hM_le_Ω : (M : ℝ) ≤ Ω := hM_cast.symm ▸ Int.floor_le Ω
  have hsep : ∀ j k : ℤ, j ≠ k → δ ≤ |lam j - lam k| := by
    intro j k hne
    let S_sep : Set ℝ := {r : ℝ | ∃ j' k' : ℤ, j' ≠ k' ∧ r = |lam k' - lam j'|}
    have hne_set : S_sep.Nonempty := ⟨|lam 1 - lam 0|, 0, 1, by omega, rfl⟩
    have hbdd_set : BddBelow S_sep := ⟨0, fun r ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _⟩
    have hmem : |lam j - lam k| ∈ S_sep := ⟨k, j, hne.symm, rfl⟩
    rw [← hinf]
    exact csInf_le hbdd_set hmem
  have hτ_ae : ∀ᵐ ξ ∂((volume : Measure ℝ).restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))),
      τ ≤ ‖φHat ξ‖ := by
    have hsub_bdd : IsBoundedUnder (· ≥ ·)
        (ae ((volume : Measure ℝ).restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))))
        (fun ξ : ℝ ↦ ‖φHat ξ‖) :=
      ⟨0, ae_of_all _ fun ξ ↦ norm_nonneg (φHat ξ)⟩
    have hae := ae_essInf_le (f := fun ξ : ℝ ↦ ‖φHat ξ‖)
      (μ := (volume : Measure ℝ).restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) hsub_bdd
    change ∀ᵐ ξ ∂((volume : Measure ℝ).restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))),
      essInf (fun ξ ↦ ‖φHat ξ‖) ((volume : Measure ℝ).restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) ≤
        ‖φHat ξ‖ at hae
    rwa [show essInf (fun ξ ↦ ‖φHat ξ‖)
        ((volume : Measure ℝ).restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) = τ from hτ_ess] at hae
  obtain ⟨hfHat_int, hIoc_bd⟩ :=
    splineFreeNodes_subseq_limit hτ hδ hD hs hsep hτ_ae hbd hf_has
  refine ⟨fHat, hasFourierTransformL1_of_memLp_two hf2 hfHat_int (.of_forall fun _ ↦ rfl),
    hfHat_int, ?_⟩
  let C₁ : ℝ := 16 / (Real.pi * τ * minTerm)
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hhas_tail := setIntegral_Ioi_eq_tsum_Ioc (M := M)
    (hfHat_int.norm.add hfHat_int.norm.comp_neg).integrableOn
  have hk_bd : ∀ k : ℕ,
      ∫ ξ in Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ), (‖fHat ξ‖ + ‖fHat (-ξ)‖) ≤
        2 * C₁ * D * (1 + ((M + k : ℕ) : ℝ)) ^ (-s - 1) := by
    intro k
    let ℓ : ℤ := (M + k : ℕ)
    have hIoc_pos : Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ) =
        Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1) := by
      simp [ℓ, Nat.cast_add, add_assoc]
    let ℓ' : ℤ := -ℓ - 1
    have hIoc_neg : -(Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ)) =
        Set.Ico (ℓ' : ℝ) ((ℓ' : ℝ) + 1) := by
      ext y
      simp only [Set.mem_neg, Set.mem_Ioc, Set.mem_Ico, ℓ', ℓ]
      push_cast
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hidx_pos : unitIdx ℓ = M + k := by
      have h0 : 0 ≤ ℓ := Int.natCast_nonneg (M + k)
      rw [unitIdx_def, ite_eq_left h0]
      exact Int.toNat_natCast (M + k)
    have hidx_neg : unitIdx ℓ' = M + k := by
      have h0 : ¬ (0 ≤ ℓ') := by dsimp only [ℓ', ℓ]; omega
      rw [unitIdx_def, ite_eq_right h0]
      have hnn : 0 ≤ -ℓ' - 1 := by dsimp only [ℓ', ℓ]; omega
      exact Nat.cast_injective (R := ℤ) (by
        rw [Int.toNat_of_nonneg hnn]
        dsimp only [ℓ', ℓ]; omega)
    have hpos_le : ∫ ξ in Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ), ‖fHat ξ‖ ≤
        C₁ * D * (1 + ((M + k : ℕ) : ℝ)) ^ (-s - 1) := by
      rw [hIoc_pos]
      calc ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖fHat ξ‖
          ≤ C₁ * D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖fLp‖ := hIoc_bd ℓ
        _ ≤ C₁ * D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * 1 :=
            mul_le_mul_of_nonneg_left hf_norm (by positivity)
        _ = C₁ * D * (1 + ((M + k : ℕ) : ℝ)) ^ (-s - 1) := by rw [hidx_pos, mul_one]
    have hneg_eq : ∫ ξ in Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ), ‖fHat (-ξ)‖ =
        ∫ y in Set.Ioc (ℓ' : ℝ) ((ℓ' : ℝ) + 1), ‖fHat y‖ := by
      have h1' : (Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ)).indicator
          (fun ξ ↦ ‖fHat (-ξ)‖) =
          fun ξ ↦ (-(Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ))).indicator
            (fun y ↦ ‖fHat y‖) (-ξ) := by
        ext ξ
        by_cases hξ : ξ ∈ Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ)
        · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem (Set.neg_mem_neg.mpr hξ)]
        · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem (mt Set.neg_mem_neg.mp hξ)]
      rw [← integral_indicator measurableSet_Ioc, h1', integral_neg_eq_self,
        integral_indicator measurableSet_Ioc.neg, hIoc_neg, integral_Ico_eq_integral_Ioc]
    have hneg_le : ∫ ξ in Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ), ‖fHat (-ξ)‖ ≤
        C₁ * D * (1 + ((M + k : ℕ) : ℝ)) ^ (-s - 1) := by
      rw [hneg_eq]
      calc ∫ y in Set.Ioc (ℓ' : ℝ) ((ℓ' : ℝ) + 1), ‖fHat y‖
          ≤ C₁ * D * (1 + (unitIdx ℓ' : ℝ)) ^ (-s - 1) * ‖fLp‖ := hIoc_bd ℓ'
        _ ≤ C₁ * D * (1 + (unitIdx ℓ' : ℝ)) ^ (-s - 1) * 1 :=
            mul_le_mul_of_nonneg_left hf_norm (by positivity)
        _ = C₁ * D * (1 + ((M + k : ℕ) : ℝ)) ^ (-s - 1) := by rw [hidx_neg, mul_one]
    have hadd_eq :
        ∫ ξ in Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ), (‖fHat ξ‖ + ‖fHat (-ξ)‖) =
          (∫ ξ in Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ), ‖fHat ξ‖) +
            ∫ ξ in Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ), ‖fHat (-ξ)‖ :=
      integral_add hfHat_int.norm.integrableOn hfHat_int.norm.comp_neg.integrableOn
    linarith [hadd_eq, hpos_le, hneg_le]
  have htsum_tail : ∫ ξ in Set.Ioi (M : ℝ), (‖fHat ξ‖ + ‖fHat (-ξ)‖) ≤
      2 * C₁ * D * ((1 / s) * (M : ℝ) ^ (-s)) := by
    calc ∫ ξ in Set.Ioi (M : ℝ), (‖fHat ξ‖ + ‖fHat (-ξ)‖)
        = ∑' k : ℕ, ∫ ξ in Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ),
            (‖fHat ξ‖ + ‖fHat (-ξ)‖) := hhas_tail.tsum_eq.symm
      _ ≤ ∑' k : ℕ, 2 * C₁ * D * (1 + ((M + k : ℕ) : ℝ)) ^ (-s - 1) :=
          Summable.tsum_le_tsum hk_bd hhas_tail.summable
            ((summable_add_one_rpow_neg_sub_one hs M).mul_left _)
      _ = 2 * C₁ * D * ∑' k : ℕ, (1 + ((M + k : ℕ) : ℝ)) ^ (-s - 1) := tsum_mul_left
      _ ≤ 2 * C₁ * D * ((1 / s) * (M : ℝ) ^ (-s)) := by
          gcongr; exact tsum_add_one_rpow_le hs hM
  have hM_pow_bd : (M : ℝ) ^ (-s) ≤ θ / (2 * C₁ * D / s) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hconst_eq : 2 * C₁ * D / (s * θ) =
        (32 / (Real.pi * s)) * D / (τ * θ * minTerm) := by
      dsimp only [C₁]
      field_simp [Real.pi_pos.ne', hs.ne', hτ.ne', hθ.ne', hmin_pos.ne']
      ring
    have hB_pos : 0 < (32 / (Real.pi * s)) * D / (τ * θ * minTerm) :=
      div_pos (mul_pos (div_pos (by norm_num) (mul_pos Real.pi_pos hs)) hD) hden_pos
    have hrpow := Real.rpow_le_rpow hrhs_pos.le (hM_cast ▸ hΩ) hs.le
    rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hs.ne', Real.rpow_one] at hrpow
    have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
    rw [Real.rpow_neg hM_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hM_pos s)
      (div_pos hθ (div_pos (mul_pos (mul_pos two_pos hC₁_pos) hD) hs))]
    calc (θ / (2 * C₁ * D / s))⁻¹ = 2 * C₁ * D / (s * θ) := by
          field_simp [hθ.ne', hs.ne', hD.ne', hC₁_pos.ne']
      _ = (32 / (Real.pi * s)) * D / (τ * θ * minTerm) := hconst_eq
      _ ≤ (M : ℝ) ^ s := hrpow
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  calc ∫ ξ in {ξ : ℝ | Ω < |ξ|}, ‖fHat ξ‖
      ≤ ∫ ξ in {ξ : ℝ | (M : ℝ) < |ξ|}, ‖fHat ξ‖ :=
        setIntegral_mono_set hfHat_int.norm.integrableOn (.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ hξ ↦ lt_of_le_of_lt hM_le_Ω hξ)
    _ = ∫ ξ in Set.Ioi (M : ℝ), (‖fHat ξ‖ + ‖fHat (-ξ)‖) :=
        setIntegral_abs_gt_eq_Ioi hfHat_int.norm M
    _ ≤ 2 * C₁ * D * ((1 / s) * (M : ℝ) ^ (-s)) := htsum_tail
    _ ≤ 2 * C₁ * D * ((1 / s) * (θ / (2 * C₁ * D / s))) := by gcongr
    _ = θ := by field_simp [hC₁_pos.ne', hD.ne', hs.ne']

/-- **Proposition `prop_2`** (`\eqref{eq_P6}`): for every `s > 0`, there exists `C_s > 0` such that
every `f ∈ SplineFreeNodesClass τ δ s D` has `L¹` Fourier transform `fHat` with approximate
bandwidth `Ω` at tolerance `θ > 0` whenever
`C_s * D ^ (1 / s) * (τ * θ * min (Real.sqrt (δ - 1)) 1) ^ (-(1 / s)) ≤ (⌊Ω⌋ : ℝ)`. -/
theorem hasApproxBandwidth_splineFreeNodes {s : ℝ} (hs : 0 < s) :
    ∃ C_s : ℝ, 0 < C_s ∧
      ∀ {τ δ D θ Ω : ℝ} {f : ℝ → ℂ},
        f ∈ SplineFreeNodesClass τ δ s D → 0 < θ →
        C_s * D ^ (1 / s) * (τ * θ * min (Real.sqrt (δ - 1)) 1) ^ (-(1 / s)) ≤ (⌊Ω⌋ : ℝ) →
        ∃ fHat : ℝ → ℂ, HasFourierTransformL1 f fHat ∧ HasApproxBandwidth fHat Ω θ := by
  refine ⟨(32 / (Real.pi * s)) ^ (1 / s),
    Real.rpow_pos_of_pos (div_pos (by norm_num) (mul_pos Real.pi_pos hs)) _, ?_⟩
  intro τ δ D θ Ω f hf hθ hΩ
  have hτ : 0 < τ := hf.1
  have hδ : 1 < δ := hf.2.1
  have hD : 0 < D := hf.2.2.2.1
  have hmin_pos : 0 < min (Real.sqrt (δ - 1)) 1 := lt_min (Real.sqrt_pos.mpr (by linarith)) one_pos
  have hden_pos : 0 < τ * θ * min (Real.sqrt (δ - 1)) 1 := by positivity
  have hK_pos : 0 < 32 / (Real.pi * s) := div_pos (by norm_num) (mul_pos Real.pi_pos hs)
  have heq : ((32 / (Real.pi * s)) * D / (τ * θ * min (Real.sqrt (δ - 1)) 1)) ^ (1 / s) =
      (32 / (Real.pi * s)) ^ (1 / s) * D ^ (1 / s) *
        (τ * θ * min (Real.sqrt (δ - 1)) 1) ^ (-(1 / s)) := by
    rw [div_eq_mul_inv, Real.mul_rpow (mul_nonneg hK_pos.le hD.le) (inv_nonneg.mpr hden_pos.le),
      Real.mul_rpow hK_pos.le hD.le, Real.inv_rpow hden_pos.le, ← Real.rpow_neg hden_pos.le]
  exact hasApproxBandwidth_splineFreeNodes_explicit hf hθ (heq ▸ hΩ)

/-! ### Section 3: Concrete Intended-Domain Model-Class Witnesses -/

private lemma integrable_fourier_gevreyFreqCutoff : Integrable (𝓕 gevreyFreqCutoff) := by
  rw [fourier_gevreyFreqCutoff]
  exact contDiff_gevreyFreqCutoffHat.continuous.integrable_of_hasCompactSupport
    hasCompactSupport_gevreyFreqCutoffHat

private lemma memLp_two_gevreyFreqCutoff : MemLp gevreyFreqCutoff 2 (volume : Measure ℝ) := by
  have hf1 := integrable_gevreyFreqCutoff
  have hinv_f : 𝓕⁻ (𝓕 gevreyFreqCutoff) = gevreyFreqCutoff :=
    contDiff_gevreyFreqCutoff.continuous.fourierInv_fourier_eq hf1
      integrable_fourier_gevreyFreqCutoff
  have hL1 := HasFourierTransformL1.of_integrable
    (memLp_top_of_bound hf1.aestronglyMeasurable (∫ ξ : ℝ, ‖𝓕 gevreyFreqCutoff ξ‖)
      (ae_of_all _ fun x ↦ by
        rw [← congrFun hinv_f x, Real.fourierInv_eq_fourier_neg]
        exact Real.norm_fourier_le_integral_norm _ _))
    hf1 integrable_fourier_gevreyFreqCutoff
  have hsq : Integrable (fun x : ℝ ↦ ‖gevreyFreqCutoff x‖ ^ 2) volume := by
    have hbd : ∀ x : ℝ, ‖gevreyFreqCutoff x‖ ≤ linftyNorm gevreyFreqCutoff := by
      have hm := ae_norm_le_linftyNorm hL1.memLp_top
      have hcont : Continuous (fun x : ℝ ↦ ‖gevreyFreqCutoff x‖) :=
        contDiff_gevreyFreqCutoff.continuous.norm
      intro x
      by_contra hgt
      push Not at hgt
      have hne : ({y : ℝ | linftyNorm gevreyFreqCutoff < ‖gevreyFreqCutoff y‖}).Nonempty :=
        ⟨x, hgt⟩
      have hopen : IsOpen {y : ℝ | linftyNorm gevreyFreqCutoff < ‖gevreyFreqCutoff y‖} :=
        isOpen_lt continuous_const hcont
      have hpos : 0 < volume {y : ℝ | linftyNorm gevreyFreqCutoff < ‖gevreyFreqCutoff y‖} :=
        hopen.measure_pos volume hne
      have heq0 : volume {y : ℝ | linftyNorm gevreyFreqCutoff < ‖gevreyFreqCutoff y‖} = 0 := by
        simpa [not_le] using ae_iff.mp hm
      exact hpos.ne' heq0
    refine (hf1.norm.const_mul (linftyNorm gevreyFreqCutoff)).mono'
      (hf1.aestronglyMeasurable.norm.pow 2) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)
  exact (memLp_two_iff_integrable_sq_norm hf1.aestronglyMeasurable).mpr hsq

private lemma norm_fourier_gevreyFreqCutoff_bound (ξ : ℝ) :
    ‖𝓕 gevreyFreqCutoff ξ‖ ≤ 18 * (1 + |ξ|) ^ (-1 - 1 : ℝ) := by
  by_cases hξ : 2 < |ξ|
  · rw [fourier_gevreyFreqCutoff_eq_zero_of_two_lt_abs hξ, norm_zero]
    positivity
  · have hle2 : |ξ| ≤ 2 := not_lt.mp hξ
    have hnorm : ‖𝓕 gevreyFreqCutoff ξ‖ ≤ 2 := by
      have hsub := norm_fourier_gevreyFreqCutoff_sub_one_le ξ
      calc ‖𝓕 gevreyFreqCutoff ξ‖ = ‖(𝓕 gevreyFreqCutoff ξ - 1) + 1‖ := by ring_nf
        _ ≤ ‖𝓕 gevreyFreqCutoff ξ - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by simp [hsub]
        _ = 2 := by norm_num
    have hbase : 1 + |ξ| ≤ 3 := by linarith
    have hpow_le : (1 + |ξ|) ^ (2 : ℝ) ≤ (3 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hbase (by norm_num)
    have hpow_pos : 0 < (1 + |ξ|) ^ (2 : ℝ) := by positivity
    have hinv : ((3 : ℝ) ^ (2 : ℝ))⁻¹ ≤ ((1 + |ξ|) ^ (2 : ℝ))⁻¹ :=
      (inv_le_inv₀ (by positivity) hpow_pos).mpr hpow_le
    rw [show (-1 - 1 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
    have h3 : (3 : ℝ) ^ (2 : ℝ) = 9 := by norm_num
    calc ‖𝓕 gevreyFreqCutoff ξ‖ ≤ 2 := hnorm
      _ = 18 * ((3 : ℝ) ^ (2 : ℝ))⁻¹ := by rw [h3]; norm_num
      _ ≤ 18 * ((1 + |ξ|) ^ (2 : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)

private lemma norm_toLp_gevreyFreqCutoff_pos :
    0 < ‖memLp_two_gevreyFreqCutoff.toLp gevreyFreqCutoff‖ := by
  let φLp := memLp_two_gevreyFreqCutoff.toLp gevreyFreqCutoff
  have hF_ae : ((𝓕 φLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 gevreyFreqCutoff :=
    integrable_gevreyFreqCutoff.coeFn_fourier_toLp memLp_two_gevreyFreqCutoff
  have hsq : (2 : ℝ) ≤ ‖φLp‖ ^ 2 := by
    have hpl : ‖φLp‖ = ‖(𝓕 φLp : Lp ℂ 2 (volume : Measure ℝ))‖ :=
      ((Lp.fourierTransformₗᵢ ℝ ℂ).norm_map φLp).symm
    rw [hpl, lp_two_norm_sq_eq_integral]
    have hint_f : Integrable (fun ξ : ℝ ↦ ‖𝓕 gevreyFreqCutoff ξ‖ ^ 2) volume := by
      have hf2 := integrable_gevreyFreqCutoff.memLp_fourier_two memLp_two_gevreyFreqCutoff
      exact (memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).mp hf2
    have heq : ∫ ξ : ℝ, ‖((𝓕 φLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 =
        ∫ ξ : ℝ, ‖𝓕 gevreyFreqCutoff ξ‖ ^ 2 :=
      integral_congr_ae (hF_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    rw [heq]
    have hIcc : ∫ ξ in Set.Icc (-1 : ℝ) 1, ‖𝓕 gevreyFreqCutoff ξ‖ ^ 2 = 2 := by
      have hcongr : Set.EqOn (fun ξ : ℝ ↦ ‖𝓕 gevreyFreqCutoff ξ‖ ^ 2) (fun _ ↦ (1 : ℝ))
          (Set.Icc (-1 : ℝ) 1) := fun ξ hξ ↦ by
        dsimp only
        rw [fourier_gevreyFreqCutoff_eq_one_of_abs_le_one (abs_le.mpr hξ), norm_one, one_pow]
      rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    rw [← hIcc]
    exact setIntegral_le_integral hint_f (.of_forall fun _ ↦ sq_nonneg _)
  have h0 : 0 < ‖φLp‖ ^ 2 := by linarith
  exact lt_of_le_of_ne (norm_nonneg φLp) fun heq ↦ by
    rw [← heq, sq, mul_zero] at h0
    exact lt_irrefl 0 h0

private lemma riesz_gevreyFreqCutoff_step_one (S : Finset ℤ) (c : Fin 1 → ℤ → ℂ) :
    (1 / 2 : ℝ) * (∑ i : Fin 1, ∑ k ∈ S, ‖c i k‖ ^ 2) ≤
        ‖∑ i : Fin 1, ∑ k ∈ S, c i k •
          shiftLp (k : ℝ) (memLp_two_gevreyFreqCutoff.toLp gevreyFreqCutoff)‖ ^ 2 ∧
      ‖∑ i : Fin 1, ∑ k ∈ S, c i k •
          shiftLp (k : ℝ) (memLp_two_gevreyFreqCutoff.toLp gevreyFreqCutoff)‖ ^ 2 ≤
        (16 : ℝ) * (∑ i : Fin 1, ∑ k ∈ S, ‖c i k‖ ^ 2) := by
  let φLp := memLp_two_gevreyFreqCutoff.toLp gevreyFreqCutoff
  let d := c 0
  let f_S := ∑ k ∈ S, d k • shiftLp (k : ℝ) φLp
  let m_S : ℝ → ℂ := freeExpSum S d (fun k : ℤ ↦ (k : ℝ))
  let φHat := ((𝓕 φLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
  have hF_ae := ae_coeFn_fourier_finset_shiftLp S d (fun k : ℤ ↦ (k : ℝ)) φLp
  have hφ_ae : φHat =ᵐ[volume] 𝓕 gevreyFreqCutoff :=
    integrable_gevreyFreqCutoff.coeFn_fourier_toLp memLp_two_gevreyFreqCutoff
  have hF_ae' : ((𝓕 f_S : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ m_S ξ * 𝓕 gevreyFreqCutoff ξ := by
    filter_upwards [hF_ae, hφ_ae] with ξ h1 h2
    exact h1.trans (congrArg (m_S ξ * ·) h2)
  have hnorm_eq : ‖f_S‖ ^ 2 = ∫ ξ : ℝ, ‖m_S ξ * 𝓕 gevreyFreqCutoff ξ‖ ^ 2 := by
    have hpl : ‖f_S‖ = ‖(𝓕 f_S : Lp ℂ 2 (volume : Measure ℝ))‖ :=
      ((Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f_S).symm
    rw [hpl, lp_two_norm_sq_eq_integral]
    exact integral_congr_ae (hF_ae'.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hm_sq_int : Integrable (fun ξ : ℝ ↦ ‖m_S ξ * 𝓕 gevreyFreqCutoff ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm
      ((Lp.memLp (𝓕 f_S)).ae_eq hF_ae').aestronglyMeasurable).mp ((Lp.memLp (𝓕 f_S)).ae_eq hF_ae')
  have hparseval : ∀ a : ℝ, ∫ ξ in Set.Icc a (a + 1), ‖m_S ξ‖ ^ 2 = ∑ k ∈ S, ‖d k‖ ^ 2 := by
    intro a
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hcont : Continuous fun ξ : ℝ ↦ ‖m_S ξ‖ ^ 2 :=
      (continuous_freeExpSum S d (fun k : ℤ ↦ (k : ℝ))).norm.pow 2
    have hper : Function.Periodic (fun ξ : ℝ ↦ ‖m_S ξ‖ ^ 2) 1 := fun ξ ↦ by
      have hm_per : m_S (ξ + 1) = m_S ξ := by
        simp only [m_S, freeExpSum_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hexp : -2 * Real.pi * Complex.I * (((k : ℝ) * (ξ + 1) : ℝ) : ℂ) =
            -2 * Real.pi * Complex.I * (((k : ℝ) * ξ : ℝ) : ℂ) +
              ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      change ‖m_S (ξ + 1)‖ ^ 2 = ‖m_S ξ‖ ^ 2
      rw [hm_per]
    rw [hper.intervalIntegral_add_eq a (-1 / 2)]
    have hexpand : ∀ ξ : ℝ, ‖m_S ξ‖ ^ 2 = ∑ j ∈ S, ∑ k ∈ S,
        ((d j * starRingEnd ℂ (d k)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((((j - k : ℤ) : ℝ) * ξ : ℝ) : ℂ))).re := by
      intro ξ
      let freq : ℤ → ℝ := fun k ↦ (k : ℝ)
      have hms_eq : m_S ξ = Fourier.inghamExpSum S d (-freq) ξ := by
        rw [Fourier.inghamExpSum_neg_freq]
        exact freeExpSum_eq S d freq ξ
      rw [hms_eq, Fourier.norm_inghamExpSum_sq_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have harg : ((-freq) j - (-freq) k) * ξ = -(((j - k : ℤ) : ℝ) * ξ) := by
        dsimp only [freq, Pi.neg_apply]; push_cast; ring
      rw [harg, Complex.ofReal_neg]
      congr 3
      ring
    have hint_pair : ∀ j k : ℤ, IntervalIntegrable (fun ξ : ℝ ↦
        ((d j * starRingEnd ℂ (d k)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((((j - k : ℤ) : ℝ) * ξ : ℝ) : ℂ))).re)
        volume (-1 / 2) (-1 / 2 + 1) := fun j k ↦ by
      have hc : Continuous fun ξ : ℝ ↦
          ((d j * starRingEnd ℂ (d k)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((((j - k : ℤ) : ℝ) * ξ : ℝ) : ℂ))).re := by
        fun_prop
      exact hc.intervalIntegrable (-1 / 2) (-1 / 2 + 1)
    have hint_j : ∀ j : ℤ, IntervalIntegrable (fun ξ : ℝ ↦
        ∑ k ∈ S, ((d j * starRingEnd ℂ (d k)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((((j - k : ℤ) : ℝ) * ξ : ℝ) : ℂ))).re)
        volume (-1 / 2) (-1 / 2 + 1) := fun j ↦ by
      have hs := IntervalIntegrable.sum S fun k _ ↦ hint_pair j k
      convert hs using 1; ext ξ; simp
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hint_j j)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [intervalIntegral.integral_finsetSum (fun k _ ↦ hint_pair j k),
      ← Finset.add_sum_erase S _ hj]
    have hdiag : ∫ ξ in (-1 / 2 : ℝ)..(-1 / 2 + 1),
        ((d j * starRingEnd ℂ (d j)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((((j - j : ℤ) : ℝ) * ξ : ℝ) : ℂ))).re =
        ‖d j‖ ^ 2 := by
      have hcon : (fun ξ : ℝ ↦ ((d j * starRingEnd ℂ (d j)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((((j - j : ℤ) : ℝ) * ξ : ℝ) : ℂ))).re) =
          fun _ ↦ ‖d j‖ ^ 2 := by
        ext ξ
        have hdj : d j * starRingEnd ℂ (d j) = ((‖d j‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [sub_self, Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          mul_one, hdj]
        exact Complex.ofReal_re _
      rw [hcon, intervalIntegral.integral_const]
      norm_num
    have hoff : ∑ k ∈ S.erase j, ∫ ξ in (-1 / 2 : ℝ)..(-1 / 2 + 1),
        ((d j * starRingEnd ℂ (d k)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((((j - k : ℤ) : ℝ) * ξ : ℝ) : ℂ))).re = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      have hdiffC : ((j - k : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
      let F : ℝ → ℂ := fun ξ ↦
        (d j * starRingEnd ℂ (d k)) / (-2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((((j - k : ℤ) : ℝ) * ξ : ℝ) : ℂ))
      have hderiv : ∀ ξ ∈ Set.uIcc (-1 / 2 : ℝ) (-1 / 2 + 1),
          HasDerivAt (fun x ↦ (F x).re)
            (((d j * starRingEnd ℂ (d k)) *
              Complex.exp (-2 * Real.pi * Complex.I * ((((j - k : ℤ) : ℝ) * ξ : ℝ) : ℂ))).re)
            ξ := by
        intro ξ _
        have hc_d : HasDerivAt F
            ((d j * starRingEnd ℂ (d k)) *
              Complex.exp (-2 * Real.pi * Complex.I * ((((j - k : ℤ) : ℝ) * ξ : ℝ) : ℂ))) ξ := by
          have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp
              (-2 * Real.pi * Complex.I * ((((j - k : ℤ) : ℝ) * x : ℝ) : ℂ)))
              (Complex.exp (-2 * Real.pi * Complex.I * ((((j - k : ℤ) : ℝ) * ξ : ℝ) : ℂ)) *
                (-2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ))) ξ := by
            have hlin : HasDerivAt (fun x : ℝ ↦
                -2 * Real.pi * Complex.I * ((((j - k : ℤ) : ℝ) * x : ℝ) : ℂ))
                (-2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ)) ξ := by
              have hmul_c := (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul
                (-2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ))
              rw [show -2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) * Complex.ofRealCLM 1 =
                -2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) by simp] at hmul_c
              refine hmul_c.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
              change -2 * Real.pi * Complex.I * ((((j - k : ℤ) : ℝ) * x : ℝ) : ℂ) =
                -2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) * (x : ℂ)
              push_cast
              ring
            simpa only [Function.comp_def] using hlin.cexp
          have hmul := hexp.const_mul
            ((d j * starRingEnd ℂ (d k)) / (-2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ)))
          refine hmul.congr_deriv ?_
          have hden : (-2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ)) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
              (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hdiffC
          field_simp [hden]
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ hc_d
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_pair j k)]
      have hperF : F (-1 / 2 + 1) = F (-1 / 2) := by
        simp only [F]
        congr 1
        have hexp : -2 * Real.pi * Complex.I * ((((j - k : ℤ) : ℝ) * (-1 / 2 + 1) : ℝ) : ℂ) =
            -2 * Real.pi * Complex.I * ((((j - k : ℤ) : ℝ) * (-1 / 2) : ℝ) : ℂ) +
              ((-(j - k) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hperF, sub_self]
    rw [hdiag, hoff, add_zero]
  simp only [Fin.sum_univ_one]
  change (1 / 2 : ℝ) * ∑ k ∈ S, ‖d k‖ ^ 2 ≤ ‖f_S‖ ^ 2 ∧
    ‖f_S‖ ^ 2 ≤ 16 * ∑ k ∈ S, ‖d k‖ ^ 2
  constructor
  · have heq_on : ∫ ξ in Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖m_S ξ‖ ^ 2 =
        ∫ ξ in Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖m_S ξ * 𝓕 gevreyFreqCutoff ξ‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Icc fun ξ hξ ↦ ?_
      have habs : |ξ| ≤ 1 := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      rw [fourier_gevreyFreqCutoff_eq_one_of_abs_le_one habs, mul_one]
    have hIcc_eq : Set.Icc (-1 / 2 : ℝ) (-1 / 2 + 1) = Set.Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
    have hp := hIcc_eq ▸ hparseval (-1 / 2)
    have hle_tot : ∫ ξ in Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖m_S ξ‖ ^ 2 ≤ ‖f_S‖ ^ 2 := by
      rw [heq_on, hnorm_eq]
      exact setIntegral_le_integral hm_sq_int (.of_forall fun _ ↦ sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ k ∈ S, ‖d k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  · have hsupp : ∀ ξ : ℝ, ξ ∉ Set.Icc (-2 : ℝ) 2 → ‖m_S ξ * 𝓕 gevreyFreqCutoff ξ‖ ^ 2 = 0 := by
      intro ξ hξ
      have hgt : 2 < |ξ| := by
        by_contra hle
        exact hξ (abs_le.mp (not_lt.mp hle))
      rw [fourier_gevreyFreqCutoff_eq_zero_of_two_lt_abs hgt, mul_zero, norm_zero, sq, mul_zero]
    have hint_supp : ∫ ξ : ℝ, ‖m_S ξ * 𝓕 gevreyFreqCutoff ξ‖ ^ 2 =
        ∫ ξ in Set.Icc (-2 : ℝ) 2, ‖m_S ξ * 𝓕 gevreyFreqCutoff ξ‖ ^ 2 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
    have hbd_on : ∀ ξ ∈ Set.Icc (-2 : ℝ) 2,
        ‖m_S ξ * 𝓕 gevreyFreqCutoff ξ‖ ^ 2 ≤ 4 * ‖m_S ξ‖ ^ 2 := fun ξ _ ↦ by
      have hsub := norm_fourier_gevreyFreqCutoff_sub_one_le ξ
      have hF2 : ‖𝓕 gevreyFreqCutoff ξ‖ ≤ 2 := by
        calc ‖𝓕 gevreyFreqCutoff ξ‖ = ‖(𝓕 gevreyFreqCutoff ξ - 1) + 1‖ := by ring_nf
          _ ≤ ‖𝓕 gevreyFreqCutoff ξ - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 + 1 := by simp [hsub]
          _ = 2 := by norm_num
      rw [norm_mul, mul_pow]
      have hF4 : ‖𝓕 gevreyFreqCutoff ξ‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (𝓕 gevreyFreqCutoff ξ)]
      calc ‖m_S ξ‖ ^ 2 * ‖𝓕 gevreyFreqCutoff ξ‖ ^ 2
          ≤ ‖m_S ξ‖ ^ 2 * 4 := mul_le_mul_of_nonneg_left hF4 (sq_nonneg _)
        _ = 4 * ‖m_S ξ‖ ^ 2 := by ring
    have hm_cont : Continuous fun ξ : ℝ ↦ ‖m_S ξ‖ ^ 2 :=
      (continuous_freeExpSum S d (fun k : ℤ ↦ (k : ℝ))).norm.pow 2
    have hsum_4 : ∫ ξ in Set.Icc (-2 : ℝ) 2, ‖m_S ξ‖ ^ 2 = 4 * ∑ k ∈ S, ‖d k‖ ^ 2 := by
      have h12 := intervalIntegral.integral_add_adjacent_intervals
        (hm_cont.intervalIntegrable (μ := volume) (-2) (-1))
        (hm_cont.intervalIntegrable (μ := volume) (-1) 0)
      have h34 := intervalIntegral.integral_add_adjacent_intervals
        (hm_cont.intervalIntegrable (μ := volume) 0 1)
        (hm_cont.intervalIntegrable (μ := volume) 1 2)
      have hall := intervalIntegral.integral_add_adjacent_intervals
        (hm_cont.intervalIntegrable (μ := volume) (-2) 0)
        (hm_cont.intervalIntegrable (μ := volume) 0 2)
      have hp1 := hparseval (-2)
      have hp2 := hparseval (-1)
      have hp3 := hparseval 0
      have hp4 := hparseval 1
      norm_num at hp1 hp2 hp3 hp4
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)] at hp1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)] at hp2
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)] at hp3
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)] at hp4
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      linarith
    have hint_4m : IntegrableOn (fun ξ : ℝ ↦ 4 * ‖m_S ξ‖ ^ 2) (Set.Icc (-2 : ℝ) 2) volume :=
      (hm_cont.continuousOn.integrableOn_Icc).const_mul 4
    rw [hnorm_eq, hint_supp]
    calc ∫ ξ in Set.Icc (-2 : ℝ) 2, ‖m_S ξ * 𝓕 gevreyFreqCutoff ξ‖ ^ 2
        ≤ ∫ ξ in Set.Icc (-2 : ℝ) 2, 4 * ‖m_S ξ‖ ^ 2 :=
          setIntegral_mono_on hm_sq_int.integrableOn hint_4m measurableSet_Icc hbd_on
      _ = 4 * ∫ ξ in Set.Icc (-2 : ℝ) 2, ‖m_S ξ‖ ^ 2 := integral_const_mul _ _
      _ = 16 * ∑ k ∈ S, ‖d k‖ ^ 2 := by rw [hsum_4]; ring

private lemma gevreyFreqCutoff_0_pos : 0 < ‖gevreyFreqCutoff 0‖ := by
  have h1 := integrable_gevreyFreqCutoff.norm
  have hf_hat_int : Integrable gevreyFreqCutoffHat :=
    contDiff_gevreyFreqCutoffHat.continuous.integrable_of_hasCompactSupport
      hasCompactSupport_gevreyFreqCutoffHat
  have h0 : gevreyFreqCutoff 0 = ∫ ξ : ℝ, gevreyFreqCutoffHat ξ := by
    rw [gevreyFreqCutoff_def, Real.fourierInv_eq]
    simp
  have hre_eq : (gevreyFreqCutoff 0).re = ∫ ξ : ℝ, (gevreyFreqCutoffHat ξ).re := by
    rw [h0]
    exact (Complex.reCLM.integral_comp_comm hf_hat_int).symm
  have hre_nn : ∀ ξ : ℝ, 0 ≤ (gevreyFreqCutoffHat ξ).re := gevreyFreqCutoffHat_re_nonneg
  have hre_int : Integrable (fun ξ : ℝ ↦ (gevreyFreqCutoffHat ξ).re) :=
    Complex.reCLM.integrable_comp hf_hat_int
  have hsub : (∫ ξ in Set.Icc (-1 : ℝ) 1, (gevreyFreqCutoffHat ξ).re) ≤
      ∫ ξ : ℝ, (gevreyFreqCutoffHat ξ).re :=
    setIntegral_le_integral hre_int (ae_of_all _ hre_nn)
  have hIcc : ∫ ξ in Set.Icc (-1 : ℝ) 1, (gevreyFreqCutoffHat ξ).re = 2 := by
    have hcongr : Set.EqOn (fun ξ : ℝ ↦ (gevreyFreqCutoffHat ξ).re) (fun _ ↦ (1 : ℝ))
        (Set.Icc (-1 : ℝ) 1) := fun ξ hξ ↦ by
      have h1' := fourier_gevreyFreqCutoff_eq_one_of_abs_le_one (abs_le.mpr hξ)
      rw [fourier_gevreyFreqCutoff] at h1'
      simp [h1']
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hre_pos : 0 < (gevreyFreqCutoff 0).re := by linarith
  exact lt_of_lt_of_le hre_pos (Complex.re_le_norm _)

/-- Concrete non-vacuity witness for `ShiftInvariantClass` (`propo:example-SIS`):
the normalized cutoff `f = (‖φ‖₂)⁻¹ • gevreyFreqCutoff` belongs to
`ShiftInvariantClass 1 (1 / 2) 16 18 1` and is nonzero (`0 < ‖f 0‖`). -/
theorem exists_mem_shiftInvariantClass_witness :
    ∃ f : ℝ → ℂ, f ∈ ShiftInvariantClass 1 (1 / 2) 16 18 1 ∧ 0 < ‖f 0‖ := by
  let φLp := memLp_two_gevreyFreqCutoff.toLp gevreyFreqCutoff
  have hnorm_pos : 0 < ‖φLp‖ := norm_toLp_gevreyFreqCutoff_pos
  let α : ℂ := ((1 / ‖φLp‖ : ℝ) : ℂ)
  let f : ℝ → ℂ := fun x ↦ α * gevreyFreqCutoff x
  have hf2 : MemLp f 2 (volume : Measure ℝ) := memLp_two_gevreyFreqCutoff.const_mul α
  have hLpf_eq : hf2.toLp f = α • φLp := by
    apply Lp.ext
    filter_upwards [hf2.coeFn_toLp, Lp.coeFn_smul α φLp,
      memLp_two_gevreyFreqCutoff.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
  have hf_norm : ‖hf2.toLp f‖ ≤ 1 := by
    rw [hLpf_eq, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (one_div_nonneg.mpr (norm_nonneg _)), one_div_mul_cancel hnorm_pos.ne']
  have hf_mem_V : hf2.toLp f ∈ shiftInvariantSpace (fun _ : Fin 1 ↦ φLp) := by
    rw [hLpf_eq, shiftInvariantSpace_def]
    refine Submodule.le_topologicalClosure _ (Submodule.smul_mem _ α (Submodule.subset_span ?_))
    refine ⟨(0, 0), ?_⟩
    apply Lp.ext
    filter_upwards [coeFn_shiftLp ((0 : ℤ) : ℝ) φLp] with x hx
    rw [hx, Int.cast_zero, sub_zero]
  have hbd_ae : ∀ i : Fin 1, ∀ᵐ ξ ∂(volume : Measure ℝ),
      ‖((𝓕 (memLp_two_gevreyFreqCutoff.toLp gevreyFreqCutoff) :
          Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ≤ 18 * (1 + |ξ|) ^ (-1 - 1 : ℝ) := by
    intro _
    filter_upwards [integrable_gevreyFreqCutoff.coeFn_fourier_toLp memLp_two_gevreyFreqCutoff]
      with ξ hξ
    rw [hξ]
    exact norm_fourier_gevreyFreqCutoff_bound ξ
  have hf0_pos : 0 < ‖f 0‖ := by
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hnorm_pos.le)]
    exact mul_pos (one_div_pos.mpr hnorm_pos) gevreyFreqCutoff_0_pos
  refine ⟨f, ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ gevreyFreqCutoff, fun _ ↦ memLp_two_gevreyFreqCutoff,
    ⟨by norm_num, by norm_num, riesz_gevreyFreqCutoff_step_one⟩,
    hbd_ae, hf2, hf_mem_V, hf_norm⟩, hf0_pos⟩

/-- Concrete non-vacuity witness for `SplineFreeNodesClass` (`prop_2`):
the normalized cutoff `f = (‖φ‖₂)⁻¹ • gevreyFreqCutoff` with uniform `2`-separated nodes
`λ k = 2 * k` belongs to `SplineFreeNodesClass 1 2 1 18` and is nonzero (`0 < ‖f 0‖`). -/
theorem exists_mem_splineFreeNodesClass_witness :
    ∃ f : ℝ → ℂ, f ∈ SplineFreeNodesClass 1 2 1 18 ∧ 0 < ‖f 0‖ := by
  let φLp := memLp_two_gevreyFreqCutoff.toLp gevreyFreqCutoff
  have hnorm_pos : 0 < ‖φLp‖ := norm_toLp_gevreyFreqCutoff_pos
  let α : ℂ := ((1 / ‖φLp‖ : ℝ) : ℂ)
  let f : ℝ → ℂ := fun x ↦ α * gevreyFreqCutoff x
  let lam : ℤ → ℝ := fun k ↦ 2 * (k : ℝ)
  let c : ℤ → ℂ := fun k ↦ if k = 0 then α else 0
  have hf2 : MemLp f 2 (volume : Measure ℝ) := memLp_two_gevreyFreqCutoff.const_mul α
  have hLpf_eq : hf2.toLp f = α • φLp := by
    apply Lp.ext
    filter_upwards [hf2.coeFn_toLp, Lp.coeFn_smul α φLp,
      memLp_two_gevreyFreqCutoff.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
  have hf_norm : ‖hf2.toLp f‖ ≤ 1 := by
    rw [hLpf_eq, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (one_div_nonneg.mpr (norm_nonneg _)), one_div_mul_cancel hnorm_pos.ne']
  have hlam : StrictMono lam := fun j k hjk ↦ by
    dsimp only [lam]
    have hjk' : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
    linarith
  have hinf : sInf {r : ℝ | ∃ j k : ℤ, j ≠ k ∧ r = |lam k - lam j|} = 2 := by
    let S_sep : Set ℝ := {r : ℝ | ∃ j k : ℤ, j ≠ k ∧ r = |lam k - lam j|}
    have hmem2 : (2 : ℝ) ∈ S_sep := ⟨0, 1, by omega, by simp [lam]⟩
    have hlow : ∀ r ∈ S_sep, (2 : ℝ) ≤ r := by
      rintro r ⟨j, k, hne, rfl⟩
      have hdiff : (1 : ℝ) ≤ |(k : ℝ) - (j : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
          rw [abs_of_neg (by linarith)]; linarith
      dsimp only [lam]
      rw [show 2 * (k : ℝ) - 2 * (j : ℝ) = 2 * ((k : ℝ) - (j : ℝ)) by ring, abs_mul,
        abs_of_pos two_pos]
      linarith
    exact le_antisymm (csInf_le ⟨0, fun r ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _⟩ hmem2)
      (le_csInf ⟨2, hmem2⟩ hlow)
  have hτ_ess : essInf
      (fun ξ : ℝ ↦ ‖((𝓕 φLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖)
      ((volume : Measure ℝ).restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) = 1 := by
    let μ := (volume : Measure ℝ).restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))
    have hμ_ne : μ ≠ 0 := by
      intro h0
      have hvol : μ (Set.Icc (-1 / 2 : ℝ) (1 / 2)) = 0 := by simp [h0]
      rw [Measure.restrict_apply_self, Real.volume_Icc] at hvol
      norm_num at hvol
    have hφ_ae := ae_restrict_of_ae (s := Set.Icc (-1 / 2 : ℝ) (1 / 2))
      (integrable_gevreyFreqCutoff.coeFn_fourier_toLp memLp_two_gevreyFreqCutoff)
    have hae_one : (fun ξ : ℝ ↦ ‖((𝓕 φLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖) =ᵐ[μ]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hφ_ae, ae_restrict_mem measurableSet_Icc] with ξ hξ1 hξ2
      have habs : |ξ| ≤ 1 := abs_le.mpr ⟨by linarith [hξ2.1], by linarith [hξ2.2]⟩
      rw [hξ1, fourier_gevreyFreqCutoff_eq_one_of_abs_le_one habs, norm_one]
    rw [essInf_congr_ae hae_one, essInf_const (1 : ℝ) hμ_ne]
  have hbd_ae : ∀ᵐ ξ ∂(volume : Measure ℝ),
      ‖((𝓕 φLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ≤ 18 * (1 + |ξ|) ^ (-1 - 1 : ℝ) := by
    filter_upwards [integrable_gevreyFreqCutoff.coeFn_fourier_toLp memLp_two_gevreyFreqCutoff]
      with ξ hξ
    rw [hξ]
    exact norm_fourier_gevreyFreqCutoff_bound ξ
  have hc_sum : Summable fun k : ℤ ↦ ‖c k‖ ^ 2 :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp only [Finset.mem_singleton] at hk
      simp [c, hk]
  have hf_has : HasSum (fun k : ℤ ↦ c k • shiftLp (lam k) φLp) (hf2.toLp f) := by
    have h0 : c 0 • shiftLp (lam 0) φLp = hf2.toLp f := by
      simp only [c, ↓reduceIte, lam, Int.cast_zero, mul_zero]
      rw [hLpf_eq]
      congr 1
      apply Lp.ext
      filter_upwards [coeFn_shiftLp (0 : ℝ) φLp] with x hx
      simpa only [sub_zero] using hx
    refine h0 ▸ hasSum_single (0 : ℤ) fun k hk ↦ ?_
    simp [c, hk]
  have hf0_pos : 0 < ‖f 0‖ := by
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hnorm_pos.le)]
    exact mul_pos (one_div_pos.mpr hnorm_pos) gevreyFreqCutoff_0_pos
  refine ⟨f, ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    gevreyFreqCutoff, memLp_two_gevreyFreqCutoff, lam, c, hlam, hinf, hτ_ess, hbd_ae, hc_sum,
    hf2, hf_has, hf_norm⟩, hf0_pos⟩

end Papers.arxiv_2412_12994

