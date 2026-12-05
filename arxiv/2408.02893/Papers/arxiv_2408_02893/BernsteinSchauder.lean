/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "A priori
   estimates and Liouville-type theorems for the semilinear parabolic equations involving the
   nonlinear gradient source", arXiv:2408.02893, https://arxiv.org/abs/2408.02893, DOI:
   https://doi.org/10.1007/s00526-024-02907-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2408_02893.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeSpace
import TauCeti.Analysis.PDE.Parabolic.Holder.DuhamelPotential.Basic
import TauCeti.Analysis.PDE.Parabolic.Holder.Trace

/-!
# Parabolic Schauder Bootstrap Near Nonzero Gradient (`arXiv:2408.02893v1`)

This module proves `c31_near_grad_ne_zero`: near any point `(x₀, t₀)` where `∇ u ≠ 0`, a
nonnegative `C^{2,1}` solution of `u_t - Δ u = u^p + M |∇ u|^q` satisfies `u(·, t)` is `C^3`,
`u_t(·, t)` is `C^1`, and `t ↦ ∇ u(x, t)` is differentiable with `∂_t ∇ u = ∇(u_t)`,
via two-stage parabolic Duhamel bootstrap and whole-space uniqueness.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_02893

open Filter MeasureTheory Metric Set Topology
open InnerProductSpace Laplacian
open TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped BoundedContinuousFunction ContDiff Convolution Gradient InnerProductSpace Interval
open scoped Laplacian NNReal ENNReal

section SchauderBootstrap

private lemma half_pos_nnreal : (0 : ℝ≥0) < 1 / 2 := by rw [← NNReal.coe_pos]; norm_num
private lemma half_lt_one_nnreal : (1 / 2 : ℝ≥0) < 1 := by rw [← NNReal.coe_lt_coe]; norm_num
private lemma half_le_one_nnreal : (1 / 2 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num

private lemma holderSpace_of_memHolder {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0} (hα : 0 < α)
    (g : X → Y) (hmem : MemHolder α g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) :
    ∃ f : HolderSpace α X Y, ∀ x, f x = g x := by
  obtain ⟨C, hC⟩ := hmem
  let bcf : X →ᵇ Y := BoundedContinuousFunction.ofNormedAddCommGroup g (hC.continuous hα) B hB
  exact ⟨HolderSpace.ofBoundedContinuousFunction bcf (by simpa [bcf] using hC.memHolder),
    fun x ↦ by simp [HolderSpace.ofBoundedContinuousFunction_apply, bcf]⟩

private lemma spaceEHolderNorm_zero_le_two_mul {E Y : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup Y] {a b : ℝ} {v : slab (E := E) a b → Y} {M : ℝ≥0}
    (hv : ∀ p, ‖v p‖ ≤ M) : spaceEHolderNorm 0 v ≤ ((2 * M : ℝ≥0) : ℝ≥0∞) :=
  spaceEHolderNorm_le_iff.2 fun t x y ↦ by
    rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, edist_dist, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ((dist_le_norm_add_norm _ _).trans ?_)
    push_cast; linarith [hv (slabMk x t), hv (slabMk y t)]

private lemma timeEHolderNorm_zero_le_two_mul {E Y : Type*}
    [NormedAddCommGroup Y] {a b : ℝ} {v : slab (E := E) a b → Y} {M : ℝ≥0}
    (hv : ∀ p, ‖v p‖ ≤ M) : timeEHolderNorm 0 v ≤ ((2 * M : ℝ≥0) : ℝ≥0∞) :=
  timeEHolderNorm_le_iff.2 fun x t s ↦ by
    rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, edist_dist, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ((dist_le_norm_add_norm _ _).trans ?_)
    push_cast; linarith [hv (slabMk x t), hv (slabMk x s)]

private lemma memHolder_slab_of_hasFDerivAt {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T₀ : ℝ≥0} {v : E → ℝ → Y} {v' : E → ℝ → E →L[ℝ] Y} {vt : E → ℝ → Y}
    {M₀ M₁ Mₜ : ℝ≥0}
    (hv' : ∀ s ∈ Icc 0 (T₀ : ℝ), ∀ x, HasFDerivAt (v · s) (v' x s) x)
    (hvt : ∀ x, ∀ s ∈ Icc 0 (T₀ : ℝ), HasDerivWithinAt (v x) (vt x s) (Icc 0 (T₀ : ℝ)) s)
    (hb₀ : ∀ x, ∀ s ∈ Icc 0 (T₀ : ℝ), ‖v x s‖ ≤ M₀)
    (hb₁ : ∀ x, ∀ s ∈ Icc 0 (T₀ : ℝ), ‖v' x s‖ ≤ M₁)
    (hbₜ : ∀ x, ∀ s ∈ Icc 0 (T₀ : ℝ), ‖vt x s‖ ≤ Mₜ) :
    ∃ f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E) 0 T₀) Y,
      ∀ p : slab (E := E) 0 T₀, f p = v (p : ParabolicSpaceTime E).space (slabTime p) := by
  let g : slab (E := E) 0 T₀ → Y := fun p ↦ v (p : ParabolicSpaceTime E).space (slabTime p)
  have hD : ∀ p q : slab (E := E) 0 T₀, dist (g p) (g q) ≤ ((2 * M₀ : ℝ≥0) : ℝ) := fun p q ↦
    (dist_le_norm_add_norm _ _).trans <| by
      calc ‖g p‖ + ‖g q‖ ≤ (M₀ : ℝ) + M₀ :=
            add_le_add (hb₀ _ _ (slabTime p).2) (hb₀ _ _ (slabTime q).2)
        _ = ((2 * M₀ : ℝ≥0) : ℝ) := by push_cast; ring
  have he := eHolderNorm_le_of_spaceEHolderNorm_le_of_timeEHolderNorm_le
    (α := 1 / 2) (β₁ := 1) (β₂ := 1) (δ₁ := 1) (δ₂ := 1)
    (spaceEHolderNorm_one_le_of_hasFDerivAt (a := 0) (b := T₀) hv' hb₁)
    (timeEHolderNorm_one_le_of_hasDerivWithinAt (a := 0) (b := T₀) hvt hbₜ)
    hD half_le_one_nnreal (by rw [← NNReal.coe_le_coe]; push_cast; norm_num) one_pos one_pos
  exact holderSpace_of_memHolder half_pos_nnreal g
    (eHolderNorm_lt_top.1 (he.trans_lt ENNReal.coe_lt_top)) fun p ↦ hb₀ _ _ (slabTime p).2

private lemma memHolder_slab_fderiv {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T₀ : ℝ≥0} {v : E → ℝ → Y} {v' : E → ℝ → E →L[ℝ] Y}
    {v'' : E → ℝ → E →L[ℝ] E →L[ℝ] Y} {vt : E → ℝ → Y}
    {M₁ M₂ Mₜ : ℝ≥0}
    (hv' : ∀ s ∈ Icc 0 (T₀ : ℝ), ∀ x, HasFDerivAt (v · s) (v' x s) x)
    (hv'' : ∀ s ∈ Icc 0 (T₀ : ℝ), ∀ x, HasFDerivAt (v' · s) (v'' x s) x)
    (hvt : ∀ x, ∀ s ∈ Icc 0 (T₀ : ℝ), HasDerivWithinAt (v x) (vt x s) (Icc 0 (T₀ : ℝ)) s)
    (hb₁ : ∀ x, ∀ s ∈ Icc 0 (T₀ : ℝ), ‖v' x s‖ ≤ M₁)
    (hb₂ : ∀ x, ∀ s ∈ Icc 0 (T₀ : ℝ), ‖v'' x s‖ ≤ M₂)
    (hbₜ : ∀ x, ∀ s ∈ Icc 0 (T₀ : ℝ), ‖vt x s‖ ≤ Mₜ) :
    ∃ f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E) 0 T₀) (E →L[ℝ] Y),
      ∀ p : slab (E := E) 0 T₀, f p = v' (p : ParabolicSpaceTime E).space (slabTime p) := by
  let g : slab (E := E) 0 T₀ → (E →L[ℝ] Y) :=
    fun p ↦ v' (p : ParabolicSpaceTime E).space (slabTime p)
  have htm0 := timeEHolderNorm_le_timeEHolderNorm_add_spaceEHolderNorm 0 hv' hv'' hvt
  have htm : timeEHolderNorm (1 / 2 : ℝ≥0) g ≤ ((2 * M₂ + 2 * Mₜ : ℝ≥0) : ℝ≥0∞) := by
    rw [show ((1 + (0 : ℝ≥0)) / 2 : ℝ≥0) = 1 / 2 by rw [← NNReal.coe_inj]; push_cast; norm_num,
      show ((0 : ℝ≥0) / 2 : ℝ≥0) = 0 by rw [← NNReal.coe_inj]; push_cast; norm_num] at htm0
    exact htm0.trans (ENNReal.coe_add _ _ ▸ add_le_add
      (timeEHolderNorm_zero_le_two_mul fun p ↦ hb₂ _ _ (slabTime p).2)
      (spaceEHolderNorm_zero_le_two_mul fun p ↦ hbₜ _ _ (slabTime p).2))
  have hD : ∀ p q : slab (E := E) 0 T₀, dist (g p) (g q) ≤ ((2 * M₁ : ℝ≥0) : ℝ) := fun p q ↦
    (dist_le_norm_add_norm _ _).trans <| by
      calc ‖g p‖ + ‖g q‖ ≤ (M₁ : ℝ) + M₁ :=
            add_le_add (hb₁ _ _ (slabTime p).2) (hb₁ _ _ (slabTime q).2)
        _ = ((2 * M₁ : ℝ≥0) : ℝ) := by push_cast; ring
  have he := eHolderNorm_le_of_spaceEHolderNorm_le_of_timeEHolderNorm_le
    (α := 1 / 2) (β₁ := 1) (β₂ := 1 / 2) (δ₁ := 1) (δ₂ := 1)
    (spaceEHolderNorm_one_le_of_hasFDerivAt (a := 0) (b := T₀) hv'' hb₂) htm
    hD half_le_one_nnreal (by rw [← NNReal.coe_le_coe]; push_cast; norm_num) one_pos one_pos
  exact holderSpace_of_memHolder half_pos_nnreal g
    (eHolderNorm_lt_top.1 (he.trans_lt ENNReal.coe_lt_top)) fun p ↦ hb₁ _ _ (slabTime p).2

private lemma holderSpace_comp_lipschitz {X Y Z : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {α : ℝ≥0} (hα : 0 < α) {g : Y → Z} {K : ℝ≥0} {B : ℝ}
    (hg_lip : LipschitzWith K g) (hg_bd : ∀ y, ‖g y‖ ≤ B) (f : HolderSpace α X Y) :
    ∃ h : HolderSpace α X Z, ∀ x, h x = g (f x) :=
  holderSpace_of_memHolder hα (g ∘ f)
    ⟨K * nnHolderNorm α (f : X → Y), by simpa using (holderWith_one.2 hg_lip).comp f.holderWith⟩
    fun x ↦ hg_bd (f x)

private lemma holderSpace_slab_time_of_contDiff {E : Type*} [NormedAddCommGroup E]
    {T₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcpt : HasCompactSupport φ) :
    ∃ f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E) 0 T₀) ℝ,
      ∀ p : slab (E := E) 0 T₀, f p = φ (slabTime p) := by
  obtain ⟨L, hHw, hbd⟩ := hφ.exists_holderWith_and_norm_le_of_hasCompactSupport hcpt le_rfl
  let g : slab (E := E) 0 T₀ → ℝ := fun p ↦ φ (slabTime p)
  have htm : timeEHolderNorm 1 g ≤ L := timeEHolderNorm_le_iff.2 fun x t s ↦ by
    simpa only [g, slabTime_slabMk, NNReal.coe_one, ENNReal.rpow_one, Subtype.edist_eq] using
      (holderWith_one.1 hHw) (t : ℝ) (s : ℝ)
  have hsp : spaceEHolderNorm 1 g ≤ 0 := spaceEHolderNorm_le_iff.2 fun t x y ↦ by simp [g]
  have hD : ∀ p q : slab (E := E) 0 T₀, dist (g p) (g q) ≤ ((2 * L : ℝ≥0) : ℝ) := fun p q ↦
    (dist_le_norm_add_norm _ _).trans <| by push_cast; linarith [hbd (slabTime p), hbd (slabTime q)]
  have he := eHolderNorm_le_of_spaceEHolderNorm_le_of_timeEHolderNorm_le
    (α := 1 / 2) (β₁ := 1) (β₂ := 1) (δ₁ := 1) (δ₂ := 1) hsp htm hD
    half_le_one_nnreal (by rw [← NNReal.coe_le_coe]; push_cast; norm_num) one_pos one_pos
  exact holderSpace_of_memHolder half_pos_nnreal g
    (eHolderNorm_lt_top.1 (he.trans_lt ENNReal.coe_lt_top)) fun p ↦ hbd _

private lemma holderSpace_slab_space_of_contDiff {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T₀ : ℝ≥0} {ψ : E → Y} (hψ : ContDiff ℝ 1 ψ) (hcpt : HasCompactSupport ψ) :
    ∃ f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E) 0 T₀) Y,
      ∀ p : slab (E := E) 0 T₀, f p = ψ (p : ParabolicSpaceTime E).space := by
  obtain ⟨C, hHw, hbd⟩ :=
    hψ.exists_holderWith_and_norm_le_of_hasCompactSupport hcpt half_le_one_nnreal
  obtain ⟨f₀, hf₀⟩ := holderSpace_of_memHolder half_pos_nnreal ψ ⟨C, hHw⟩ hbd
  exact ⟨HolderSpace.compSlabSpaceL f₀, fun p ↦ by simp [HolderSpace.compSlabSpaceL_apply, hf₀]⟩

private lemma fderiv_heatDuhamelPotentialL_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α T₀ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) (hT₀ : (0 : ℝ) < T₀)
    (FH : HolderSpace α (slab (E := E) 0 T₀) ℝ)
    (GH : HolderSpace α (slab (E := E) 0 T₀) (E →L[ℝ] ℝ))
    (hFG : ∀ (t : Icc (0 : ℝ) T₀) (x : E),
      HasFDerivAt (fun y ↦ FH (slabMk y t)) (GH (slabMk x t)) x) :
    spatialFDerivL (heatDuhamelPotentialL hα₀ hα₁ hT₀ FH) =
      valueL (heatDuhamelPotentialL hα₀ hα₁ hT₀ GH) := by
  ext p : 1
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  rw [spatialFDerivL_heatDuhamelPotentialL, valueL_apply, heatDuhamelPotentialL_apply,
    space_slabMk, time_slabMk]
  rcases t.2.1.eq_or_lt with h0 | ht
  · simp [← h0]
  let f : ℝ → E → ℝ := fun s y ↦ timeExtension T₀.coe_nonneg FH y s
  let g : ℝ → E → (E →L[ℝ] ℝ) := fun s y ↦ timeExtension T₀.coe_nonneg GH y s
  have hf_sm : StronglyMeasurable (Function.uncurry f) :=
    (continuous_timeExtension T₀.coe_nonneg FH.continuous).stronglyMeasurable
  have hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 (t : ℝ)), ∀ᵐ y, ‖f s y‖ ≤ ‖FH‖ :=
    ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ norm_timeExtension_holderSpace_le T₀.coe_nonneg FH s y
  let curryCLM : (E [×1]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hcur : ∀ L : E [×1]→L[ℝ] ℝ, curryCLM L = fun v ↦ L (fun _ ↦ v) := fun _ ↦ rfl
  have hcomm : fderiv ℝ (heatDuhamelPotential f t) x =
      ∫ s in 0..(t : ℝ), curryCLM (iteratedFDeriv ℝ 1 (heatKernel ((t : ℝ) - s) ⋆ f s) x) := by
    have h0 : fderiv ℝ (heatDuhamelPotential f t) x =
        curryCLM (iteratedFDeriv ℝ 1 (heatDuhamelPotential f t) x) := by ext v; simp [hcur]
    rw [h0, congrFun (iteratedFDeriv_heatDuhamelPotential hf_sm hfM ht le_rfl) x,
      ← curryCLM.intervalIntegral_comp_comm
        (intervalIntegrable_iteratedFDeriv_heatKernel_convolution hf_sm hfM ht le_rfl x)]
  rw [hcomm, heatDuhamelPotential_def]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le ht.le, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hts : 0 < (t : ℝ) - s := sub_pos.2 hs.2
  let s₀ : Icc (0 : ℝ) T₀ := projIcc 0 (T₀ : ℝ) T₀.coe_nonneg s
  have hgs_cont : Continuous (g s) := by
    have heq : g s = fun y ↦ GH (slabMk y s₀) := funext fun y ↦ by simp [g, timeExtension_def, s₀]
    rw [heq]
    have hc : Continuous (fun y : E ↦ slabMk y s₀) := by fun_prop
    exact Metric.continuous_iff.2 (Metric.continuous_iff.1 (GH.continuous.comp hc))
  have hfs_deriv : ∀ y, HasFDerivAt (f s) (g s y) y := fun y ↦ by
    simpa only [f, g, timeExtension_def] using hFG s₀ y
  have hcf := (hasFDerivAt_heatCauchyPotential hfs_deriv hgs_cont
    (fun y ↦ norm_timeExtension_holderSpace_le T₀.coe_nonneg GH s y) ((t : ℝ) - s) x).fderiv
  rw [heatCauchyPotential_eq_convolution_fun (f s) hts,
    heatCauchyPotential_eq_convolution (g s) hts x] at hcf
  rw [show curryCLM (iteratedFDeriv ℝ 1 (heatKernel ((t : ℝ) - s) ⋆ f s) x) =
    fderiv ℝ (heatKernel ((t : ℝ) - s) ⋆ f s) x from by ext v; simp [hcur], hcf]

private lemma parabolicHeatUniqueness {N : ℕ} {α T₀ : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hT₀ : (0 : ℝ) < T₀)
    (F : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin N)) 0 T₀) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 (T₀ : ℝ) ×ˢ univ))
    (hu_bdd : ∃ C : ℝ, ∀ t ∈ Icc 0 (T₀ : ℝ), ∀ x, |u t x| ≤ C)
    (hu_cd : ∀ t ∈ Ioo 0 (T₀ : ℝ), ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hu_diff : ∀ t ∈ Ioo 0 (T₀ : ℝ), ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hu_eq : ∀ (t : ℝ) (ht : t ∈ Ioo 0 (T₀ : ℝ)) (x : EuclideanSpace ℝ (Fin N)),
      deriv (fun s ↦ u s x) t - Δ (u t) x = F (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩))
    (hu_init : ∀ x, u 0 x = 0) :
    ∀ (t : Icc 0 (T₀ : ℝ)) (x : EuclideanSpace ℝ (Fin N)),
      u t x = heatDuhamelPotentialL hα₀ hα₁ hT₀ F (slabMk x t) := by
  let W := heatDuhamelPotentialL hα₀ hα₁ hT₀ F
  let v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s y ↦ timeExtension T₀.coe_nonneg W y s
  obtain ⟨Cu, hCu⟩ := hu_bdd
  have hbdd : Bornology.IsBounded (Function.uncurry (u - v) '' (Icc 0 (T₀ : ℝ) ×ˢ univ)) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Cu + ‖valueL W‖, ?_⟩
    rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
    have hv_bd : |v t x| ≤ ‖valueL W‖ := by
      simpa only [v, timeExtension_def, Real.norm_eq_abs, valueL_apply] using
        (valueL W).norm_coe_le_norm (slabMk x (projIcc 0 (T₀ : ℝ) T₀.coe_nonneg t))
    simpa [Real.norm_eq_abs] using (abs_sub _ _).trans (add_le_add (hCu t ht x) hv_bd)
  have hv_slice : ∀ (t : ℝ) (ht : t ∈ Icc 0 (T₀ : ℝ)) (x : EuclideanSpace ℝ (Fin N)),
      v t x = W (slabMk x ⟨t, ht⟩) := fun t ht x ↦ by
    simp only [v, timeExtension_def, projIcc_of_mem T₀.coe_nonneg ht]
  have hΔ_eq : ∀ (g : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)),
      (∑ i : Fin N, ∑ j : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) i j *
        fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      Δ g x := fun g x ↦ by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
      (EuclideanSpace.basisFun (Fin N) ℝ)]
    simp [Matrix.one_apply, _root_.iteratedFDeriv_two_apply]
  have hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 (T₀ : ℝ) ×ˢ univ) :=
    (continuous_timeExtension T₀.coe_nonneg (valueL W).continuous).continuousOn
  have heq :=
    TauCeti.PDE.eqOn_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_eq_of_eqOn_initial
    (a := fun _ _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ))
    (b := fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin N))) (c := fun _ _ ↦ (0 : ℝ))
    (Lam := (N : ℝ)) (β := 0) (γ := 0)
    (fun _ _ _ ξ ↦ by
      simp only [Matrix.toQuadraticForm'_apply]
      exact Finset.sum_nonneg fun i _ ↦ by simp [mul_self_nonneg])
    (fun _ _ x ↦ by
      have htr : (1 : Matrix (Fin N) (Fin N) ℝ).trace = (N : ℝ) := by simp [Matrix.trace]
      rw [htr]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [sq_nonneg ‖x‖]))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ le_rfl) hu_cont hv_cont hbdd
    (fun _ ht x ↦ hu_cd _ ht x)
    (fun t ht x ↦ by
      rw [show v t = fun y ↦ W (slabMk y ⟨t, Ioo_subset_Icc_self ht⟩) from
        funext (hv_slice t (Ioo_subset_Icc_self ht))]
      exact (W.contDiff_spatialSlice ⟨t, Ioo_subset_Icc_self ht⟩).contDiffAt)
    (fun _ ht x ↦ hu_diff _ ht x)
    (fun t ht x ↦ ((W.hasTimeDerivWithinAt x ⟨t, Ioo_subset_Icc_self ht⟩).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).differentiableAt)
    (fun t ht x ↦ by
      have hW := timeDerivL_heatDuhamelPotentialL_eq_laplacian_add
        (hα₀ := hα₀) (hα₁ := hα₁) (hT := hT₀) F (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩)
      simp only [space_slabMk, slabTime_slabMk] at hW
      simp only [hΔ_eq, map_zero, zero_mul, add_zero]
      rw [hu_eq t ht x, W.deriv_eq x ⟨t, Ioo_subset_Icc_self ht⟩ ht,
        show v t = fun y ↦ W (slabMk y ⟨t, Ioo_subset_Icc_self ht⟩) from
          funext (hv_slice t (Ioo_subset_Icc_self ht))]
      change F (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) =
        timeDerivL W (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) -
          Δ (fun y ↦ W (slabMk y ⟨t, Ioo_subset_Icc_self ht⟩)) x
      dsimp only [W]; linarith [hW])
    (fun x _ ↦ by
      rw [hu_init x, hv_slice 0 (left_mem_Icc.2 T₀.coe_nonneg) x]; dsimp only [W]; simp)
  exact fun t x ↦ by
    simpa only [Function.uncurry_apply_pair, hv_slice (t : ℝ) t.2 x] using
      heq (show ((t : ℝ), x) ∈ Icc 0 (T₀ : ℝ) ×ˢ univ from ⟨t.2, mem_univ x⟩)

private lemma exists_smooth_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hcpt : HasCompactSupport f) :
    ∃ B L : ℝ≥0, (∀ x, ‖f x‖ ≤ B) ∧ LipschitzWith B f ∧
      (∀ x, ‖fderiv ℝ f x‖ ≤ L) ∧ LipschitzWith L (fderiv ℝ f) := by
  have hf'_cd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  obtain ⟨M₀, hM₀⟩ := hf.continuous.bounded_above_of_compact_support hcpt
  obtain ⟨M₁, hM₁⟩ := hf'_cd.continuous.bounded_above_of_compact_support (hcpt.fderiv ℝ)
  obtain ⟨M₂, hM₂⟩ := (hf'_cd.fderiv_right (m := ∞)
    (by simp)).continuous.bounded_above_of_compact_support ((hcpt.fderiv ℝ).fderiv ℝ)
  let B : ℝ≥0 := (max M₀ M₁).toNNReal
  let L : ℝ≥0 := (max M₁ M₂).toNNReal
  exact ⟨B, L,
    fun x ↦ (hM₀ x).trans ((le_max_left M₀ M₁).trans (Real.le_coe_toNNReal _)),
    lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable (by simp)) (fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hM₁ x).trans ((le_max_right M₀ M₁).trans (Real.le_coe_toNNReal _))),
    fun x ↦ (hM₁ x).trans ((le_max_left M₁ M₂).trans (Real.le_coe_toNNReal _)),
    lipschitzWith_of_nnNorm_fderiv_le (hf'_cd.differentiable (by simp)) (fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hM₂ x).trans ((le_max_right M₁ M₂).trans (Real.le_coe_toNNReal _)))⟩

private lemma exists_smooth_rpow_cutoff {c_u C_u : ℝ} (hc : 0 < c_u) (_hcC : c_u ≤ C_u) (p : ℝ) :
    ∃ (Φ : ℝ → ℝ) (B L : ℝ≥0),
      ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ (∀ s, ‖Φ s‖ ≤ B) ∧ LipschitzWith B Φ ∧
      (∀ s, ‖deriv Φ s‖ ≤ L) ∧ LipschitzWith L (deriv Φ) ∧
      (∀ s ∈ Icc c_u C_u, Φ s = s ^ p ∧ deriv Φ s = p * s ^ (p - 1)) := by
  obtain ⟨φ, hφ_cd, _, hφ_int, hφ_cpt, hφ_sup⟩ :=
    isCompact_Icc.exists_contDiff_cutoff (K := Icc c_u C_u) isOpen_Ioi
      fun _ hs ↦ hc.trans_le hs.1
  let Φ : ℝ → ℝ := fun s ↦ φ s * s ^ p
  have hpow_cd : ContDiffOn ℝ ∞ (fun s : ℝ ↦ s ^ p) (Ioi 0) := fun s hs ↦
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hs)).contDiffWithinAt
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    hpow_cd.contDiff_smul_of_tsupport_subset isOpen_Ioi hφ_cd.contDiffOn hφ_sup
  obtain ⟨B, L, hB, hBlip, hL, hLlip⟩ := exists_smooth_bounds hΦ_cd hφ_cpt.mul_right
  have hderiv : ∀ s, deriv Φ s = fderiv ℝ Φ s 1 := fun s ↦
    (hΦ_cd.differentiable (by simp) s).hasFDerivAt.hasDerivAt.deriv
  refine ⟨Φ, B, L, hΦ_cd, hφ_cpt.mul_right, hB, hBlip,
    fun s ↦ by
      rw [hderiv]
      exact ((fderiv ℝ Φ s).le_opNorm 1).trans (by simpa using hL s),
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [hderiv, hderiv, Real.dist_eq]
      calc ‖(fderiv ℝ Φ a - fderiv ℝ Φ b) 1‖
          ≤ ‖fderiv ℝ Φ a - fderiv ℝ Φ b‖ * ‖(1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ L * dist a b := by simpa [dist_eq_norm] using hLlip.dist_le_mul a b,
    fun s hs ↦ ?_⟩
  have hnhds : φ =ᶠ[𝓝 s] 1 :=
    eventually_of_mem (isOpen_interior.mem_nhds (hφ_int hs)) fun y hy ↦ interior_subset hy
  have hΦ_eq : Φ =ᶠ[𝓝 s] fun y ↦ y ^ p := hnhds.mono fun y hy ↦ by simp [Φ, hy]
  exact ⟨hΦ_eq.eq_of_nhds,
    hΦ_eq.deriv_eq ▸ (Real.hasDerivAt_rpow_const (Or.inl (hc.trans_le hs.1).ne')).deriv⟩

private lemma exists_smooth_norm_rpow_cutoff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {c_g C_g : ℝ} (hc : 0 < c_g) (hcC : c_g ≤ C_g) (q : ℝ) :
    ∃ (Ψ : (E →L[ℝ] ℝ) → ℝ) (B L : ℝ≥0),
      ContDiff ℝ ∞ Ψ ∧ (∀ v, ‖Ψ v‖ ≤ B) ∧ LipschitzWith B Ψ ∧
      (∀ v, ‖fderiv ℝ Ψ v‖ ≤ L) ∧ LipschitzWith L (fderiv ℝ Ψ) ∧
      (∀ v, c_g ≤ ‖v‖ → ‖v‖ ≤ C_g →
        Ψ v = ‖v‖ ^ q ∧ fderiv ℝ Ψ v = fderiv ℝ (fun w : E →L[ℝ] ℝ ↦ ‖w‖ ^ q) v) := by
  obtain ⟨ψ, _, _, hψ_cd, hψ_cpt, _, _, _, _, hψ_eq⟩ :=
    exists_smooth_rpow_cutoff (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hcC 2) (q / 2)
  let R : (E →L[ℝ] ℝ) ≃ₗᵢ[ℝ] E := (InnerProductSpace.toDual ℝ E).symm
  let nsq : (E →L[ℝ] ℝ) → ℝ := fun v ↦ ‖R v‖ ^ 2
  have hnsq_cd : ContDiff ℝ ∞ nsq := (contDiff_norm_sq ℝ).comp R.toContinuousLinearMap.contDiff
  let Ψ : (E →L[ℝ] ℝ) → ℝ := fun v ↦ ψ (nsq v)
  have hΨ_cd : ContDiff ℝ ∞ Ψ := hψ_cd.comp hnsq_cd
  obtain ⟨R₀, hR₀_pos, hR₀⟩ : ∃ R₀ > 0, ∀ t : ℝ, R₀ ≤ |t| → ψ t = 0 := by
    obtain ⟨M, hM⟩ := hψ_cpt.isCompact.isBounded.subset_closedBall 0
    refine ⟨max M 0 + 1, by positivity, fun t ht ↦ ?_⟩
    by_contra ht0
    have hmem := hM (subset_tsupport _ (Function.mem_support.2 ht0))
    simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith [le_max_left M 0]
  have hΨ_cpt : HasCompactSupport Ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E →L[ℝ] ℝ) √R₀)
      fun v hv ↦ by
        simp only [mem_closedBall, dist_zero_right]; by_contra! hgt
        exact hv (hR₀ (nsq v) (by
          rw [abs_of_nonneg (sq_nonneg _), ← Real.sq_sqrt hR₀_pos.le]
          exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hgt.le 2).trans_eq
            (by simp [nsq, R.norm_map])))
  obtain ⟨B, L, hB, hBlip, hL, hLlip⟩ := exists_smooth_bounds hΨ_cd hΨ_cpt
  refine ⟨Ψ, B, L, hΨ_cd, hB, hBlip, hL, hLlip, fun v hv₁ hv₂ ↦ ?_⟩
  have hmem : nsq v ∈ Icc (c_g ^ 2) (C_g ^ 2) := by
    simp only [nsq, R.norm_map, mem_Icc]
    exact ⟨pow_le_pow_left₀ hc.le hv₁ 2, pow_le_pow_left₀ (hc.le.trans hv₁) hv₂ 2⟩
  have hev : (fun w : E →L[ℝ] ℝ ↦ (nsq w) ^ (q / 2)) =ᶠ[𝓝 v] fun w ↦ ‖w‖ ^ q :=
    Filter.Eventually.of_forall fun w ↦ by
      simp only [nsq, R.norm_map, ← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg w)]
      congr 1; ring
  have h_chain_Ψ : HasFDerivAt Ψ (deriv ψ (nsq v) • fderiv ℝ nsq v) v :=
    (hψ_cd.differentiable (by simp) (nsq v)).hasDerivAt.comp_hasFDerivAt v
      (hnsq_cd.differentiable (by simp) v).hasFDerivAt
  have h_chain_rpow : HasFDerivAt (fun w : E →L[ℝ] ℝ ↦ (nsq w) ^ (q / 2))
      (((q / 2) * (nsq v) ^ (q / 2 - 1)) • fderiv ℝ nsq v) v :=
    (Real.hasDerivAt_rpow_const (p := q / 2) (Or.inl (by
      simp only [nsq, R.norm_map, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff]
      exact (hc.trans_le hv₁).ne'))).comp_hasFDerivAt v
        (hnsq_cd.differentiable (by simp) v).hasFDerivAt
  exact ⟨by dsimp only [Ψ]; rw [(hψ_eq _ hmem).1, hev.eq_of_nhds],
    by rw [h_chain_Ψ.fderiv, (hψ_eq _ hmem).2, ← h_chain_rpow.fderiv, hev.fderiv_eq]⟩

private abbrev hsMul {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (f g : HolderSpace α X ℝ) : HolderSpace α X ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ f g

private abbrev hsSmul {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (f : HolderSpace α X ℝ) (g : HolderSpace α X F) : HolderSpace α X F :=
  (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ f g

private abbrev hsApply {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (f : HolderSpace α X (E →L[ℝ] ℝ)) (v : HolderSpace α X E) : HolderSpace α X ℝ :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).compHolder₂ f v

private abbrev hsCompL {X E B C : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {α : ℝ≥0} (f : HolderSpace α X (B →L[ℝ] C)) (g : HolderSpace α X (E →L[ℝ] B)) :
    HolderSpace α X (E →L[ℝ] C) :=
  (ContinuousLinearMap.compL ℝ E B C).compHolder₂ f g

private lemma fderiv_laplacian_eq_laplacian_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {g : E → ℝ} {x : E}
    (hg : ContDiffAt ℝ 3 g x) (v : E) :
    fderiv ℝ (Δ g) x v = Δ (fun y ↦ fderiv ℝ g y v) x := by
  set b := stdOrthonormalBasis ℝ E
  have hD2 : ContDiffAt ℝ 2 (fderiv ℝ g) x := hg.fderiv_right (m := 2) (by norm_num)
  have hD2_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ g)) x :=
    (hD2.hasFDerivAt_fderiv le_rfl).differentiableAt
  have hΔ_eq : Δ g = fun y ↦ ∑ i, fderiv ℝ (fderiv ℝ g) y (b i) (b i) := by
    ext y; rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
    simp [_root_.iteratedFDeriv_two_apply]
  have hsum : HasFDerivAt (fun y ↦ ∑ i, fderiv ℝ (fderiv ℝ g) y (b i) (b i))
      (∑ i, (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ g) y (b i) (b i)) x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((hD2_diff.clm_apply (differentiableAt_const _)).clm_apply
        (differentiableAt_const _)).hasFDerivAt
  rw [hΔ_eq, hsum.fderiv, sum_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [_root_.iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fderiv_fderiv_fderiv_apply hg v (b i) (b i),
    fderiv_fderiv_fderiv_apply_comm hg (by simp) (b i) (b i) v]
  let app_bi : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (b i)
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ g) y (b i) (b i)) x v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x v (b i) (b i) :=
    congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
      (app_bi.hasFDerivAt.comp x (hD2.hasFDerivAt_fderiv_apply le_rfl (b i))).fderiv
  have h2 : fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x v (b i) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x (b i) v :=
    (congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ ↦ L v)
      (hD2.hasFDerivAt_fderiv_apply le_rfl (b i)).fderiv).symm.trans
      ((fderiv_fderiv_apply_comm hD2 (by simp) (b i) v).trans
        (congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ ↦ L (b i))
          (hD2.hasFDerivAt_fderiv_apply le_rfl v).fderiv))
  rw [h1, h2]

private lemma laplacian_gradient_eq_gradient_laplacian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {g : E → ℝ} {x : E}
    (hg : ContDiffAt ℝ 3 g x) : Δ (gradient g) x = gradient (Δ g) x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  let ℓ : E →L[ℝ] ℝ := (innerSL ℝ (E := E)).flip v
  have hL := (hg.gradient_right (m := 2) (by norm_num)).laplacian_CLM_comp_left (l := ℓ)
  have hcomp : (ℓ ∘ gradient g) = fun y ↦ fderiv ℝ g y v := by
    ext y; rw [Function.comp_apply]; exact inner_gradient_left
  rw [Function.comp_apply, hcomp] at hL
  have hℓ : ℓ (Δ (gradient g) x) = ⟪Δ (gradient g) x, v⟫_ℝ := rfl
  rw [← hℓ, ← hL, ← fderiv_laplacian_eq_laplacian_fderiv hg v, inner_gradient_left]

private lemma contDiff_deriv_of_contDiff {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (deriv θ) := by
  rw [show deriv θ = fun s ↦ fderiv ℝ θ s 1 from
    funext fun s ↦ (hθ.differentiable (by simp) s).hasFDerivAt.hasDerivAt.deriv]
  exact (hθ.fderiv_right (by simp)).clm_apply contDiff_const

private lemma exists_cutoff_rhs {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T₀ : ℝ≥0} {M : ℝ}
    {θ : ℝ → ℝ} (hθ_cd : ContDiff ℝ ∞ θ) (hθ_cpt : HasCompactSupport θ)
    {χ : E → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    {Φ : ℝ → ℝ} {BΦ : ℝ≥0} (hΦ_lip : LipschitzWith BΦ Φ) (hΦ_bd : ∀ s, ‖Φ s‖ ≤ BΦ)
    {Ψ : (E →L[ℝ] ℝ) → ℝ} {BΨ : ℝ≥0} (hΨ_lip : LipschitzWith BΨ Ψ) (hΨ_bd : ∀ v, ‖Ψ v‖ ≤ BΨ)
    (w_H : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E) 0 T₀) ℝ)
    (Dw_H : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E) 0 T₀) (E →L[ℝ] ℝ)) :
    ∃ F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E) 0 T₀) ℝ,
      ∀ p : slab (E := E) 0 T₀,
        let y := (p : ParabolicSpaceTime E).space
        let s : ℝ := slabTime p
        F p = θ s * χ y * (Φ (w_H p) + M * Ψ (Dw_H p)) + deriv θ s * χ y * w_H p -
          θ s * (2 * Dw_H p (gradient χ y) + Δ χ y * w_H p) := by
  have hθ'_cd : ContDiff ℝ ∞ (deriv θ) := contDiff_deriv_of_contDiff hθ_cd
  obtain ⟨θ_H, hθ_H⟩ := holderSpace_slab_time_of_contDiff (E := E) (T₀ := T₀)
    (hθ_cd.of_le (by simp)) hθ_cpt
  obtain ⟨θ'_H, hθ'_H⟩ := holderSpace_slab_time_of_contDiff (E := E) (T₀ := T₀)
    (hθ'_cd.of_le (by simp)) hθ_cpt.deriv
  obtain ⟨χ_H, hχ_H⟩ := holderSpace_slab_space_of_contDiff (T₀ := T₀)
    (hχ_cd.of_le (by simp)) hχ_cpt
  obtain ⟨gχ_H, hgχ_H⟩ := holderSpace_slab_space_of_contDiff (T₀ := T₀)
    (hχ_cd.gradient_right (m := 1) (by simp)) hχ_cpt.gradient
  obtain ⟨Δχ_H, hΔχ_H⟩ := holderSpace_slab_space_of_contDiff (T₀ := T₀)
    (hχ_cd.laplacian (m := 1) (by simp)) hχ_cpt.laplacian
  obtain ⟨Φw_H, hΦw_H⟩ := holderSpace_comp_lipschitz half_pos_nnreal hΦ_lip hΦ_bd w_H
  obtain ⟨ΨDw_H, hΨDw_H⟩ := holderSpace_comp_lipschitz half_pos_nnreal hΨ_lip hΨ_bd Dw_H
  refine ⟨hsMul (hsMul θ_H χ_H) (Φw_H + M • ΨDw_H) + hsMul (hsMul θ'_H χ_H) w_H -
    hsMul θ_H ((2 : ℝ) • hsApply Dw_H gχ_H + hsMul Δχ_H w_H), fun p ↦ ?_⟩
  simp only [HolderSpace.sub_apply, HolderSpace.add_apply, HolderSpace.smul_apply,
    ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.id_apply, smul_eq_mul, hθ_H, hθ'_H, hχ_H, hgχ_H, hΔχ_H, hΦw_H, hΨDw_H]

private lemma exists_cutoff_rhs_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T₀ : ℝ≥0} {M : ℝ}
    {θ : ℝ → ℝ} (hθ_cd : ContDiff ℝ ∞ θ) (hθ_cpt : HasCompactSupport θ)
    {χ : E → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    {Φ : ℝ → ℝ} {BΦ LΦ : ℝ≥0} (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hΦ_lip : LipschitzWith BΦ Φ) (hΦ_bd : ∀ s, ‖Φ s‖ ≤ BΦ)
    (hΦ'_lip : LipschitzWith LΦ (deriv Φ)) (hΦ'_bd : ∀ s, ‖deriv Φ s‖ ≤ LΦ)
    {Ψ : (E →L[ℝ] ℝ) → ℝ} {BΨ LΨ : ℝ≥0} (hΨ_cd : ContDiff ℝ ∞ Ψ)
    (hΨ_lip : LipschitzWith BΨ Ψ) (hΨ_bd : ∀ v, ‖Ψ v‖ ≤ BΨ)
    (hΨ'_lip : LipschitzWith LΨ (fderiv ℝ Ψ)) (hΨ'_bd : ∀ v, ‖fderiv ℝ Ψ v‖ ≤ LΨ)
    (w_H : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E) 0 T₀) ℝ)
    (Dw_H : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E) 0 T₀) (E →L[ℝ] ℝ))
    (D2w_H : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E) 0 T₀) (E →L[ℝ] E →L[ℝ] ℝ))
    (hw_deriv : ∀ (t : Icc (0 : ℝ) T₀) (x : E),
      HasFDerivAt (fun y ↦ w_H (slabMk y t)) (Dw_H (slabMk x t)) x)
    (hDw_deriv : ∀ (t : Icc (0 : ℝ) T₀) (x : E),
      HasFDerivAt (fun y ↦ Dw_H (slabMk y t)) (D2w_H (slabMk x t)) x)
    (F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E) 0 T₀) ℝ)
    (hF : ∀ p : slab (E := E) 0 T₀,
      let y := (p : ParabolicSpaceTime E).space
      let s : ℝ := slabTime p
      F p = θ s * χ y * (Φ (w_H p) + M * Ψ (Dw_H p)) + deriv θ s * χ y * w_H p -
        θ s * (2 * Dw_H p (gradient χ y) + Δ χ y * w_H p)) :
    ∃ G : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E) 0 T₀) (E →L[ℝ] ℝ),
      ∀ (t : Icc (0 : ℝ) T₀) (x : E),
        HasFDerivAt (fun y ↦ F (slabMk y t)) (G (slabMk x t)) x := by
  have hθ'_cd : ContDiff ℝ ∞ (deriv θ) := contDiff_deriv_of_contDiff hθ_cd
  obtain ⟨θ_H, hθ_H⟩ := holderSpace_slab_time_of_contDiff (E := E) (T₀ := T₀)
    (hθ_cd.of_le (by simp)) hθ_cpt
  obtain ⟨θ'_H, hθ'_H⟩ := holderSpace_slab_time_of_contDiff (E := E) (T₀ := T₀)
    (hθ'_cd.of_le (by simp)) hθ_cpt.deriv
  obtain ⟨χ_H, hχ_H⟩ := holderSpace_slab_space_of_contDiff (T₀ := T₀)
    (hχ_cd.of_le (by simp)) hχ_cpt
  obtain ⟨Dχ_H, hDχ_H⟩ := holderSpace_slab_space_of_contDiff (T₀ := T₀)
    (hχ_cd.fderiv_right (m := 1) (by simp)) (hχ_cpt.fderiv ℝ)
  obtain ⟨gχ_H, hgχ_H⟩ := holderSpace_slab_space_of_contDiff (T₀ := T₀)
    (hχ_cd.gradient_right (m := 1) (by simp)) hχ_cpt.gradient
  obtain ⟨Dgχ_H, hDgχ_H⟩ := holderSpace_slab_space_of_contDiff (T₀ := T₀)
    ((hχ_cd.gradient_right (m := 2) (by simp)).fderiv_right (m := 1) (by norm_num))
    (hχ_cpt.gradient.fderiv ℝ)
  obtain ⟨Δχ_H, hΔχ_H⟩ := holderSpace_slab_space_of_contDiff (T₀ := T₀)
    (hχ_cd.laplacian (m := 1) (by simp)) hχ_cpt.laplacian
  obtain ⟨DΔχ_H, hDΔχ_H⟩ := holderSpace_slab_space_of_contDiff (T₀ := T₀)
    ((hχ_cd.laplacian (m := 2) (by simp)).fderiv_right (m := 1) (by norm_num))
    (hχ_cpt.laplacian.fderiv ℝ)
  obtain ⟨Φw_H, hΦw_H⟩ := holderSpace_comp_lipschitz half_pos_nnreal hΦ_lip hΦ_bd w_H
  obtain ⟨Φ'w_H, hΦ'w_H⟩ := holderSpace_comp_lipschitz half_pos_nnreal hΦ'_lip hΦ'_bd w_H
  obtain ⟨ΨDw_H, hΨDw_H⟩ := holderSpace_comp_lipschitz half_pos_nnreal hΨ_lip hΨ_bd Dw_H
  obtain ⟨DΨDw_H, hDΨDw_H⟩ := holderSpace_comp_lipschitz half_pos_nnreal hΨ'_lip hΨ'_bd Dw_H
  let ev : E →L[ℝ] ((E →L[ℝ] ℝ) →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).flip
  let G : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E) 0 T₀) (E →L[ℝ] ℝ) :=
    hsSmul θ_H (hsSmul (Φw_H + M • ΨDw_H) Dχ_H +
      hsSmul χ_H (hsSmul Φ'w_H Dw_H + M • hsCompL DΨDw_H D2w_H)) +
    hsSmul θ'_H (hsSmul w_H Dχ_H + hsSmul χ_H Dw_H) -
    hsSmul θ_H ((2 : ℝ) • (hsCompL Dw_H Dgχ_H + hsCompL (HolderSpace.compLeftL ev gχ_H) D2w_H) +
      (hsSmul w_H DΔχ_H + hsSmul Δχ_H Dw_H))
  refine ⟨G, fun t x ↦ ?_⟩
  rw [show (fun y ↦ F (slabMk y t)) = fun y ↦
      θ t * (χ y * (Φ (w_H (slabMk y t)) + M * Ψ (Dw_H (slabMk y t)))) +
        deriv θ t * (χ y * w_H (slabMk y t)) -
        θ t * (2 * Dw_H (slabMk y t) (gradient χ y) + Δ χ y * w_H (slabMk y t)) from
    funext fun y ↦ by simpa [mul_assoc] using hF (slabMk y t)]
  have hw := hw_deriv t x; have hDw := hDw_deriv t x
  have hχ := (hχ_cd.differentiable (by simp) x).hasFDerivAt
  have hgχ := ((hχ_cd.gradient_right (m := 1) (by simp)).differentiable one_ne_zero x).hasFDerivAt
  have hΔχ := ((hχ_cd.laplacian (m := 1) (by simp)).differentiable one_ne_zero x).hasFDerivAt
  have hΦ := (hΦ_cd.differentiable (by simp) (w_H (slabMk x t))).hasDerivAt.comp_hasFDerivAt x hw
  have hΨ := (hΨ_cd.differentiable (by simp) (Dw_H (slabMk x t))).hasFDerivAt.comp x hDw
  have happ : HasFDerivAt (fun y ↦ Dw_H (slabMk y t) (gradient χ y))
      ((Dw_H (slabMk x t)).comp (fderiv ℝ (gradient χ) x) +
        (ev (gradient χ x)).comp (D2w_H (slabMk x t))) x :=
    (hDw.clm_apply hgχ).congr_fderiv (by ext u; simp [ev])
  refine ((((hχ.fun_mul (hΦ.add (hΨ.const_mul M))).const_mul (θ t)).add
    ((hχ.fun_mul hw).const_mul (deriv θ t))).sub
    (((happ.const_mul 2).add (hΔχ.fun_mul hw)).const_mul (θ t))).congr_fderiv ?_
  ext u
  simp only [G, ev, HolderSpace.sub_apply, HolderSpace.add_apply, HolderSpace.smul_apply,
    HolderSpace.compLeftL_apply, ContinuousLinearMap.compHolder₂_apply,
    ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.compL_apply, hθ_H, hθ'_H, hχ_H, hDχ_H,
    hgχ_H, hDgχ_H, hΔχ_H, hDΔχ_H, hΦw_H, hΦ'w_H, hΨDw_H, hDΨDw_H, space_slabMk, slabTime_slabMk,
    _root_.sub_apply, _root_.add_apply, _root_.smul_apply, Pi.add_apply, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul]
  ring

private lemma cutoff_heat_eq_duhamel {N : ℕ} {T₀ : ℝ≥0} (hT₀ : (0 : ℝ) < T₀)
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin N)} {r₁ a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hb₁ : b₁ < T₀)
    {θ : ℝ → ℝ} (hθ_cd : ContDiff ℝ ∞ θ) (hθ_cpt : HasCompactSupport θ)
    (hθ_sup : tsupport θ ⊆ Ioo a₁ b₁)
    {χ : EuclideanSpace ℝ (Fin N) → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_sup : tsupport χ ⊆ ball x₀ r₁)
    {Φ : ℝ → ℝ} {Ψ : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) → ℝ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hw_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ w p.2 p.1)
      (Icc 0 (T₀ : ℝ) ×ˢ univ))
    (hw_bdd : ∃ C : ℝ, ∀ s ∈ Icc 0 (T₀ : ℝ), ∀ y, |w y s| ≤ C)
    (hw_cd : ∀ s ∈ Ioo 0 (T₀ : ℝ), ∀ y, ContDiffAt ℝ 2 (fun z ↦ w z s) y)
    (hw_diff : ∀ s ∈ Ioo 0 (T₀ : ℝ), ∀ y, DifferentiableAt ℝ (w y) s)
    (hw_pde : ∀ y ∈ ball x₀ r₁, ∀ s ∈ Ioo a₁ b₁, y ∈ tsupport χ → s ∈ tsupport θ →
      deriv (w y) s - Δ (fun z ↦ w z s) y = Φ (w y s) + M * Ψ (fderiv ℝ (fun z ↦ w z s) y))
    (F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin N)) 0 T₀) ℝ)
    (hF : ∀ p : slab (E := EuclideanSpace ℝ (Fin N)) 0 T₀,
      let y := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin N))).space
      let s : ℝ := slabTime p
      F p = θ s * χ y * (Φ (w y s) + M * Ψ (fderiv ℝ (fun z ↦ w z s) y)) +
        deriv θ s * χ y * w y s -
        θ s * (2 * fderiv ℝ (fun z ↦ w z s) y (gradient χ y) + Δ χ y * w y s)) :
    ∀ (t : Icc (0 : ℝ) T₀) (y : EuclideanSpace ℝ (Fin N)),
      θ t * (χ y * w y t) =
        heatDuhamelPotentialL half_pos_nnreal half_lt_one_nnreal hT₀ F (slabMk y t) := by
  let U : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s y ↦ θ s * (χ y * w y s)
  have hθ_sup' : tsupport θ ⊆ Ioo 0 (T₀ : ℝ) := hθ_sup.trans (Ioo_subset_Ioo ha₁.le hb₁.le)
  obtain ⟨Cw, hCw⟩ := hw_bdd
  obtain ⟨Bθ, hBθ⟩ := hθ_cd.continuous.bounded_above_of_compact_support hθ_cpt
  obtain ⟨Bχ, hBχ⟩ := hχ_cd.continuous.bounded_above_of_compact_support hχ_cpt
  refine parabolicHeatUniqueness half_pos_nnreal half_lt_one_nnreal hT₀ F U
    ((hθ_cd.continuous.comp continuous_fst).continuousOn.mul
      ((hχ_cd.continuous.comp continuous_snd).continuousOn.mul hw_cont))
    ⟨Bθ * (Bχ * Cw), fun s hs y ↦ by
      simpa only [U, Real.norm_eq_abs, abs_mul] using mul_le_mul (hBθ s)
        (mul_le_mul (hBχ y) (hCw s hs y) (abs_nonneg _)
          ((abs_nonneg (χ x₀)).trans (hBχ x₀))) (by positivity)
        ((abs_nonneg (θ 0)).trans (hBθ 0))⟩
    (fun s hs y ↦ contDiffAt_const.mul ((hχ_cd.contDiffAt.of_le (by simp)).mul (hw_cd s hs y)))
    (fun s hs y ↦ ((hθ_cd.differentiable (by simp) s).mul
      ((hw_diff s hs y).const_mul (χ y))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp [U, mul_comm (χ y)]))
    (fun s hs y ↦ ?_)
    (fun y ↦ by
      simp [U, image_eq_zero_of_notMem_tsupport (fun h ↦ absurd (hθ_sup' h) (by simp) :
        (0 : ℝ) ∉ tsupport θ)])
  have hF_eval := hF (slabMk y ⟨s, Ioo_subset_Icc_self hs⟩)
  simp only [space_slabMk, slabTime_slabMk] at hF_eval; rw [hF_eval]
  by_cases hs_supp : s ∈ tsupport θ
  · by_cases hy_supp : y ∈ tsupport χ
    · have hdt : deriv (fun τ ↦ U τ y) s =
          deriv θ s * (χ y * w y s) + θ s * (χ y * deriv (w y) s) :=
        (((hθ_cd.differentiable (by simp) s).hasDerivAt).mul
          ((hw_diff s hs y).hasDerivAt.const_mul (χ y))).deriv
      have hΔ : Δ (U s) y = θ s * (χ y * Δ (fun z ↦ w z s) y +
          2 * fderiv ℝ (fun z ↦ w z s) y (gradient χ y) + Δ χ y * w y s) := by
        have h1 := (contDiffAt_const (c := θ s)).laplacian_fun_mul
          ((hχ_cd.contDiffAt.of_le (by simp)).mul (hw_cd s hs y))
        have hmul := (hχ_cd.contDiffAt.of_le (by simp)).laplacian_fun_mul (hw_cd s hs y)
        change Δ (U s) y = _ at h1
        rw [h1, show Δ (fun _ : EuclideanSpace ℝ (Fin N) ↦ θ s) y = 0 by simp [laplacian_eq_traceL],
          show gradient (fun _ : EuclideanSpace ℝ (Fin N) ↦ θ s) y = 0 by simp [gradient],
          inner_zero_left, mul_zero, mul_zero, add_zero, add_zero, hmul,
          real_inner_comm, inner_gradient_left]
        ring
      rw [hdt, hΔ]
      linear_combination (θ s * χ y) *
        hw_pde y (hχ_sup hy_supp) s (hθ_sup hs_supp) hy_supp hs_supp
    · have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy_supp
      have hgχ0 : gradient χ y = 0 := gradient_of_notMem_tsupport hy_supp
      have hΔχ0 : Δ χ y = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hy_supp (tsupport_laplacian_subset χ h)
      have hUs0 : U s =ᶠ[𝓝 y] fun _ ↦ 0 :=
        (notMem_tsupport_iff_eventuallyEq.1 hy_supp).mono fun z hz ↦ by simp [U, hz]
      rw [show (fun τ ↦ U τ y) = fun _ ↦ 0 from funext fun τ ↦ by simp [U, hχ0], deriv_const,
        (laplacian_congr_nhds hUs0).eq_of_nhds, hχ0, hgχ0, hΔχ0]
      simp [laplacian_eq_traceL]
  · have hθ0 : θ s = 0 := image_eq_zero_of_notMem_tsupport hs_supp
    have hθ'0 : deriv θ s = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hs_supp (tsupport_deriv_subset h)
    have hU0 : (fun τ ↦ U τ y) =ᶠ[𝓝 s] fun _ ↦ 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 hs_supp).mono fun τ hτ ↦ by simp [U, hτ]
    rw [hU0.deriv_eq, deriv_const, show U s = fun _ ↦ 0 from funext fun z ↦ by simp [U, hθ0],
      hθ0, hθ'0]
    simp [laplacian_eq_traceL]

private lemma shifted_sol_holder_extension {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {r₀ δ₀ : ℝ} (hr₀ : 0 < r₀) (hδ₀ : 0 < δ₀) {T₀ : ℝ≥0} (hT₀_val : (T₀ : ℝ) = 2 * δ₀)
    {uₛ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (huₛ_cd : ∀ s ∈ Ioo 0 (T₀ : ℝ), ContDiffOn ℝ 2 (fun y ↦ uₛ y s) (ball x₀ r₀))
    (huₛ_dt : ∀ y ∈ ball x₀ r₀, ContDiffOn ℝ 1 (uₛ y) (Ioo 0 (T₀ : ℝ)))
    (huₛ_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ uₛ p.2 p.1)
      (Ioo 0 (T₀ : ℝ) ×ˢ ball x₀ r₀))
    {M₀ M₁ M₂ Mₜ : ℝ} (hM₀nn : 0 ≤ M₀) (hM₁nn : 0 ≤ M₁) (hM₂nn : 0 ≤ M₂) (_hMₜnn : 0 ≤ Mₜ)
    (hM₀ : ∀ y ∈ ball x₀ r₀, ∀ s ∈ Ioo 0 (T₀ : ℝ), ‖uₛ y s‖ ≤ M₀)
    (hM₁ : ∀ y ∈ ball x₀ r₀, ∀ s ∈ Ioo 0 (T₀ : ℝ), ‖fderiv ℝ (fun z ↦ uₛ z s) y‖ ≤ M₁)
    (hM₂ : ∀ y ∈ ball x₀ r₀, ∀ s ∈ Ioo 0 (T₀ : ℝ), ‖fderiv ℝ (fderiv ℝ (fun z ↦ uₛ z s)) y‖ ≤ M₂)
    (hMₜ : ∀ y ∈ ball x₀ r₀, ∀ s ∈ Ioo 0 (T₀ : ℝ), ‖deriv (uₛ y) s‖ ≤ Mₜ) :
    ∃ (u_ext : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
      (u_ext_H : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin N)) 0 T₀) ℝ)
      (Du_ext_H : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin N)) 0 T₀)
        (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)),
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ u_ext p.2 p.1) ∧
      (∃ C : ℝ, ∀ s ∈ Icc 0 (T₀ : ℝ), ∀ y, |u_ext y s| ≤ C) ∧
      (∀ s : ℝ, ContDiff ℝ 2 (fun y ↦ u_ext y s)) ∧
      (∀ y : EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 (u_ext y)) ∧
      (∀ p, u_ext_H p = u_ext (p : ParabolicSpaceTime _).space (slabTime p)) ∧
      (∀ p, Du_ext_H p = fderiv ℝ (fun z ↦ u_ext z (slabTime p)) (p : ParabolicSpaceTime _).space) ∧
      (∀ y ∈ ball x₀ (7 * r₀ / 8), ∀ s ∈ Ioo (δ₀ / 8) (15 * δ₀ / 8),
        u_ext y s = uₛ y s ∧ fderiv ℝ (fun z ↦ u_ext z s) y = fderiv ℝ (fun z ↦ uₛ z s) y ∧
        Δ (fun z ↦ u_ext z s) y = Δ (fun z ↦ uₛ z s) y ∧ deriv (u_ext y) s = deriv (uₛ y) s) := by
  obtain ⟨χ_ext, hχ_ext_cd, _, hχ_ext_int, hχ_ext_cpt, hχ_ext_sup⟩ :=
    (isCompact_closedBall x₀ (7 * r₀ / 8)).exists_contDiff_cutoff (U := ball x₀ r₀)
      Metric.isOpen_ball (closedBall_subset_ball (by linarith))
  obtain ⟨θ_ext, hθ_ext_cd, _, hθ_ext_int, hθ_ext_cpt, hθ_ext_sup⟩ :=
    (isCompact_Icc (a := δ₀ / 8) (b := 15 * δ₀ / 8)).exists_contDiff_cutoff
      (U := Ioo 0 (T₀ : ℝ)) isOpen_Ioo (Icc_subset_Ioo (by linarith) (by rw [hT₀_val]; linarith))
  let u_ext : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun y s ↦ θ_ext s * (χ_ext y * uₛ y s)
  have hu_ext_cd : ∀ s : ℝ, ContDiff ℝ 2 (fun y ↦ u_ext y s) := fun s ↦ by
    by_cases hs : s ∈ Ioo 0 (T₀ : ℝ)
    · exact contDiff_const.mul ((huₛ_cd s hs).contDiff_smul_of_tsupport_subset Metric.isOpen_ball
        (hχ_ext_cd.of_le (by simp)).contDiffOn hχ_ext_sup)
    · have h0 : (fun y ↦ u_ext y s) = fun _ ↦ 0 := funext fun y ↦ by
        simp [u_ext, image_eq_zero_of_notMem_tsupport fun h ↦ hs (hθ_ext_sup h)]
      rw [h0]; exact contDiff_const
  have hu_ext_dt : ∀ y : EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 (u_ext y) := fun y ↦ by
    by_cases hy : y ∈ ball x₀ r₀
    · rw [show u_ext y = fun s ↦ χ_ext y * (θ_ext s * uₛ y s) from
        funext fun s ↦ by dsimp [u_ext]; ring]
      exact contDiff_const.mul ((huₛ_dt y hy).contDiff_smul_of_tsupport_subset isOpen_Ioo
        (hθ_ext_cd.of_le (by simp)).contDiffOn hθ_ext_sup)
    · have h0 : u_ext y = fun _ ↦ 0 := funext fun s ↦ by
        simp [u_ext, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hχ_ext_sup h)]
      rw [h0]; exact contDiff_const
  let u_ext' : EuclideanSpace ℝ (Fin N) → ℝ → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :=
    fun y s ↦ fderiv ℝ (fun z ↦ u_ext z s) y
  let u_ext'' : EuclideanSpace ℝ (Fin N) → ℝ →
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :=
    fun y s ↦ fderiv ℝ (fun z ↦ u_ext' z s) y
  let u_ext_t : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun y s ↦ deriv (u_ext y) s
  obtain ⟨Bχ₀, hBχ₀⟩ := hχ_ext_cd.continuous.bounded_above_of_compact_support hχ_ext_cpt
  obtain ⟨Bχ₁, hBχ₁⟩ := (hχ_ext_cd.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hχ_ext_cpt.fderiv ℝ)
  obtain ⟨Bχ₂, hBχ₂⟩ := ((hχ_ext_cd.fderiv_right (m := 1) (by simp)).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support ((hχ_ext_cpt.fderiv ℝ).fderiv ℝ)
  obtain ⟨Bθ₀, hBθ₀⟩ := hθ_ext_cd.continuous.bounded_above_of_compact_support hθ_ext_cpt
  have hθ_ext'_cd : ContDiff ℝ ∞ (deriv θ_ext) := contDiff_deriv_of_contDiff hθ_ext_cd
  obtain ⟨Bθ₁, hBθ₁⟩ := hθ_ext'_cd.continuous.bounded_above_of_compact_support hθ_ext_cpt.deriv
  have hBχ₀nn : 0 ≤ Bχ₀ := (norm_nonneg _).trans (hBχ₀ x₀)
  have hBχ₁nn : 0 ≤ Bχ₁ := (norm_nonneg _).trans (hBχ₁ x₀)
  have hBχ₂nn : 0 ≤ Bχ₂ := (norm_nonneg _).trans (hBχ₂ x₀)
  have hBθ₀nn : 0 ≤ Bθ₀ := (norm_nonneg _).trans (hBθ₀ 0)
  have hBθ₁nn : 0 ≤ Bθ₁ := (norm_nonneg _).trans (hBθ₁ 0)
  have hu_out_y : ∀ {y s}, y ∉ ball x₀ r₀ → (fun z ↦ u_ext z s) =ᶠ[𝓝 y] 0 := fun hy ↦
    (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hy (hχ_ext_sup h)).mono fun z hz ↦ by
      simp [u_ext, hz]
  have hu_out_s_nhds : ∀ {y s}, s ∉ Ioo 0 (T₀ : ℝ) → u_ext y =ᶠ[𝓝 s] 0 := fun hs ↦
    (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hs (hθ_ext_sup h)).mono fun τ hτ ↦ by
      simp [u_ext, hτ]
  have hu_out_s_eq : ∀ {s}, s ∉ Ioo 0 (T₀ : ℝ) → (fun z ↦ u_ext z s) = 0 := fun hs ↦
    funext fun z ↦ by simp [u_ext, image_eq_zero_of_notMem_tsupport fun h ↦ hs (hθ_ext_sup h)]
  let N₀ : ℝ≥0 := (max (Bθ₀ * (Bχ₀ * M₀)) 0).toNNReal
  let N₁ : ℝ≥0 := (max (Bθ₀ * (Bχ₀ * M₁ + Bχ₁ * M₀)) 0).toNNReal
  let N₂ : ℝ≥0 := (max (Bθ₀ * (Bχ₀ * M₂ + Bχ₂ * M₀ + 2 * Bχ₁ * M₁)) 0).toNNReal
  let Nₜ : ℝ≥0 := (max (Bχ₀ * (Bθ₀ * Mₜ + Bθ₁ * M₀)) 0).toNNReal
  have hN₀ : ∀ y, ∀ s ∈ Icc 0 (T₀ : ℝ), ‖u_ext y s‖ ≤ N₀ := fun y s _ ↦ by
    by_cases hys : y ∈ ball x₀ r₀ ∧ s ∈ Ioo 0 (T₀ : ℝ)
    · refine le_trans ?_ ((le_max_left _ 0).trans (Real.le_coe_toNNReal _))
      simpa [u_ext, norm_mul] using mul_le_mul (hBθ₀ s) (mul_le_mul (hBχ₀ y)
        (hM₀ y hys.1 s hys.2) (norm_nonneg _) hBχ₀nn) (by positivity) hBθ₀nn
    · rcases not_and_or.1 hys with hy | hs
      · rw [(hu_out_y (s := s) hy).eq_of_nhds, Pi.zero_apply, norm_zero]; exact NNReal.coe_nonneg _
      · rw [congrFun (hu_out_s_eq hs) y, Pi.zero_apply, norm_zero]; exact NNReal.coe_nonneg _
  have hN₁ : ∀ y, ∀ s ∈ Icc 0 (T₀ : ℝ), ‖u_ext' y s‖ ≤ N₁ := fun y s _ ↦ by
    by_cases hys : y ∈ ball x₀ r₀ ∧ s ∈ Ioo 0 (T₀ : ℝ)
    · refine le_trans ?_ ((le_max_left _ 0).trans (Real.le_coe_toNNReal _))
      have hd := ((hχ_ext_cd.differentiable (by simp) y).hasFDerivAt.mul
        (((huₛ_cd s hys.2).differentiableOn (by simp) y hys.1).differentiableAt
          (Metric.isOpen_ball.mem_nhds hys.1)).hasFDerivAt).const_mul (θ_ext s)
      rw [show u_ext' y s = _ from hd.fderiv]
      exact (norm_smul_le _ _).trans (mul_le_mul (hBθ₀ s) ((norm_add_le _ _).trans (add_le_add
        ((norm_smul_le _ _).trans (mul_le_mul (hBχ₀ y) (hM₁ y hys.1 s hys.2)
          (norm_nonneg _) hBχ₀nn))
        ((norm_smul_le _ _).trans ((mul_le_mul (hM₀ y hys.1 s hys.2) (hBχ₁ y)
          (norm_nonneg _) hM₀nn).trans_eq (mul_comm _ _))))) (norm_nonneg _) hBθ₀nn)
    · rcases not_and_or.1 hys with hy | hs
      · rw [show u_ext' y s = 0 from by simp [u_ext', (hu_out_y (s := s) hy).fderiv_eq], norm_zero]
        exact NNReal.coe_nonneg _
      · rw [show u_ext' y s = 0 from by simp [u_ext', hu_out_s_eq hs], norm_zero]
        exact NNReal.coe_nonneg _
  have hN₂ : ∀ y, ∀ s ∈ Icc 0 (T₀ : ℝ), ‖u_ext'' y s‖ ≤ N₂ := fun y s _ ↦ by
    by_cases hys : y ∈ ball x₀ r₀ ∧ s ∈ Ioo 0 (T₀ : ℝ)
    · refine le_trans ?_ ((le_max_left _ 0).trans (Real.le_coe_toNNReal _))
      rw [show u_ext'' y s = θ_ext s • fderiv ℝ (fderiv ℝ (χ_ext * fun z ↦ uₛ z s)) y by
        simp only [u_ext'', u_ext', show (fun z ↦ u_ext z s) = θ_ext s • (χ_ext * fun z ↦ uₛ z s)
          from rfl, fderiv_fderiv_const_smul] ]
      have h_op : ‖fderiv ℝ (fderiv ℝ (χ_ext * fun z ↦ uₛ z s)) y‖ ≤
          Bχ₀ * M₂ + Bχ₂ * M₀ + 2 * Bχ₁ * M₁ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
        rw [fderiv_fderiv_mul_apply_of_tsupport_subset Metric.isOpen_ball
          (hχ_ext_cd.of_le (by simp)).contDiffOn hχ_ext_sup (huₛ_cd s hys.2) y v w]
        have b1 : ∀ (a : ℝ) (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
            (ha hb : ℝ), 0 ≤ ha → ‖a‖ ≤ ha → ‖L‖ ≤ hb → ‖a * L v w‖ ≤ ha * hb * ‖v‖ * ‖w‖ :=
          fun _ L _ _ ha_nn ha_le hb_le ↦ (norm_mul_le _ _).trans (mul_le_mul ha_le
            ((L.le_opNorm₂ v w).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hb_le (norm_nonneg v)) (norm_nonneg w)))
            (norm_nonneg _) ha_nn |>.trans_eq (by ring))
        have b2 : ∀ {L₁ L₂ : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ} {h₁ h₂ : ℝ},
            0 ≤ h₁ → ‖L₁‖ ≤ h₁ → ‖L₂‖ ≤ h₂ → ‖L₁ v * L₂ w‖ ≤ h₁ * h₂ * ‖v‖ * ‖w‖ :=
          fun h1_nn hl1 hl2 ↦ (norm_mul_le _ _).trans (mul_le_mul
            ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hl1
              (norm_nonneg v)))
            ((ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right hl2
              (norm_nonneg w))) (norm_nonneg _) (by positivity) |>.trans_eq (by ring))
        exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (b1 _ _ _ _ hBχ₀nn (hBχ₀ y) (hM₂ y hys.1 s hys.2))
            (b1 _ _ _ _ hM₀nn (hM₀ y hys.1 s hys.2) (hBχ₂ y))))
          (b2 hBχ₁nn (hBχ₁ y) (hM₁ y hys.1 s hys.2))))
          (b2 hM₁nn (hM₁ y hys.1 s hys.2) (hBχ₁ y)))).trans_eq (by ring)
      exact (norm_smul_le _ _).trans (mul_le_mul (hBθ₀ s) h_op (norm_nonneg _) hBθ₀nn)
    · rcases not_and_or.1 hys with hy | hs
      · have hev : (fun z ↦ u_ext' z s) =ᶠ[𝓝 y] 0 := (hu_out_y (s := s) hy).eventually_nhds.mono
          fun z (hz : (fun w ↦ u_ext w s) =ᶠ[𝓝 z] 0) ↦ by simp [u_ext', hz.fderiv_eq]
        have hz0 : u_ext'' y s = 0 := by simp [u_ext'', hev.fderiv_eq]
        rw [hz0, norm_zero]; exact NNReal.coe_nonneg _
      · have heq : (fun z ↦ u_ext' z s) = 0 := funext fun z ↦ by simp [u_ext', hu_out_s_eq hs]
        have hz0 : u_ext'' y s = 0 := by simp [u_ext'', heq]
        rw [hz0, norm_zero]; exact NNReal.coe_nonneg _
  have hNₜ : ∀ y, ∀ s ∈ Icc 0 (T₀ : ℝ), ‖u_ext_t y s‖ ≤ Nₜ := fun y s _ ↦ by
    by_cases hys : y ∈ ball x₀ r₀ ∧ s ∈ Ioo 0 (T₀ : ℝ)
    · refine le_trans ?_ ((le_max_left _ 0).trans (Real.le_coe_toNNReal _))
      have hdt_u := (((huₛ_dt y hys.1).differentiableOn (by simp) s hys.2).differentiableAt
        (isOpen_Ioo.mem_nhds hys.2)).hasDerivAt
      have hd_tot : HasDerivAt (u_ext y)
          (χ_ext y * (deriv θ_ext s * uₛ y s + θ_ext s * deriv (uₛ y) s)) s :=
        (((hθ_ext_cd.differentiable (by simp) s).hasDerivAt.mul hdt_u).const_mul
          (χ_ext y)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
            dsimp [u_ext]; ring)
      rw [show u_ext_t y s = _ from hd_tot.deriv]
      exact (norm_mul_le _ _).trans (mul_le_mul (hBχ₀ y) ((norm_add_le _ _).trans (by
        rw [add_comm]
        exact add_le_add ((norm_mul_le _ _).trans (mul_le_mul (hBθ₀ s) (hMₜ y hys.1 s hys.2)
          (norm_nonneg _) hBθ₀nn)) ((norm_mul_le _ _).trans (mul_le_mul (hBθ₁ s)
          (hM₀ y hys.1 s hys.2) (norm_nonneg _) hBθ₁nn)))) (norm_nonneg _) hBχ₀nn)
    · rcases not_and_or.1 hys with hy | hs
      · rw [show u_ext_t y s = 0 from by
          simp [u_ext_t, funext fun τ ↦ (hu_out_y (s := τ) hy).eq_of_nhds], norm_zero]
        exact NNReal.coe_nonneg _
      · rw [show u_ext_t y s = 0 from by simp [u_ext_t, (hu_out_s_nhds (y := y) hs).deriv_eq],
          norm_zero]; exact NNReal.coe_nonneg _
  obtain ⟨u_ext_H, hu_ext_H⟩ := memHolder_slab_of_hasFDerivAt (v := u_ext) (v' := u_ext')
    (vt := u_ext_t) (fun s _ y ↦ ((hu_ext_cd s).differentiable (by simp) y).hasFDerivAt)
    (fun y s _ ↦ ((hu_ext_dt y).differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt)
    hN₀ hN₁ hNₜ
  obtain ⟨Du_ext_H, hDu_ext_H⟩ := memHolder_slab_fderiv (v := u_ext) (v' := u_ext')
    (v'' := u_ext'') (vt := u_ext_t)
    (fun s _ y ↦ ((hu_ext_cd s).differentiable (by simp) y).hasFDerivAt)
    (fun s _ y ↦ (((hu_ext_cd s).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero y).hasFDerivAt)
    (fun y s _ ↦ ((hu_ext_dt y).differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt)
    hN₁ hN₂ hNₜ
  refine ⟨u_ext, u_ext_H, Du_ext_H, continuous_iff_continuousAt.2 fun ⟨s, y⟩ ↦ ?_,
    ⟨N₀, fun s hs y ↦ hN₀ y s hs⟩, hu_ext_cd, hu_ext_dt, hu_ext_H, hDu_ext_H, fun y hy s hs ↦ ?_⟩
  · by_cases hys : y ∈ ball x₀ r₀ ∧ s ∈ Ioo 0 (T₀ : ℝ)
    · exact ContinuousAt.mul (hθ_ext_cd.continuous.continuousAt.comp continuousAt_fst)
        (ContinuousAt.mul (hχ_ext_cd.continuous.continuousAt.comp continuousAt_snd)
          (huₛ_cont.continuousAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds ⟨hys.2, hys.1⟩)))
    · have hev : (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ u_ext p.2 p.1) =ᶠ[𝓝 (s, y)] 0 := by
        rcases not_and_or.1 hys with hy | hs
        · exact (continuousAt_snd.eventually (notMem_tsupport_iff_eventuallyEq.1 fun h ↦
            hy (hχ_ext_sup h))).mono fun p hp ↦ by simp [u_ext, hp]
        · exact (continuousAt_fst.eventually (notMem_tsupport_iff_eventuallyEq.1 fun h ↦
            hs (hθ_ext_sup h))).mono fun p hp ↦ by simp [u_ext, hp]
      exact continuousAt_const.congr hev.symm
  · have hχ1 : χ_ext =ᶠ[𝓝 y] 1 := eventually_of_mem (isOpen_interior.mem_nhds
      (hχ_ext_int (ball_subset_closedBall hy))) fun _ hz ↦ interior_subset hz
    have hθ1 : θ_ext =ᶠ[𝓝 s] 1 := eventually_of_mem (isOpen_interior.mem_nhds
      (hθ_ext_int (Ioo_subset_Icc_self hs))) fun _ hτ ↦ interior_subset hτ
    have hsp : (fun z ↦ u_ext z s) =ᶠ[𝓝 y] fun z ↦ uₛ z s :=
      hχ1.mono fun z hz ↦ by simp [u_ext, hθ1.eq_of_nhds, hz]
    have htm : u_ext y =ᶠ[𝓝 s] uₛ y := hθ1.mono fun τ hτ ↦ by simp [u_ext, hχ1.eq_of_nhds, hτ]
    exact ⟨hsp.eq_of_nhds, hsp.fderiv_eq, (laplacian_congr_nhds hsp).eq_of_nhds, htm.deriv_eq⟩

private lemma duhamel_stage_zero {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {r₀ δ₀ M : ℝ} (hr₀ : 0 < r₀) (hδ₀ : 0 < δ₀) {T₀ : ℝ≥0} (hT₀ : (0 : ℝ) < T₀)
    (hT₀_val : (T₀ : ℝ) = 2 * δ₀) {Φ : ℝ → ℝ} {BΦ : ℝ≥0} (hΦ_lip : LipschitzWith BΦ Φ)
    (hΦ_bd : ∀ s, ‖Φ s‖ ≤ BΦ) {Ψ : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) → ℝ} {BΨ : ℝ≥0}
    (hΨ_lip : LipschitzWith BΨ Ψ) (hΨ_bd : ∀ v, ‖Ψ v‖ ≤ BΨ)
    {u_ext uₛ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (u_ext_H : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin N)) 0 T₀) ℝ)
    (Du_ext_H : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin N)) 0 T₀)
      (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ))
    (hu_ext_H : ∀ p, u_ext_H p = u_ext (p : ParabolicSpaceTime _).space (slabTime p))
    (hDu_ext_H : ∀ p, Du_ext_H p = fderiv ℝ (fun z ↦ u_ext z (slabTime p))
      (p : ParabolicSpaceTime _).space)
    (hu_ext_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ u_ext p.2 p.1))
    (hu_ext_bdd : ∃ C : ℝ, ∀ s ∈ Icc 0 (T₀ : ℝ), ∀ y, |u_ext y s| ≤ C)
    (hu_ext_cd : ∀ s : ℝ, ContDiff ℝ 2 (fun y ↦ u_ext y s))
    (hu_ext_dt : ∀ y : EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 (u_ext y))
    (hu_ext_eq : ∀ y ∈ ball x₀ (7 * r₀ / 8), ∀ s ∈ Ioo (δ₀ / 8) (15 * δ₀ / 8),
      u_ext y s = uₛ y s ∧ fderiv ℝ (fun z ↦ u_ext z s) y = fderiv ℝ (fun z ↦ uₛ z s) y ∧
      Δ (fun z ↦ u_ext z s) y = Δ (fun z ↦ uₛ z s) y ∧ deriv (u_ext y) s = deriv (uₛ y) s)
    (huₛ_pde : ∀ y ∈ ball x₀ r₀, ∀ s ∈ Ioo 0 (T₀ : ℝ),
      deriv (uₛ y) s - Δ (fun z ↦ uₛ z s) y = Φ (uₛ y s) + M * Ψ (fderiv ℝ (fun z ↦ uₛ z s) y)) :
    ∃ F₀ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin N)) 0 T₀) ℝ,
      ∀ y ∈ ball x₀ (r₀ / 2), ∀ s ∈ Ioo (δ₀ / 2) (3 * δ₀ / 2), ∀ hs : s ∈ Icc 0 (T₀ : ℝ),
        heatDuhamelPotentialL half_pos_nnreal half_lt_one_nnreal hT₀ F₀ (slabMk y ⟨s, hs⟩) =
          uₛ y s := by
  obtain ⟨χ₀, hχ₀_cd, _, hχ₀_int, hχ₀_cpt, hχ₀_sup⟩ :=
    (isCompact_closedBall x₀ (r₀ / 2)).exists_contDiff_cutoff (U := ball x₀ (7 * r₀ / 8))
      Metric.isOpen_ball (closedBall_subset_ball (by linarith))
  obtain ⟨θ₀, hθ₀_cd, _, hθ₀_int, hθ₀_cpt, hθ₀_sup⟩ :=
    (isCompact_Icc (a := δ₀ / 2) (b := 3 * δ₀ / 2)).exists_contDiff_cutoff
      (U := Ioo (δ₀ / 8) (15 * δ₀ / 8)) isOpen_Ioo (Icc_subset_Ioo (by linarith) (by linarith))
  obtain ⟨F₀, hF₀⟩ := exists_cutoff_rhs hθ₀_cd hθ₀_cpt hχ₀_cd hχ₀_cpt
    hΦ_lip hΦ_bd hΨ_lip hΨ_bd u_ext_H Du_ext_H
  have hW₀_eq := cutoff_heat_eq_duhamel hT₀ (by positivity : (0 : ℝ) < δ₀ / 8)
    (by rw [hT₀_val]; linarith) hθ₀_cd hθ₀_cpt hθ₀_sup hχ₀_cd hχ₀_cpt hχ₀_sup
    hu_ext_cont.continuousOn hu_ext_bdd (fun s _ y ↦ (hu_ext_cd s).contDiffAt)
    (fun s _ y ↦ (hu_ext_dt y).differentiable one_ne_zero s)
    (fun y hy s hs _ _ ↦ by
      obtain ⟨he1, he2, he3, he4⟩ := hu_ext_eq y hy s hs
      rw [he1, he2, he3, he4]
      exact huₛ_pde y (ball_subset_ball (by linarith) hy) s
        ⟨by linarith [hs.1], by rw [hT₀_val]; linarith [hs.2]⟩)
    F₀ (fun p ↦ by have hp := hF₀ p; dsimp only at hp ⊢; rw [hp, hu_ext_H p, hDu_ext_H p])
  refine ⟨F₀, fun y hy s hs hs_icc ↦ ?_⟩
  rw [← hW₀_eq ⟨s, hs_icc⟩ y, interior_subset (hθ₀_int (Ioo_subset_Icc_self hs)),
    interior_subset (hχ₀_int (ball_subset_closedBall hy)), one_mul, one_mul]
  exact (hu_ext_eq y (ball_subset_ball (by linarith) hy) s
    ⟨by linarith [hs.1], by linarith [hs.2]⟩).1

private lemma duhamel_stage_one {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {r₀ δ₀ M : ℝ} (hr₀ : 0 < r₀) (hδ₀ : 0 < δ₀) {T₀ : ℝ≥0} (hT₀ : (0 : ℝ) < T₀)
    (hT₀_val : (T₀ : ℝ) = 2 * δ₀) {Φ : ℝ → ℝ} {BΦ LΦ : ℝ≥0} (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hΦ_lip : LipschitzWith BΦ Φ) (hΦ_bd : ∀ s, ‖Φ s‖ ≤ BΦ) (hΦ'_lip : LipschitzWith LΦ (deriv Φ))
    (hΦ'_bd : ∀ s, ‖deriv Φ s‖ ≤ LΦ) {Ψ : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) → ℝ} {BΨ LΨ : ℝ≥0}
    (hΨ_cd : ContDiff ℝ ∞ Ψ) (hΨ_lip : LipschitzWith BΨ Ψ) (hΨ_bd : ∀ v, ‖Ψ v‖ ≤ BΨ)
    (hΨ'_lip : LipschitzWith LΨ (fderiv ℝ Ψ)) (hΨ'_bd : ∀ v, ‖fderiv ℝ Ψ v‖ ≤ LΨ)
    {uₛ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (F₀ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin N)) 0 T₀) ℝ)
    (hW₀_eq_uₛ : ∀ y ∈ ball x₀ (r₀ / 2), ∀ s ∈ Ioo (δ₀ / 2) (3 * δ₀ / 2), ∀ hs : s ∈ Icc 0 (T₀ : ℝ),
      heatDuhamelPotentialL half_pos_nnreal half_lt_one_nnreal hT₀ F₀ (slabMk y ⟨s, hs⟩) = uₛ y s)
    (huₛ_pde : ∀ y ∈ ball x₀ r₀, ∀ s ∈ Ioo 0 (T₀ : ℝ),
      deriv (uₛ y) s - Δ (fun z ↦ uₛ z s) y = Φ (uₛ y s) + M * Ψ (fderiv ℝ (fun z ↦ uₛ z s) y)) :
    ∃ (F₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin N)) 0 T₀) ℝ)
      (G₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin N)) 0 T₀)
        (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)),
      (∀ (t : Icc (0 : ℝ) T₀) (x : EuclideanSpace ℝ (Fin N)),
        HasFDerivAt (fun y ↦ F₁ (slabMk y t)) (G₁ (slabMk x t)) x) ∧
      (∀ y ∈ ball x₀ (r₀ / 4), ∀ s ∈ Ioo (3 * δ₀ / 4) (5 * δ₀ / 4), ∀ hs : s ∈ Icc 0 (T₀ : ℝ),
        heatDuhamelPotentialL half_pos_nnreal half_lt_one_nnreal hT₀ F₁ (slabMk y ⟨s, hs⟩) =
          uₛ y s) := by
  let W₀ := heatDuhamelPotentialL half_pos_nnreal half_lt_one_nnreal hT₀ F₀
  let W₀_ext : EuclideanSpace ℝ (Fin N) → ℝ → ℝ :=
    fun y s ↦ timeExtension T₀.coe_nonneg (valueL W₀) y s
  have hW₀_fderiv : ∀ s ∈ Icc 0 (T₀ : ℝ), ∀ y, HasFDerivAt (fun z ↦ W₀_ext z s)
      (timeExtension T₀.coe_nonneg (spatialFDerivL W₀) y s) y := fun s hs y ↦ by
    simpa only [W₀_ext, timeExtension_def, projIcc_of_mem T₀.coe_nonneg hs, valueL_apply] using
      W₀.hasSpatialFDerivAt ⟨s, hs⟩ y
  have hW₀_fderiv2 : ∀ s ∈ Icc 0 (T₀ : ℝ), ∀ y,
      HasFDerivAt (fun z ↦ timeExtension T₀.coe_nonneg (spatialFDerivL W₀) z s)
        (timeExtension T₀.coe_nonneg (spatialSecondFDerivL W₀) y s) y := fun s hs y ↦ by
    simpa only [timeExtension_def, projIcc_of_mem T₀.coe_nonneg hs] using
      W₀.hasSpatialSecondFDerivAt ⟨s, hs⟩ y
  have hW₀_deriv : ∀ y, ∀ s ∈ Icc 0 (T₀ : ℝ),
      HasDerivWithinAt (W₀_ext y) (timeExtension T₀.coe_nonneg (timeDerivL W₀) y s)
        (Icc 0 (T₀ : ℝ)) s := fun y s hs ↦ by
    simpa only [W₀_ext, timeExtension_def, projIcc_of_mem T₀.coe_nonneg hs, valueL_apply] using
      W₀.hasTimeDerivWithinAt y ⟨s, hs⟩
  let bte : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (H : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin N)) 0 T₀) Y)
      (y : EuclideanSpace ℝ (Fin N)) (s : ℝ),
      ‖timeExtension T₀.coe_nonneg H y s‖ ≤ (‖H‖₊ : ℝ) := fun H y s ↦
    (norm_timeExtension_holderSpace_le T₀.coe_nonneg H s y).trans_eq (coe_nnNorm H).symm
  obtain ⟨W₀_H, hW₀_H⟩ := memHolder_slab_of_hasFDerivAt
    (M₀ := ‖valueL W₀‖₊) (M₁ := ‖spatialFDerivL W₀‖₊) (Mₜ := ‖timeDerivL W₀‖₊) hW₀_fderiv hW₀_deriv
    (fun y s _ ↦ (norm_timeExtension_le T₀.coe_nonneg (valueL W₀) s y).trans_eq (coe_nnNorm _).symm)
    (fun y s _ ↦ (norm_timeExtension_le T₀.coe_nonneg (spatialFDerivL W₀) s y).trans_eq
      (coe_nnNorm _).symm)
    (fun y s _ ↦ bte (timeDerivL W₀) y s)
  obtain ⟨DW₀_H, hDW₀_H⟩ := memHolder_slab_fderiv
    (M₁ := ‖spatialFDerivL W₀‖₊) (M₂ := ‖spatialSecondFDerivL W₀‖₊) (Mₜ := ‖timeDerivL W₀‖₊)
    hW₀_fderiv hW₀_fderiv2 hW₀_deriv
    (fun y s _ ↦ (norm_timeExtension_le T₀.coe_nonneg (spatialFDerivL W₀) s y).trans_eq
      (coe_nnNorm _).symm)
    (fun y s _ ↦ bte (spatialSecondFDerivL W₀) y s) (fun y s _ ↦ bte (timeDerivL W₀) y s)
  obtain ⟨χ₁, hχ₁_cd, _, hχ₁_int, hχ₁_cpt, hχ₁_sup⟩ :=
    (isCompact_closedBall x₀ (r₀ / 4)).exists_contDiff_cutoff (U := ball x₀ (r₀ / 2))
      Metric.isOpen_ball (closedBall_subset_ball (by linarith))
  obtain ⟨θ₁, hθ₁_cd, _, hθ₁_int, hθ₁_cpt, hθ₁_sup⟩ :=
    (isCompact_Icc (a := 3 * δ₀ / 4) (b := 5 * δ₀ / 4)).exists_contDiff_cutoff
      (U := Ioo (δ₀ / 2) (3 * δ₀ / 2)) isOpen_Ioo (Icc_subset_Ioo (by linarith) (by linarith))
  obtain ⟨F₁, hF₁⟩ := exists_cutoff_rhs (M := M) hθ₁_cd hθ₁_cpt hχ₁_cd hχ₁_cpt
    hΦ_lip hΦ_bd hΨ_lip hΨ_bd W₀_H DW₀_H
  obtain ⟨G₁, hG₁⟩ := exists_cutoff_rhs_fderiv (M := M) hθ₁_cd hθ₁_cpt hχ₁_cd hχ₁_cpt hΦ_cd
    hΦ_lip hΦ_bd hΦ'_lip hΦ'_bd hΨ_cd hΨ_lip hΨ_bd hΨ'_lip hΨ'_bd W₀_H DW₀_H
    (spatialSecondFDerivL W₀)
    (fun t x ↦ by
      rw [show (fun y ↦ W₀_H (slabMk y t)) = fun y ↦ W₀ (slabMk y t) from
        funext fun y ↦ by simp [hW₀_H, W₀_ext], hDW₀_H, timeExtension_of_mem,
        space_slabMk, slabTime_slabMk]
      exact W₀.hasSpatialFDerivAt t x)
    (fun t x ↦ by
      rw [show (fun y ↦ DW₀_H (slabMk y t)) = fun y ↦ spatialFDerivL W₀ (slabMk y t) from
        funext fun y ↦ by simp [hDW₀_H] ]
      exact W₀.hasSpatialSecondFDerivAt t x) F₁ hF₁
  have hW₁_eq := cutoff_heat_eq_duhamel (Φ := Φ) (Ψ := Ψ) (M := M) hT₀
    (by positivity : (0 : ℝ) < δ₀ / 2) (by rw [hT₀_val]; linarith) hθ₁_cd hθ₁_cpt hθ₁_sup
    hχ₁_cd hχ₁_cpt hχ₁_sup
    (continuous_timeExtension T₀.coe_nonneg (valueL W₀).continuous).continuousOn
    ⟨‖valueL W₀‖, fun s _ y ↦ norm_timeExtension_le T₀.coe_nonneg (valueL W₀) s y⟩
    (fun s hs y ↦ by
      rw [show (fun z ↦ W₀_ext z s) = fun z ↦ W₀ (slabMk z ⟨s, Ioo_subset_Icc_self hs⟩) from
        funext fun z ↦ timeExtension_of_mem T₀.coe_nonneg _ z ⟨s, Ioo_subset_Icc_self hs⟩]
      exact (W₀.contDiff_spatialSlice _).contDiffAt)
    (fun s hs y ↦ ((W₀.hasTimeDerivWithinAt y ⟨s, Ioo_subset_Icc_self hs⟩).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).differentiableAt)
    (fun y hy s hs _ _ ↦ by
      have hs_oo : s ∈ Ioo 0 (T₀ : ℝ) := ⟨by linarith [hs.1], by rw [hT₀_val]; linarith [hs.2]⟩
      have hsp : (fun z ↦ W₀_ext z s) =ᶠ[𝓝 y] fun z ↦ uₛ z s :=
        eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ by
          dsimp only [W₀_ext, W₀]
          rw [timeExtension_of_mem T₀.coe_nonneg _ z ⟨s, Ioo_subset_Icc_self hs_oo⟩]
          exact hW₀_eq_uₛ z hz s hs (Ioo_subset_Icc_self hs_oo)
      have htm : W₀_ext y =ᶠ[𝓝 s] uₛ y := eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun τ hτ ↦ by
        have hτ_oo : τ ∈ Ioo 0 (T₀ : ℝ) := ⟨by linarith [hτ.1], by rw [hT₀_val]; linarith [hτ.2]⟩
        dsimp only [W₀_ext, W₀]
        rw [timeExtension_of_mem T₀.coe_nonneg _ y ⟨τ, Ioo_subset_Icc_self hτ_oo⟩]
        exact hW₀_eq_uₛ y hy τ hτ (Ioo_subset_Icc_self hτ_oo)
      rw [htm.deriv_eq, (laplacian_congr_nhds hsp).eq_of_nhds]
      change deriv (uₛ y) s - Δ (fun z ↦ uₛ z s) y =
        Φ (W₀_ext y s) + M * Ψ (fderiv ℝ (fun z ↦ W₀_ext z s) y)
      rw [hsp.eq_of_nhds, hsp.fderiv_eq]
      exact huₛ_pde y (ball_subset_ball (by linarith) hy) s hs_oo)
    F₁ (fun p ↦ by
      have hp := hF₁ p; dsimp only at hp ⊢
      rw [hp, hW₀_H p, hDW₀_H p, (hW₀_fderiv (slabTime p) (slabTime p).2 _).fderiv])
  refine ⟨F₁, G₁, hG₁, fun y hy s hs hs_cc ↦ ?_⟩
  rw [← hW₁_eq ⟨s, hs_cc⟩ y, interior_subset (hθ₁_int (Ioo_subset_Icc_self hs)),
    interior_subset (hχ₁_int (ball_subset_closedBall hy)), one_mul, one_mul, timeExtension_of_mem]
  exact hW₀_eq_uₛ y (ball_subset_ball (by linarith) hy) s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    hs_cc

private lemma c31_of_duhamel_stage_one {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {t₀ r₀ δ₀ tₐ : ℝ} {T₀ : ℝ≥0} (hT₀ : (0 : ℝ) < T₀) (hT₀_val : (T₀ : ℝ) = 2 * δ₀)
    (htₐ : tₐ = t₀ - δ₀) (hδ₀ : 0 < δ₀) {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu_dt_at : ∀ x ∈ ball x₀ (r₀ / 4), ∀ t ∈ Ioo (t₀ - δ₀ / 4) (t₀ + δ₀ / 4),
      DifferentiableAt ℝ (u x) t)
    (F₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin N)) 0 T₀) ℝ)
    (G₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin N)) 0 T₀)
      (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ))
    (hG₁ : ∀ (t : Icc (0 : ℝ) T₀) (x : EuclideanSpace ℝ (Fin N)),
      HasFDerivAt (fun y ↦ F₁ (slabMk y t)) (G₁ (slabMk x t)) x)
    (hW₁ : ∀ y ∈ ball x₀ (r₀ / 4), ∀ s ∈ Ioo (3 * δ₀ / 4) (5 * δ₀ / 4), ∀ hs : s ∈ Icc 0 (T₀ : ℝ),
      heatDuhamelPotentialL half_pos_nnreal half_lt_one_nnreal hT₀ F₁ (slabMk y ⟨s, hs⟩) =
        u y (tₐ + s)) :
    (∀ t ∈ Ioo (t₀ - δ₀ / 4) (t₀ + δ₀ / 4), ContDiffOn ℝ 3 (fun x ↦ u x t) (ball x₀ (r₀ / 4))) ∧
    (∀ t ∈ Ioo (t₀ - δ₀ / 4) (t₀ + δ₀ / 4),
      ContDiffOn ℝ 1 (fun x ↦ deriv (u x) t) (ball x₀ (r₀ / 4))) ∧
    (∀ x ∈ ball x₀ (r₀ / 4), ∀ t ∈ Ioo (t₀ - δ₀ / 4) (t₀ + δ₀ / 4),
      HasDerivAt (fun s ↦ gradient (fun y ↦ u y s) x) (gradient (fun y ↦ deriv (u y) t) x) t) := by
  let W₁ := heatDuhamelPotentialL half_pos_nnreal half_lt_one_nnreal hT₀ F₁
  let V₁ := heatDuhamelPotentialL half_pos_nnreal half_lt_one_nnreal hT₀ G₁
  have hV₁_eq : spatialFDerivL W₁ = valueL V₁ :=
    fderiv_heatDuhamelPotentialL_eq half_pos_nnreal half_lt_one_nnreal hT₀ F₁ G₁ hG₁
  have hW₁_eq_u : ∀ t ∈ Ioo (t₀ - δ₀ / 4) (t₀ + δ₀ / 4), ∃ hs_oo : t - tₐ ∈ Ioo 0 (T₀ : ℝ),
      ∀ y ∈ ball x₀ (r₀ / 4), W₁ (slabMk y ⟨t - tₐ, Ioo_subset_Icc_self hs_oo⟩) = u y t := by
    intro t ht
    have hs_mid : t - tₐ ∈ Ioo (3 * δ₀ / 4) (5 * δ₀ / 4) := by
      rw [htₐ]; constructor <;> linarith [ht.1, ht.2]
    have hs_oo : t - tₐ ∈ Ioo 0 (T₀ : ℝ) :=
      ⟨by linarith [hs_mid.1], by rw [hT₀_val]; linarith [hs_mid.2]⟩
    exact ⟨hs_oo, fun y hy ↦ by
      have h := hW₁ y hy (t - tₐ) hs_mid (Ioo_subset_Icc_self hs_oo)
      dsimp only [W₁]; rwa [add_sub_cancel] at h⟩
  have hW₁_cd3 : ∀ (s_cc : Icc 0 (T₀ : ℝ)), ContDiff ℝ 3 (fun y ↦ W₁ (slabMk y s_cc)) := by
    intro s_cc
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨fun y ↦ (W₁.hasSpatialFDerivAt s_cc y).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun y ↦ W₁ (slabMk y s_cc)) = fun y ↦ V₁ (slabMk y s_cc) from
      funext fun y ↦ (by rw [W₁.fderiv_eq, hV₁_eq])]
    exact V₁.contDiff_spatialSlice s_cc
  have hF₁_cd1 : ∀ (s_cc : Icc 0 (T₀ : ℝ)), ContDiff ℝ 1 (fun y ↦ F₁ (slabMk y s_cc)) := by
    intro s_cc; rw [contDiff_one_iff_fderiv]
    refine ⟨fun y ↦ (hG₁ s_cc y).differentiableAt, ?_⟩
    rw [show fderiv ℝ (fun y ↦ F₁ (slabMk y s_cc)) = fun y ↦ G₁ (slabMk y s_cc) from
      funext fun y ↦ (hG₁ s_cc y).fderiv]
    exact G₁.continuous.comp (by fun_prop)
  have htimeDeriv_eq : ∀ t ∈ Ioo (t₀ - δ₀ / 4) (t₀ + δ₀ / 4), ∀ hs_oo : t - tₐ ∈ Ioo 0 (T₀ : ℝ),
      ∀ x ∈ ball x₀ (r₀ / 4),
        deriv (u x) t = timeDerivL W₁ (slabMk x ⟨t - tₐ, Ioo_subset_Icc_self hs_oo⟩) := by
    intro t ht hs_oo x hx
    have htm : (fun σ ↦ u x (tₐ + σ)) =ᶠ[𝓝 (t - tₐ)] timeExtension T₀.coe_nonneg (valueL W₁) x := by
      filter_upwards [((isOpen_Ioo (a := t₀ - δ₀ / 4) (b := t₀ + δ₀ / 4)).preimage
        (continuous_const.add continuous_id)).mem_nhds
        (show tₐ + (t - tₐ) ∈ Ioo (t₀ - δ₀ / 4) (t₀ + δ₀ / 4) by simpa using ht)] with σ hσ
      obtain ⟨hσ_oo, hσ_u⟩ := hW₁_eq_u (tₐ + σ) hσ
      have hσ_oo' : σ ∈ Ioo 0 (T₀ : ℝ) := by simpa [add_sub_cancel_left] using hσ_oo
      have hs_eq : (⟨tₐ + σ - tₐ, Ioo_subset_Icc_self hσ_oo⟩ : Icc 0 (T₀ : ℝ)) =
          ⟨σ, Ioo_subset_Icc_self hσ_oo'⟩ := Subtype.ext (add_sub_cancel_left _ _)
      rw [timeExtension_of_mem T₀.coe_nonneg (valueL W₁) x ⟨σ, Ioo_subset_Icc_self hσ_oo'⟩, ← hs_eq]
      exact (hσ_u x hx).symm
    have hc := (hu_dt_at x hx t ht).hasDerivAt.comp_of_eq (t - tₐ)
      ((hasDerivAt_id (t - tₐ)).const_add tₐ) (add_sub_cancel tₐ t).symm
    have hdt_u : deriv (u x) t = deriv (fun σ ↦ u x (tₐ + σ)) (t - tₐ) := by
      simpa [Function.comp_def] using hc.deriv.symm
    rw [hdt_u, htm.deriv_eq, W₁.deriv_eq x ⟨t - tₐ, Ioo_subset_Icc_self hs_oo⟩ hs_oo]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun x hx t ht ↦ ?_⟩
  · obtain ⟨hs_oo, hW₁_u⟩ := hW₁_eq_u t ht
    exact (hW₁_cd3 ⟨t - tₐ, Ioo_subset_Icc_self hs_oo⟩).contDiffOn.congr
      fun y hy ↦ (hW₁_u y hy).symm
  · obtain ⟨hs_oo, _⟩ := hW₁_eq_u t ht
    let s_cc : Icc 0 (T₀ : ℝ) := ⟨t - tₐ, Ioo_subset_Icc_self hs_oo⟩
    exact (((hW₁_cd3 s_cc).laplacian (m := 1) (by norm_num)).add (hF₁_cd1 s_cc)).contDiffOn.congr
      fun y hy ↦ by
        rw [htimeDeriv_eq t ht hs_oo y hy]; dsimp only [W₁]
        rw [timeDerivL_heatDuhamelPotentialL_eq_laplacian_add, space_slabMk, slabTime_slabMk]
  · obtain ⟨hs_oo, _⟩ := hW₁_eq_u t ht
    let s_cc : Icc 0 (T₀ : ℝ) := ⟨t - tₐ, Ioo_subset_Icc_self hs_oo⟩
    let toDualSymm : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap
    let hd := (V₁.hasTimeDerivWithinAt x s_cc).hasDerivAt (Icc_mem_nhds hs_oo.1 hs_oo.2)
    have hderiv_grad :
        HasDerivAt (fun τ ↦ toDualSymm (timeExtension T₀.coe_nonneg (valueL V₁) x (τ - tₐ)))
          (toDualSymm (timeDerivL V₁ (slabMk x s_cc))) t := by
      refine (toDualSymm.hasFDerivAt.comp_hasDerivAt t
        (hd.scomp t ((hasDerivAt_id' t).sub_const tₐ))).congr_deriv ?_
      dsimp only [s_cc]; rw [one_smul]
    have hev_grad :
        (fun τ ↦ toDualSymm (timeExtension T₀.coe_nonneg (valueL V₁) x (τ - tₐ))) =ᶠ[𝓝 t]
        fun τ ↦ gradient (fun y ↦ u y τ) x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      obtain ⟨hτ_oo, hτ_u⟩ := hW₁_eq_u τ hτ
      have hsp : (fun y ↦ W₁ (slabMk y ⟨τ - tₐ, Ioo_subset_Icc_self hτ_oo⟩)) =ᶠ[𝓝 x]
          fun y ↦ u y τ := eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy ↦ hτ_u y hy
      rw [timeExtension_of_mem T₀.coe_nonneg (valueL V₁) x ⟨τ - tₐ, Ioo_subset_Icc_self hτ_oo⟩,
        ← valueL_apply V₁ _, ← hV₁_eq, ← W₁.fderiv_eq ⟨τ - tₐ, Ioo_subset_Icc_self hτ_oo⟩ x,
        hsp.fderiv_eq]
      rfl
    have hV₁_fderiv : timeDerivL V₁ (slabMk x s_cc) = fderiv ℝ (fun y ↦ deriv (u y) t) x := by
      have hev_ut : (fun y ↦ Δ (fun z ↦ W₁ (slabMk z s_cc)) y + F₁ (slabMk y s_cc)) =ᶠ[𝓝 x]
          fun y ↦ deriv (u y) t := eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy ↦ by
            dsimp only; rw [htimeDeriv_eq t ht hs_oo y hy]; dsimp only [W₁]
            rw [timeDerivL_heatDuhamelPotentialL_eq_laplacian_add, space_slabMk, slabTime_slabMk]
      dsimp only [V₁]
      rw [timeDerivL_heatDuhamelPotentialL_eq_laplacian_add, space_slabMk, slabTime_slabMk,
        ← hev_ut.fderiv_eq, fderiv_fun_add (((hW₁_cd3 s_cc).laplacian (m := 1)
          (by norm_num)).differentiable one_ne_zero x) (hG₁ s_cc x).differentiableAt,
        (hG₁ s_cc x).fderiv]
      congr 1; ext v
      let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      have hL := ((V₁.contDiff_spatialSlice s_cc).contDiffAt (x := x)).laplacian_CLM_comp_left
        (l := ev)
      have hV₁_eq_fderiv : (fun y ↦ V₁ (slabMk y s_cc) v) =
          fun y ↦ fderiv ℝ (fun z ↦ W₁ (slabMk z s_cc)) y v :=
        funext fun y ↦ by rw [W₁.fderiv_eq, hV₁_eq, valueL_apply]
      have h0 : ev (Δ (fun y ↦ V₁ (slabMk y s_cc)) x) =
          Δ (fun y ↦ fderiv ℝ (fun z ↦ W₁ (slabMk z s_cc)) y v) x := by
        simpa [ev, Function.comp_def, hV₁_eq_fderiv] using hL.symm
      simpa only [ev, ContinuousLinearMap.apply_apply] using
        h0.trans (fderiv_laplacian_eq_laplacian_fderiv (hW₁_cd3 s_cc).contDiffAt v).symm
    exact (show toDualSymm (timeDerivL V₁ (slabMk x s_cc)) = gradient (fun y ↦ deriv (u y) t) x by
      rw [hV₁_fderiv]; rfl) ▸ hderiv_grad.congr_of_eventuallyEq hev_grad.symm

theorem c31_near_grad_ne_zero {N : ℕ} (hN : 0 < N) {p q M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : IsClassicalSemilinearGradientSolOn p q M Ω I u)
    {x₀ : EuclideanSpace ℝ (Fin N)} {t₀ : ℝ} (hx₀ : x₀ ∈ Ω) (ht₀ : t₀ ∈ I)
    (hg0 : gradient (fun y ↦ u y t₀) x₀ ≠ 0) :
    ∃ r > 0, ∃ δ > 0, ball x₀ r ⊆ Ω ∧ Ioo (t₀ - δ) (t₀ + δ) ⊆ I ∧
      (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), 0 < u x t ∧ gradient (fun y ↦ u y t) x ≠ 0) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ContDiffOn ℝ 3 (fun x ↦ u x t) (ball x₀ r)) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ContDiffOn ℝ 1 (fun x ↦ deriv (u x) t) (ball x₀ r)) ∧
      (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        HasDerivAt (fun s ↦ gradient (fun y ↦ u y s) x)
          (gradient (fun y ↦ deriv (u y) t) x) t) := by
  have _ := hN; rw [isClassicalSemilinearGradientSolOn_iff] at hu
  rcases hu with ⟨hc21, hu_nn, hu_pde⟩; rw [isClassicalC21On_def] at hc21
  rcases hc21 with ⟨hΩ, hI, hu_cd, hu_dt, hu_cont, hg_cont, hf2_cont, hdt_cont⟩
  have hu₀_pos : 0 < u x₀ t₀ := lt_of_le_of_ne (hu_nn x₀ hx₀ t₀ ht₀) fun h0 ↦ hg0 (by
    have hmin : IsLocalMin (fun y ↦ u y t₀) x₀ :=
      eventually_of_mem (hΩ.mem_nhds hx₀) fun y hy ↦ le_of_eq_of_le h0.symm (hu_nn y hy t₀ ht₀)
    simp [gradient, hmin.fderiv_eq_zero])
  have hg₀_pos : 0 < ‖gradient (fun y ↦ u y t₀) x₀‖ := norm_pos_iff.2 hg0
  let c_u : ℝ := u x₀ t₀ / 2; let c_g : ℝ := ‖gradient (fun y ↦ u y t₀) x₀‖ / 2
  have hnhds : (Ω ×ˢ I ∩ {z | c_u ≤ u z.1 z.2 ∧ c_g ≤ ‖gradient (fun y ↦ u y z.2) z.1‖}) ∈
      𝓝 (x₀, t₀) := Filter.inter_mem ((hΩ.prod hI).mem_nhds ⟨hx₀, ht₀⟩)
    (((hu_cont.continuousAt ((hΩ.prod hI).mem_nhds ⟨hx₀, ht₀⟩)).eventually
      (Ici_mem_nhds (half_lt_self hu₀_pos))).and
    (((hg_cont.continuousAt ((hΩ.prod hI).mem_nhds ⟨hx₀, ht₀⟩)).norm).eventually
      (Ici_mem_nhds (half_lt_self hg₀_pos))))
  rw [nhds_prod_eq] at hnhds; obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 hnhds
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.nhds_basis_ball.mem_iff.1 hU
  obtain ⟨δ₁, hδ₁, hδ₁V⟩ := nhds_basis_Ioo_pos t₀ |>.mem_iff.1 hV
  let r₀ : ℝ := r₁ / 2; let δ₀ : ℝ := δ₁ / 2
  have hr₀ : 0 < r₀ := half_pos hr₁; have hδ₀ : 0 < δ₀ := half_pos hδ₁
  let K : Set (EuclideanSpace ℝ (Fin N) × ℝ) := closedBall x₀ r₀ ×ˢ Icc (t₀ - δ₀) (t₀ + δ₀)
  have hK_sub : K ⊆ Ω ×ˢ I ∩ {z | c_u ≤ u z.1 z.2 ∧ c_g ≤ ‖gradient (fun y ↦ u y z.2) z.1‖} :=
    fun ⟨y, t⟩ ⟨hy, ht⟩ ↦ hUV ⟨hr₁U (mem_ball.2 ((mem_closedBall.1 hy).trans_lt
      (half_lt_self hr₁))), hδ₁V ⟨by dsimp only [δ₀] at ht; linarith [ht.1],
        by dsimp only [δ₀] at ht; linarith [ht.2]⟩⟩
  have hK_prod : K ⊆ Ω ×ˢ I := hK_sub.trans inter_subset_left
  have hK_cpt : IsCompact K := (isCompact_closedBall x₀ r₀).prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(x₀, t₀), mem_closedBall_self hr₀.le, ⟨by linarith, by linarith⟩⟩
  obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn (hu_cont.mono hK_prod)
  obtain ⟨M₁, hM₁⟩ := hK_cpt.exists_bound_of_continuousOn (hg_cont.mono hK_prod)
  obtain ⟨M₂, hM₂⟩ := hK_cpt.exists_bound_of_continuousOn ((hf2_cont.mono hK_prod).norm)
  simp only [norm_norm] at hM₂
  obtain ⟨Mₜ, hMₜ⟩ := hK_cpt.exists_bound_of_continuousOn (hdt_cont.mono hK_prod)
  have hmemK : ∀ {y t}, y ∈ ball x₀ r₀ → t ∈ Ioo (t₀ - δ₀) (t₀ + δ₀) → (y, t) ∈ K :=
    fun hy ht ↦ ⟨ball_subset_closedBall hy, Ioo_subset_Icc_self ht⟩
  have hball_sub : ball x₀ r₀ ⊆ Ω := fun y hy ↦
    (@hK_prod (y, t₀) ⟨ball_subset_closedBall hy, ⟨by linarith, by linarith⟩⟩).1
  have hI_sub : Ioo (t₀ - δ₀) (t₀ + δ₀) ⊆ I := fun t ht ↦
    (@hK_prod (x₀, t) ⟨mem_closedBall_self hr₀.le, Ioo_subset_Icc_self ht⟩).2
  obtain ⟨T₀, hT₀_val⟩ : ∃ T₀ : ℝ≥0, (T₀ : ℝ) = 2 * δ₀ := ⟨⟨2 * δ₀, by positivity⟩, rfl⟩
  have hT₀ : (0 : ℝ) < T₀ := by rw [hT₀_val]; positivity
  let tₐ : ℝ := t₀ - δ₀
  obtain ⟨Φ, BΦ, LΦ, hΦ_cd, _, hΦ_bd, hΦ_lip, hΦ'_bd, hΦ'_lip, hΦ_eq⟩ :=
    exists_smooth_rpow_cutoff (half_pos hu₀_pos) (le_max_left c_u M₀) p
  obtain ⟨Ψ, BΨ, LΨ, hΨ_cd, hΨ_bd, hΨ_lip, hΨ'_bd, hΨ'_lip, hΨ_eq⟩ :=
    exists_smooth_norm_rpow_cutoff (E := EuclideanSpace ℝ (Fin N)) (half_pos hg₀_pos)
      (le_max_left c_g M₁) q
  let uₛ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun y s ↦ u y (tₐ + s)
  have hshift : ∀ {s}, s ∈ Ioo 0 (T₀ : ℝ) → tₐ + s ∈ Ioo (t₀ - δ₀) (t₀ + δ₀) := fun {s} hs ↦ by
    have hs2 : s < 2 * δ₀ := hT₀_val ▸ hs.2; exact ⟨by linarith [hs.1], by linarith⟩
  have hIoo_sub : Ioo 0 (T₀ : ℝ) ⊆ (fun s ↦ tₐ + s) ⁻¹' I := fun _ hs ↦ hI_sub (hshift hs)
  have huₛ_dt : ∀ y ∈ ball x₀ r₀, ContDiffOn ℝ 1 (uₛ y) (Ioo 0 (T₀ : ℝ)) := fun y hy ↦
    (hu_dt y (hball_sub hy)).comp (contDiff_const.add contDiff_id).contDiffOn fun _ hs ↦ hIoo_sub hs
  have huₛ_dt_eq : ∀ y ∈ ball x₀ r₀, ∀ s ∈ Ioo 0 (T₀ : ℝ), deriv (uₛ y) s = deriv (u y) (tₐ + s) :=
    fun y hy s hs ↦ by
      have hcomp := (((hu_dt y (hball_sub hy)).differentiableOn (by simp) _
        (hIoo_sub hs)).differentiableAt (hI.mem_nhds (hIoo_sub hs))).hasDerivAt.comp s
        ((hasDerivAt_id s).const_add tₐ)
      simpa [Function.comp_def, uₛ] using hcomp.deriv
  obtain ⟨u_ext, u_ext_H, Du_ext_H, hu_ext_cont, hu_ext_bdd, hu_ext_cd, hu_ext_dt,
    hu_ext_H_eq, hDu_ext_H_eq, hu_ext_eq⟩ := shifted_sol_holder_extension hr₀ hδ₀ hT₀_val
      (fun s hs ↦ (hu_cd (tₐ + s) (hIoo_sub hs)).mono hball_sub) huₛ_dt
      (hu_cont.comp (continuous_snd.prodMk (continuous_const.add continuous_fst)).continuousOn
        fun p hp ↦ ⟨hball_sub hp.2, hIoo_sub hp.1⟩)
      ((norm_nonneg _).trans (hM₀ _ hK_ne.some_mem)) ((norm_nonneg _).trans (hM₁ _ hK_ne.some_mem))
      ((norm_nonneg _).trans (hM₂ _ hK_ne.some_mem)) ((norm_nonneg _).trans (hMₜ _ hK_ne.some_mem))
      (fun y hy s hs ↦ hM₀ (y, _) (hmemK hy (hshift hs)))
      (fun y hy s hs ↦ by
        simpa only [uₛ, ← norm_gradient_eq_norm_fderiv] using hM₁ (y, _) (hmemK hy (hshift hs)))
      (fun y hy s hs ↦ hM₂ (y, _) (hmemK hy (hshift hs)))
      (fun y hy s hs ↦ by rw [huₛ_dt_eq y hy s hs]; exact hMₜ (y, _) (hmemK hy (hshift hs)))
  have huₛ_pde : ∀ y ∈ ball x₀ r₀, ∀ s ∈ Ioo 0 (T₀ : ℝ),
      deriv (uₛ y) s - Δ (fun z ↦ uₛ z s) y = Φ (uₛ y s) + M * Ψ (fderiv ℝ (fun z ↦ uₛ z s) y) :=
    fun y hy s hs ↦ by
      have hts := hshift hs
      have hcg1 : c_g ≤ ‖fderiv ℝ (fun z ↦ uₛ z s) y‖ := by
        simpa only [uₛ, ← norm_gradient_eq_norm_fderiv] using (hK_sub (hmemK hy hts)).2.2
      have hcg2 : ‖fderiv ℝ (fun z ↦ uₛ z s) y‖ ≤ max c_g M₁ := by
        simpa only [uₛ, ← norm_gradient_eq_norm_fderiv] using
          (hM₁ (y, _) (hmemK hy hts)).trans (le_max_right _ _)
      rw [(hΦ_eq _ ⟨(hK_sub (hmemK hy hts)).2.1, (le_abs_self _).trans
            ((hM₀ (y, _) (hmemK hy hts)).trans (le_max_right _ _))⟩).1,
        (hΨ_eq _ hcg1 hcg2).1, huₛ_dt_eq y hy s hs]
      dsimp only [uₛ]; rw [← norm_gradient_eq_norm_fderiv]
      exact hu_pde y (hball_sub hy) (tₐ + s) (hIoo_sub hs)
  obtain ⟨F₀, hW₀⟩ := duhamel_stage_zero hr₀ hδ₀ hT₀ hT₀_val hΦ_lip hΦ_bd hΨ_lip hΨ_bd
    u_ext_H Du_ext_H hu_ext_H_eq hDu_ext_H_eq hu_ext_cont hu_ext_bdd hu_ext_cd hu_ext_dt
    hu_ext_eq huₛ_pde
  obtain ⟨F₁, G₁, hG₁, hW₁⟩ := duhamel_stage_one hr₀ hδ₀ hT₀ hT₀_val hΦ_cd hΦ_lip hΦ_bd
    hΦ'_lip hΦ'_bd hΨ_cd hΨ_lip hΨ_bd hΨ'_lip hΨ'_bd F₀ hW₀ huₛ_pde
  obtain ⟨h3, h1, hdt_g⟩ := c31_of_duhamel_stage_one hT₀ hT₀_val rfl hδ₀ (fun x hx t ht ↦ by
    have ht_in : t ∈ I := hI_sub ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ((hu_dt x (hball_sub (ball_subset_ball (by linarith) hx))).differentiableOn (by simp) t
      ht_in).differentiableAt (hI.mem_nhds ht_in)) F₁ G₁ hG₁ hW₁
  exact ⟨r₀ / 4, by positivity, δ₀ / 4, by positivity,
    (ball_subset_ball (by linarith)).trans hball_sub,
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans hI_sub,
    fun x hx t ht ↦
      ⟨(half_pos hu₀_pos).trans_le
          (hK_sub (hmemK (ball_subset_ball (by linarith) hx)
            ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.1,
        norm_pos_iff.1 ((half_pos hg₀_pos).trans_le
          (hK_sub (hmemK (ball_subset_ball (by linarith) hx)
            ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.2)⟩,
    h3, h1, hdt_g⟩

end SchauderBootstrap

end Papers.arxiv_2408_02893
