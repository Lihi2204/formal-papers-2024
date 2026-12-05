/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Deterding, "Approximate Taylor
   theorem for analytic Lipschitz functions", arXiv:2408.02522,
   https://arxiv.org/abs/2408.02522, DOI: https://doi.org/10.1007/s00365-026-09752-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Holder.DeLeeuw
public import Papers.arxiv_2408_02522.AnalyticLittleHolder
public import Papers.arxiv_2408_02522.PointDerivation

import PaperLib.MeasureTheory.Measure.ComplexRieszMarkov
import PaperLib.Analysis.Complex.VitushkinApprox
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Topology.MetricSpace.Holder

/-!
# de Leeuw Representation of Bounded Point Derivations and Evaluation Formula

Formalization of Section 2 (lines 178–225) of Stephen Deterding,
*An Approximate Taylor Theorem for Analytic Lipschitz Functions* (`arXiv:2408.02522`):

1. **de Leeuw representing measure**: `exists_deLeeuw_pointDerivCLM` represents the
   `t`-th order bounded point derivation `pointDerivCLM` (`1 ≤ t`) via a complex Borel
   measure `μ` on `ℂ × ℂ` supported in `closure U ×ˢ closure U` with zero variation on
   `Set.diagonal ℂ` and on `{x} ×ˢ Set.univ`.
2. **Evaluation weight `c(y)`**: `evalWeightKernel`, `evalWeight`, and
   `evalWeight_eq_zero_of_notMem_closure` showing `c(y) = 0` outside `closure U`.
3. **Evaluation representation (Theorem 1)**: `evalRepKernel` and the integral
   representation formulas `integral_rep_of_boundedPointDerivation_of_mem_open` (`y ∈ U`)
   and `integral_rep_of_boundedPointDerivation` (`y ∈ ℂ \ {x}` under Set 1 and Set 3
   integrability).

## Main declarations

* `exists_deLeeuw_pointDerivCLM`: representing complex measure on `closure U ×ˢ closure U`
  with vanishing diagonal and `{x} ×ˢ Set.univ` variation.
* `evalWeightKernel`, `evalWeight`, `evalRepKernel`,
  `evalWeight_eq_zero_of_notMem_closure`: the weight `c(y)` and representation kernel.
* `integral_rep_of_boundedPointDerivation_of_mem_open`: evaluation representation at
  interior points `y ∈ U` when `μ` is supported on `frontier U ×ˢ frontier U`.
* `integral_rep_of_boundedPointDerivation`: evaluation representation at general points
  `y ∈ ℂ \ {x}` satisfying Set 1 and Set 3 integrability.

## Source correspondence

* `main.tex` (`Section 2`, lines 178–225):
  `exists_deLeeuw_pointDerivCLM`, `evalWeight`,
  `integral_rep_of_boundedPointDerivation_of_mem_open`,
  `integral_rep_of_boundedPointDerivation`.

## Formalization notes

* The proof of Theorem 1 (`main.tex:207`) asserts that `(f z - f y) / (z - y) ∈ A_α(U)` for
  every `f ∈ A_α(U)` and `y ∈ ℂ`. This holds for `y ∈ U` (used in
  `integral_rep_of_boundedPointDerivation_of_mem_open`) but can fail when `y ∈ frontier U`
  (see `ErrataCounterexamples.lean`). For general `y ∈ ℂ \ {x}`,
  `integral_rep_of_boundedPointDerivation` establishes the formula under the Set 1 and
  Set 3 integrability conditions using Vitushkin localization around `y`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Nat BoundedContinuousFunction

namespace Papers.arxiv_2408_02522

/-! ### 1. de Leeuw representation of `pointDerivCLM` -/

section DeLeeuwRep

/-- Every `t`-th order bounded point derivation (`1 ≤ t`) on `AnalyticLittleHolder U α` at
`x ∈ frontier U` is represented by a complex Borel measure `μ` on `ℂ × ℂ` supported on
`closure U ×ˢ closure U` with `μ.variation (Set.diagonal ℂ) = 0` and
`μ.variation ({x} ×ˢ Set.univ) = 0`. -/
theorem exists_deLeeuw_pointDerivCLM {U : Set ℂ} (hUop : IsOpen U)
    (hUbd : Bornology.IsBounded U) (hUne : U.Nonempty) {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α < 1) {x : ℂ} (hx : x ∈ frontier U) {t : ℕ} (ht1 : 1 ≤ t)
    (ht : AdmitsBoundedPointDerivationAt U α x t) :
    ∃ μ : ComplexMeasure (ℂ × ℂ),
      μ.variation (closure U ×ˢ closure U)ᶜ = 0 ∧
      μ.variation (Set.diagonal ℂ) = 0 ∧
      μ.variation ({x} ×ˢ Set.univ) = 0 ∧
      ∀ f : AnalyticLittleHolder U α,
        pointDerivCLM hUop hUne hα0 hα1 hx ht f =
          ∫ᵛ p, HolderSpace.diffQuotKernel α (f.evalClosure hα0) p
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  have hK_cpt : CompactSpace (closure U) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hUbd.closure)
  let L₀ := pointDerivCLM hUop hUne hα0 hα1 hx ht
  let embed : AnalyticLittleHolder U α →L[ℝ]
      TauCeti.HolderSpace.littleHolder α (closure U) ℂ :=
    LinearMap.mkContinuous
      { toFun f := ⟨HolderSpace.denseExtend hα0 U f.toHolder,
          f.evalClosure_mem_littleHolder hα0⟩
        map_add' f g := by
          apply Subtype.ext
          rw [Submodule.coe_add]
          dsimp only
          rw [AnalyticLittleHolder.toHolder_add, map_add]
        map_smul' r f := by
          apply Subtype.ext
          rw [RingHom.id_apply, SetLike.val_smul]
          dsimp only
          have hr : (r • f).toHolder = r • f.toHolder := by
            ext z; simp [TauCeti.HolderSpace.smul_apply]
          rw [hr, map_smul] }
      1 fun f ↦ by
        rw [one_mul]
        change ‖HolderSpace.denseExtend hα0 U f.toHolder‖ ≤ ‖f‖
        rw [(HolderSpace.denseExtend hα0 U).norm_map f.toHolder,
          AnalyticLittleHolder.norm_def]
  have hnorm_embed : ∀ f : AnalyticLittleHolder U α, ‖embed f‖ = ‖f‖ := fun f ↦ by
    change ‖HolderSpace.denseExtend hα0 U f.toHolder‖ = ‖f‖
    rw [(HolderSpace.denseExtend hα0 U).norm_map f.toHolder,
      AnalyticLittleHolder.norm_def]
  have hembed_inj : Function.Injective embed := fun f g hfg ↦ by
    have hnorm0 : ‖f - g‖ = 0 := by
      rw [← hnorm_embed (f - g), map_sub, hfg, sub_self, norm_zero]
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  let S : Submodule ℝ (TauCeti.HolderSpace.littleHolder α (closure U) ℂ) :=
    LinearMap.range embed.toLinearMap
  let psi : S →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun y := L₀ (Classical.choose y.2)
        map_add' y₁ y₂ := by
          have hy₁ : embed (Classical.choose y₁.2) = y₁.1 := Classical.choose_spec y₁.2
          have hy₂ : embed (Classical.choose y₂.2) = y₂.1 := Classical.choose_spec y₂.2
          have hy₁₂ : embed (Classical.choose (y₁ + y₂).2) = (y₁ + y₂).1 :=
            Classical.choose_spec (y₁ + y₂).2
          have heq : Classical.choose (y₁ + y₂).2 =
              Classical.choose y₁.2 + Classical.choose y₂.2 := by
            apply hembed_inj
            rw [map_add, hy₁, hy₂, hy₁₂, Submodule.coe_add]
          rw [heq, map_add]
        map_smul' r y := by
          have hy : embed (Classical.choose y.2) = y.1 := Classical.choose_spec y.2
          have hry : embed (Classical.choose (r • y).2) = (r • y).1 :=
            Classical.choose_spec (r • y).2
          have heq : Classical.choose (r • y).2 = r • Classical.choose y.2 := by
            apply hembed_inj
            rw [map_smul, hy, hry, SetLike.val_smul]
          rw [heq, RingHom.id_apply]
          exact (L₀.restrictScalars ℝ).map_smul r (Classical.choose y.2) }
      ‖L₀‖ fun y ↦ by
        have hy : embed (Classical.choose y.2) = y.1 := Classical.choose_spec y.2
        calc ‖L₀ (Classical.choose y.2)‖ ≤ ‖L₀‖ * ‖Classical.choose y.2‖ := L₀.le_opNorm _
          _ = ‖L₀‖ * ‖embed (Classical.choose y.2)‖ := by rw [hnorm_embed]
          _ = ‖L₀‖ * ‖y‖ := by rw [hy, Submodule.norm_coe]
  let psiRe : StrongDual ℝ S := Complex.reCLM.comp psi
  obtain ⟨Φℝ, hΦℝ_ext, _⟩ := exists_extension_norm_eq S psiRe
  let mulI : TauCeti.HolderSpace.littleHolder α (closure U) ℂ →
      TauCeti.HolderSpace.littleHolder α (closure U) ℂ := fun g ↦
    ⟨TauCeti.HolderSpace.const Complex.I * g.1,
      HolderSpace.const_mul_mem_littleHolder Complex.I g.2⟩
  let L : TauCeti.HolderSpace.littleHolder α (closure U) ℂ →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun g := (Φℝ g : ℂ) - Complex.I * (Φℝ (mulI g) : ℂ)
        map_add' g₁ g₂ := by
          have hadd : mulI (g₁ + g₂) = mulI g₁ + mulI g₂ := Subtype.ext (by
            change TauCeti.HolderSpace.const Complex.I * (g₁.1 + g₂.1) =
              TauCeti.HolderSpace.const Complex.I * g₁.1 +
                TauCeti.HolderSpace.const Complex.I * g₂.1
            exact mul_add _ _ _)
          simp only [hadd, map_add, Complex.ofReal_add]
          ring
        map_smul' r g := by
          have hsmul : mulI (r • g) = r • mulI g := Subtype.ext (by
            ext z
            simp [mulI, TauCeti.HolderSpace.const_apply, Complex.real_smul, mul_left_comm])
          simp only [hsmul, map_smul, smul_eq_mul, RingHom.id_apply, Complex.real_smul,
            Complex.ofReal_mul]
          ring }
      (2 * ‖Φℝ‖) fun g ↦ by
        have h1 : ‖(Φℝ g : ℂ)‖ ≤ ‖Φℝ‖ * ‖g‖ := by
          simpa [Complex.norm_real] using Φℝ.le_opNorm g
        have hmulI_norm : ‖mulI g‖ ≤ ‖g‖ := by
          change ‖TauCeti.HolderSpace.const Complex.I * g.1‖ ≤ ‖g.1‖
          refine (norm_mul_le _ _).trans ?_
          have hI1 : ‖(TauCeti.HolderSpace.const Complex.I :
              TauCeti.HolderSpace α (closure U) ℂ)‖ ≤ 1 := by
            simpa using TauCeti.HolderSpace.norm_const_le
              (α := α) (X := closure U) Complex.I
          exact (mul_le_of_le_one_left (norm_nonneg _) hI1)
        have h2 : ‖Complex.I * (Φℝ (mulI g) : ℂ)‖ ≤ ‖Φℝ‖ * ‖g‖ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
          exact (Φℝ.le_opNorm (mulI g)).trans (mul_le_mul_of_nonneg_left hmulI_norm (norm_nonneg _))
        calc ‖(Φℝ g : ℂ) - Complex.I * (Φℝ (mulI g) : ℂ)‖
            ≤ ‖(Φℝ g : ℂ)‖ + ‖Complex.I * (Φℝ (mulI g) : ℂ)‖ := norm_sub_le _ _
          _ ≤ ‖Φℝ‖ * ‖g‖ + ‖Φℝ‖ * ‖g‖ := add_le_add h1 h2
          _ = 2 * ‖Φℝ‖ * ‖g‖ := by ring
  have hI : ∀ g : TauCeti.HolderSpace.littleHolder α (closure U) ℂ,
      L ⟨TauCeti.HolderSpace.const Complex.I * g.1,
        HolderSpace.const_mul_mem_littleHolder Complex.I g.2⟩ = Complex.I * L g := by
    intro g
    have hmulII : mulI (mulI g) = -g := Subtype.ext (by
      ext z
      simp [mulI, TauCeti.HolderSpace.const_apply, ← mul_assoc])
    change (Φℝ (mulI g) : ℂ) - Complex.I * (Φℝ (mulI (mulI g)) : ℂ) =
      Complex.I * ((Φℝ g : ℂ) - Complex.I * (Φℝ (mulI g) : ℂ))
    rw [hmulII, map_neg, Complex.ofReal_neg]
    calc (Φℝ (mulI g) : ℂ) - Complex.I * -(Φℝ g : ℂ)
        = Complex.I * (Φℝ g : ℂ) + (Φℝ (mulI g) : ℂ) := by ring
      _ = Complex.I * ((Φℝ g : ℂ) - Complex.I * (Φℝ (mulI g) : ℂ)) := by
          rw [mul_sub, ← mul_assoc, Complex.I_mul_I]; ring
  have hL_embed : ∀ f : AnalyticLittleHolder U α, L (embed f) = L₀ f := fun f ↦ by
    have hfS : embed f ∈ S := ⟨f, rfl⟩
    have hIf : mulI (embed f) = embed (Complex.I • f) := Subtype.ext (by
      change TauCeti.HolderSpace.const Complex.I *
          HolderSpace.denseExtend hα0 U f.toHolder =
        HolderSpace.denseExtend hα0 U (Complex.I • f).toHolder
      rw [AnalyticLittleHolder.toHolder_smul, HolderSpace.denseExtend_const_mul])
    have hIfS : embed (Complex.I • f) ∈ S := ⟨Complex.I • f, rfl⟩
    have hφ_apply : ∀ (h : AnalyticLittleHolder U α) (hh : embed h ∈ S),
        psi ⟨embed h, hh⟩ = L₀ h := fun h hh ↦ by
      change L₀ (Classical.choose hh) = L₀ h
      have hch : Classical.choose hh = h := hembed_inj (Classical.choose_spec hh)
      rw [hch]
    have h1 : Φℝ (embed f) = (L₀ f).re := by
      have h := hΦℝ_ext ⟨embed f, hfS⟩
      change Φℝ (embed f) = (psi ⟨embed f, hfS⟩).re at h
      rwa [hφ_apply f hfS] at h
    have h2 : Φℝ (mulI (embed f)) = (Complex.I * L₀ f).re := by
      rw [hIf]
      have h := hΦℝ_ext ⟨embed (Complex.I • f), hIfS⟩
      change Φℝ (embed (Complex.I • f)) = (psi ⟨embed (Complex.I • f), hIfS⟩).re at h
      rw [hφ_apply (Complex.I • f) hIfS, L₀.map_smul, smul_eq_mul] at h
      exact h
    change (Φℝ (embed f) : ℂ) - Complex.I * (Φℝ (mulI (embed f)) : ℂ) = L₀ f
    rw [h1, h2]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have h1_embed : embed 1 =
      ⟨(1 : TauCeti.HolderSpace α (closure U) ℂ), by
        rw [TauCeti.HolderSpace.mem_littleHolder_iff,
          ← TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff]
        exact (TauCeti.HolderSpace.littleHolderSubalgebra α (closure U) ℂ).one_mem⟩ :=
    Subtype.ext (by
      change HolderSpace.denseExtend hα0 U (1 : AnalyticLittleHolder U α).toHolder = 1
      rw [AnalyticLittleHolder.toHolder_one, HolderSpace.denseExtend_one])
  have h1 : L ⟨(1 : TauCeti.HolderSpace α (closure U) ℂ), by
      rw [TauCeti.HolderSpace.mem_littleHolder_iff,
        ← TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff]
      exact (TauCeti.HolderSpace.littleHolderSubalgebra α (closure U) ℂ).one_mem⟩ = 0 := by
    rw [← h1_embed, hL_embed 1]
    exact pointDerivCLM_one_eq_zero hUop hUne hα0 hα1 hx ht ht1
  obtain ⟨μ₀, hμ₀_diag, hμ₀_axis, hμ₀_rep⟩ :=
    HolderSpace.exists_deLeeuw_kernel_representation L hI ⟨x, frontier_subset_closure hx⟩ h1
  let ι : (closure U) × (closure U) → ℂ × ℂ := Prod.map Subtype.val Subtype.val
  have hι_meas : Measurable ι := measurable_subtype_coe.prodMap measurable_subtype_coe
  have hι_cl : IsClosedEmbedding ι :=
    ⟨⟨IsInducing.subtypeVal.prodMap IsInducing.subtypeVal,
      Subtype.val_injective.prodMap Subtype.val_injective⟩, by
      rw [Set.range_prodMap, Subtype.range_coe_subtype]
      exact isClosed_closure.prod isClosed_closure⟩
  let μ : ComplexMeasure (ℂ × ℂ) := μ₀.map ι
  refine ⟨μ, ?_, ?_, ?_, fun f ↦ ?_⟩
  · exact ComplexMeasure.variation_map_compl_eq_zero μ₀ hι_meas
      (isClosed_closure.prod isClosed_closure).measurableSet fun p ⟨q, hq⟩ ↦ by
        rw [← hq]; exact ⟨q.1.2, q.2.2⟩
  · refine le_antisymm ?_ zero_le
    calc μ.variation (Set.diagonal ℂ)
        ≤ (μ₀.variation.map ι) (Set.diagonal ℂ) := VectorMeasure.variation_map_le _
      _ = μ₀.variation (ι ⁻¹' Set.diagonal ℂ) := Measure.map_apply hι_meas measurableSet_diagonal
      _ = μ₀.variation (Set.diagonal (closure U)) := by
          congr 1; ext q; simp [ι, Set.mem_diagonal_iff, Subtype.ext_iff]
      _ = 0 := hμ₀_diag
  · refine le_antisymm ?_ zero_le
    calc μ.variation ({x} ×ˢ Set.univ)
        ≤ (μ₀.variation.map ι) ({x} ×ˢ Set.univ) := VectorMeasure.variation_map_le _
      _ = μ₀.variation (ι ⁻¹' ({x} ×ˢ Set.univ)) :=
          Measure.map_apply hι_meas ((measurableSet_singleton x).prod MeasurableSet.univ)
      _ = μ₀.variation ({⟨x, frontier_subset_closure hx⟩} ×ˢ Set.univ) := by
          congr 1; ext q; simp [ι, Subtype.ext_iff]
      _ = 0 := hμ₀_axis
  · rw [← hL_embed f, hμ₀_rep (embed f)]
    change _ = ∫ᵛ p, HolderSpace.diffQuotKernel α (f.evalClosure hα0) p
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ₀.map ι]
    rw [hι_cl.integral_map_vectorMeasure]
    congr 1
    ext q
    have hq1 : f.evalClosure hα0 q.1.1 = (embed f).1 q.1 :=
      f.evalClosure_eq_of_eqOn hα0
        (fun hw ↦ HolderSpace.denseExtend_apply_mem hα0 U f.toHolder hw) q.1.2
    have hq2 : f.evalClosure hα0 q.2.1 = (embed f).1 q.2 :=
      f.evalClosure_eq_of_eqOn hα0
        (fun hw ↦ HolderSpace.denseExtend_apply_mem hα0 U f.toHolder hw) q.2.2
    by_cases hq : q.1 = q.2
    · have hq'' : q = (q.1, q.1) := Prod.ext rfl hq.symm
      rw [hq'', HolderSpace.diffQuotKernel_self]
      simp [ι]
    · have hq_val : q.1.1 ≠ q.2.1 := fun h ↦ hq (Subtype.ext h)
      change HolderSpace.diffQuotKernel α ((embed f).1 : closure U → ℂ) (q.1, q.2) =
        HolderSpace.diffQuotKernel α (f.evalClosure hα0) (q.1.1, q.2.1)
      rw [HolderSpace.diffQuotKernel_of_ne hq,
        HolderSpace.diffQuotKernel_of_ne hq_val, hq1, hq2, Subtype.dist_eq]

end DeLeeuwRep

/-! ### 2. Evaluation weight `c(y)` and vanishing off `closure U` -/

section EvalWeight

/-- The difference-quotient kernel defining `c(y)`:
`((z - x)^(t + 1) (z - y)⁻¹ - (w - x)^(t + 1) (w - y)⁻¹) / |z - w|^α` off the diagonal and `0` on
the diagonal. -/
def evalWeightKernel (α : ℝ≥0) (x y : ℂ) (t : ℕ) (p : ℂ × ℂ) : ℂ :=
  @ite ℂ (p.1 = p.2) (Classical.propDecidable _) 0
    (((p.1 - x) ^ (t + 1) * (p.1 - y)⁻¹ - (p.2 - x) ^ (t + 1) * (p.2 - y)⁻¹) /
      ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ))

theorem evalWeightKernel_def (α : ℝ≥0) (x y : ℂ) (t : ℕ) (p : ℂ × ℂ) :
    evalWeightKernel α x y t p =
      @ite ℂ (p.1 = p.2) (Classical.propDecidable _) 0
        (((p.1 - x) ^ (t + 1) * (p.1 - y)⁻¹ - (p.2 - x) ^ (t + 1) * (p.2 - y)⁻¹) /
          ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ)) := by
  rw [evalWeightKernel]

@[simp]
theorem evalWeightKernel_self (α : ℝ≥0) (x y : ℂ) (t : ℕ) (z : ℂ) :
    evalWeightKernel α x y t (z, z) = 0 := by
  simp [evalWeightKernel_def]

theorem evalWeightKernel_of_ne (α : ℝ≥0) (x y : ℂ) (t : ℕ) {z w : ℂ} (hzw : z ≠ w) :
    evalWeightKernel α x y t (z, w) =
      ((z - x) ^ (t + 1) * (z - y)⁻¹ - (w - x) ^ (t + 1) * (w - y)⁻¹) /
        ((dist z w ^ (α : ℝ) : ℝ) : ℂ) := by
  simp [evalWeightKernel_def, hzw]

/-- The evaluation weight `c(y)` attached to a complex measure `μ` on `ℂ × ℂ`. -/
def evalWeight (μ : ComplexMeasure (ℂ × ℂ)) (α : ℝ≥0) (x y : ℂ) (t : ℕ) : ℂ :=
  ∫ᵛ p, evalWeightKernel α x y t p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

theorem evalWeight_def (μ : ComplexMeasure (ℂ × ℂ)) (α : ℝ≥0) (x y : ℂ) (t : ℕ) :
    evalWeight μ α x y t =
      ∫ᵛ p, evalWeightKernel α x y t p ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [evalWeight]

/-- The evaluation representation kernel for `f : ℂ → ℂ`:
`((z - x)^(t + 1) (z - y)⁻¹ f(z) - (w - x)^(t + 1) (w - y)⁻¹ f(w)) / |z - w|^α` off the diagonal
and `0` on the diagonal. -/
def evalRepKernel (α : ℝ≥0) (x y : ℂ) (t : ℕ) (f : ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  @ite ℂ (p.1 = p.2) (Classical.propDecidable _) 0
    (((p.1 - x) ^ (t + 1) * (p.1 - y)⁻¹ * f p.1 -
      (p.2 - x) ^ (t + 1) * (p.2 - y)⁻¹ * f p.2) /
      ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ))

theorem evalRepKernel_def (α : ℝ≥0) (x y : ℂ) (t : ℕ) (f : ℂ → ℂ) (p : ℂ × ℂ) :
    evalRepKernel α x y t f p =
      @ite ℂ (p.1 = p.2) (Classical.propDecidable _) 0
        (((p.1 - x) ^ (t + 1) * (p.1 - y)⁻¹ * f p.1 -
          (p.2 - x) ^ (t + 1) * (p.2 - y)⁻¹ * f p.2) /
          ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ)) := by
  rw [evalRepKernel]

@[simp]
theorem evalRepKernel_self (α : ℝ≥0) (x y : ℂ) (t : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    evalRepKernel α x y t f (z, z) = 0 := by
  simp [evalRepKernel_def]

theorem evalRepKernel_of_ne (α : ℝ≥0) (x y : ℂ) (t : ℕ) (f : ℂ → ℂ) {z w : ℂ} (hzw : z ≠ w) :
    evalRepKernel α x y t f (z, w) =
      ((z - x) ^ (t + 1) * (z - y)⁻¹ * f z - (w - x) ^ (t + 1) * (w - y)⁻¹ * f w) /
        ((dist z w ^ (α : ℝ) : ℝ) : ℂ) := by
  simp [evalRepKernel_def, hzw]

private lemma iteratedDeriv_sub_pow_succ_mul_inv (t : ℕ) {x y : ℂ} (hxy : x ≠ y) :
    iteratedDeriv t (fun z : ℂ ↦ (z - x) ^ (t + 1) * (z - y)⁻¹) x = 0 := by
  have hpow : ContDiffAt ℂ t (fun z : ℂ ↦ (z - x) ^ (t + 1)) x :=
    (contDiffAt_id.sub contDiffAt_const).pow (t + 1)
  have hinv : ContDiffAt ℂ t (fun z : ℂ ↦ (z - y)⁻¹) x :=
    (contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.2 hxy)
  rw [iteratedDeriv_fun_mul hpow hinv]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hit : i < t + 1 := Nat.lt_succ_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hcomp := congrFun (iteratedDeriv_comp_sub_const i (fun w : ℂ ↦ w ^ (t + 1)) x) x
  have hder : iteratedDeriv i (fun z : ℂ ↦ (z - x) ^ (t + 1)) x = 0 := by
    rw [show iteratedDeriv i (fun z : ℂ ↦ (z - x) ^ (t + 1)) x =
      iteratedDeriv i (fun w : ℂ ↦ w ^ (t + 1)) (x - x) from hcomp, sub_self,
      iteratedDeriv_pow, zero_pow (Nat.sub_ne_zero_iff_lt.2 hit), mul_zero]
  rw [hder, mul_zero, zero_mul]

/-- If `μ` is supported in `closure U ×ˢ closure U` and represents `pointDerivCLM` of order `t`
at `x ∈ frontier U`, then `evalWeight μ α x y t = 0` for every `y ∉ closure U`. -/
theorem evalWeight_eq_zero_of_notMem_closure {U : Set ℂ} (hUop : IsOpen U)
    (hUbd : Bornology.IsBounded U) (hUne : U.Nonempty) {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α < 1) {x : ℂ} (hx : x ∈ frontier U) {t : ℕ}
    (ht : AdmitsBoundedPointDerivationAt U α x t) {μ : ComplexMeasure (ℂ × ℂ)}
    (hsupp : μ.variation (closure U ×ˢ closure U)ᶜ = 0)
    (hrep : ∀ f : AnalyticLittleHolder U α,
      pointDerivCLM hUop hUne hα0 hα1 hx ht f =
        ∫ᵛ p, HolderSpace.diffQuotKernel α (f.evalClosure hα0) p
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ])
    {y : ℂ} (hy : y ∉ closure U) :
    evalWeight μ α x y t = 0 := by
  have hxy : x ≠ y := fun h ↦ hy (h ▸ frontier_subset_closure hx)
  have hdist_pos : ∃ r > 0, ∀ z ∈ closure U, r ≤ ‖z - y‖ := by
    have hmem : (closure U)ᶜ ∈ 𝓝 y := isClosed_closure.isOpen_compl.mem_nhds hy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl y
      (mem_of_mem_nhds hmem)
    refine ⟨r, hr, fun z hz ↦ ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    exact hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev z y] using hlt) hz
  obtain ⟨r, hr_pos, hr_le⟩ := hdist_pos
  let invK : closure U → ℂ := fun z ↦ (z.1 - y)⁻¹
  have hinvK_bd : ∀ z : closure U, ‖invK z‖ ≤ r⁻¹ := fun z ↦ by
    rw [norm_inv]
    exact inv_anti₀ hr_pos (hr_le z.1 z.2)
  have hinvK_lip : LipschitzWith (⟨r⁻¹ ^ 2, by positivity⟩ : ℝ≥0) invK :=
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      have hz₁ : z₁.1 - y ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le (hr_le z₁.1 z₁.2))
      have hz₂ : z₂.1 - y ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le (hr_le z₂.1 z₂.2))
      have hid : invK z₁ - invK z₂ = (z₂.1 - z₁.1) / ((z₁.1 - y) * (z₂.1 - y)) := by
        dsimp only [invK]; field_simp; ring
      rw [hid, norm_div, norm_mul, norm_sub_rev z₂.1 z₁.1, div_eq_mul_inv]
      calc ‖z₁.1 - z₂.1‖ * (‖z₁.1 - y‖ * ‖z₂.1 - y‖)⁻¹
          ≤ ‖z₁.1 - z₂.1‖ * (r * r)⁻¹ := by
              gcongr
              · exact hr_le z₁.1 z₁.2
              · exact hr_le z₂.1 z₂.2
        _ = r⁻¹ ^ 2 * ‖z₁.1 - z₂.1‖ := by ring
  have hinvK_hol : HolderWith (⟨r⁻¹ ^ 2, by positivity⟩ + 2 * ⟨r⁻¹, by positivity⟩) α invK := by
    have h := (hinvK_lip.lipschitzOnWith (s := Set.univ)).holderOnWith_of_norm_le
      (M := ⟨r⁻¹, by positivity⟩) (fun z _ ↦ hinvK_bd z) hα1.le
    simpa using holderOnWith_univ.1 h
  let invU : U → ℂ := fun z ↦ (z.1 - y)⁻¹
  have hinvU_bd : ∀ z : U, ‖invU z‖ ≤ r⁻¹ := fun z ↦ hinvK_bd ⟨z.1, subset_closure z.2⟩
  have hinvU_lip : LipschitzWith (⟨r⁻¹ ^ 2, by positivity⟩ : ℝ≥0) invU :=
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦
      hinvK_lip.dist_le_mul ⟨z₁.1, subset_closure z₁.2⟩ ⟨z₂.1, subset_closure z₂.2⟩
  have hinvU_hol : HolderWith (⟨r⁻¹ ^ 2, by positivity⟩ + 2 * ⟨r⁻¹, by positivity⟩) α invU := by
    have h := (hinvU_lip.lipschitzOnWith (s := Set.univ)).holderOnWith_of_norm_le
      (M := ⟨r⁻¹, by positivity⟩) (fun z _ ↦ hinvU_bd z) hα1.le
    simpa using holderOnWith_univ.1 h
  let invUH : TauCeti.HolderSpace α U ℂ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction
      (.ofNormedAddCommGroup invU
        ((continuous_subtype_val.sub continuous_const).inv₀ fun z ↦
          norm_pos_iff.mp (hr_pos.trans_le (hr_le z.1 (subset_closure z.2))))
        r⁻¹ hinvU_bd)
      (by simpa [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hinvU_hol.memHolder)
  let invA : AnalyticLittleHolder U α :=
    ⟨invUH, by
      rw [TauCeti.HolderSpace.mem_littleHolder_iff]
      have hcoe : (invUH : U → ℂ) = invU := funext fun z ↦ by simp [invUH]
      rw [hcoe]
      exact hinvU_lip.memLittleHolder hα1, by
      have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (z - y)⁻¹) U :=
        (differentiableOn_id.sub (differentiableOn_const y)).inv fun z hz ↦
          norm_pos_iff.mp (hr_pos.trans_le (hr_le z (subset_closure hz)))
      refine hdiff.congr fun z hz ↦ ?_
      simp [invUH, invU, dite_eq_left hz]⟩
  let hA : AnalyticLittleHolder U α := AnalyticLittleHolder.subPow hUbd α hα1 x (t + 1) * invA
  have hinv_cl : ∀ {z : ℂ} (hz : z ∈ closure U), invA.evalClosure hα0 z = (z - y)⁻¹ := by
    intro z hz
    let invKH : TauCeti.HolderSpace α (closure U) ℂ :=
      TauCeti.HolderSpace.ofBoundedContinuousFunction
        (.ofNormedAddCommGroup invK
          ((continuous_subtype_val.sub continuous_const).inv₀ fun w ↦
            norm_pos_iff.mp (hr_pos.trans_le (hr_le w.1 w.2)))
          r⁻¹ hinvK_bd)
        (by simpa [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hinvK_hol.memHolder)
    have hcl : ∀ {w : ℂ} (hw : w ∈ U),
        invKH ⟨w, subset_closure hw⟩ = invA ⟨w, hw⟩ := fun {w} hw ↦ by
      change invKH ⟨w, subset_closure hw⟩ = invUH ⟨w, hw⟩
      simp [invKH, invK, invUH, invU]
    rw [invA.evalClosure_eq_of_eqOn hα0 hcl hz]
    simp [invKH, invK]
  have hh_cl : ∀ {z : ℂ} (hz : z ∈ closure U),
      hA.evalClosure hα0 z = (z - x) ^ (t + 1) * (z - y)⁻¹ := fun hz ↦ by
    simp [hA, AnalyticLittleHolder.evalClosure_mul,
      AnalyticLittleHolder.subPow_evalClosure hUbd hα0 hα1 x (t + 1) hz, hinv_cl hz]
  have hL_zero : pointDerivCLM hUop hUne hα0 hα1 hx ht hA = 0 := by
    have hUV : U ∪ {x} ⊆ ({y} : Set ℂ)ᶜ := fun z hz ↦ by
      rcases hz with hzU | rfl
      · exact fun heq ↦ hy (heq ▸ subset_closure hzU)
      · exact hxy
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (z - x) ^ (t + 1) * (z - y)⁻¹)
        ({y} : Set ℂ)ᶜ :=
      (by fun_prop : DifferentiableOn ℂ (fun z : ℂ ↦ (z - x) ^ (t + 1)) ({y} : Set ℂ)ᶜ).mul
        ((differentiableOn_id.sub (differentiableOn_const y)).inv fun z hz ↦ sub_ne_zero.2 hz)
    rw [pointDerivCLM_eq_iteratedDeriv hUop hUne hα0 hα1 hx ht hA isClosed_singleton.isOpen_compl
      hUV hdiff fun z ↦ by
        simp [hA, AnalyticLittleHolder.mul_apply, AnalyticLittleHolder.subPow_apply,
          invA, invUH, invU]]
    exact iteratedDeriv_sub_pow_succ_mul_inv t hxy
  have hae : evalWeightKernel α x y t =ᵐ[μ.variation]
      HolderSpace.diffQuotKernel α (hA.evalClosure hα0) := by
    filter_upwards [compl_mem_ae_iff.2 hsupp] with p hp
    simp only [compl_compl, Set.mem_prod] at hp
    by_cases h12 : p.1 = p.2
    · have hp' : p = (p.1, p.1) := Prod.ext rfl h12.symm
      rw [hp', evalWeightKernel_self, HolderSpace.diffQuotKernel_self]
    · have hp_mk : p = (p.1, p.2) := Prod.ext rfl rfl
      rw [hp_mk, evalWeightKernel_of_ne α x y t h12,
        HolderSpace.diffQuotKernel_of_ne h12, hh_cl hp.1, hh_cl hp.2]
  rw [evalWeight_def, VectorMeasure.integral_congr_ae hae, ← hrep hA, hL_zero]

end EvalWeight

/-! ### 3. Evaluation representation (Theorem 1) -/

section YRep

private lemma dslope_mem_littleHolder {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (F : TauCeti.HolderSpace α ℂ ℂ) (hF : F ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ)
    (y : ℂ) {V : Set ℂ} (hV : IsOpen V) (hyV : y ∈ V)
    (hFV : DifferentiableOn ℂ (F : ℂ → ℂ) V) :
    ∃ H : TauCeti.HolderSpace α ℂ ℂ,
      (H : ℂ → ℂ) = dslope (F : ℂ → ℂ) y ∧
      H ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ ∧
      DifferentiableOn ℂ (H : ℂ → ℂ) V := by
  let g : ℂ → ℂ := dslope (F : ℂ → ℂ) y
  have hg_anV : AnalyticOnNhd ℂ g V := (hFV.analyticOnNhd hV).dslope y
  have hg_diffV : DifferentiableOn ℂ g V := hg_anV.differentiableOn
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.1 hV y hyV
  have hcb_ball : closedBall y (3 * r / 4) ⊆ ball y r :=
    closedBall_subset_ball (by linarith)
  have hcb_V : closedBall y (3 * r / 4) ⊆ V := hcb_ball.trans hball
  have hg_cd : ContDiffOn ℝ 1 g (ball y r) :=
    ((hg_anV.mono hball).contDiffOn isOpen_ball.uniqueDiffOn).restrict_scalars ℝ
  have hfderiv_cont : ContinuousOn (fun z ↦ ‖fderiv ℝ g z‖₊) (closedBall y (3 * r / 4)) :=
    ((hg_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).mono hcb_ball).nnNorm
  obtain ⟨z₀, _, hz₀_max⟩ := (isCompact_closedBall y (3 * r / 4)).exists_isMaxOn
    (nonempty_closedBall.2 (by positivity)) hfderiv_cont
  let L₀ : ℝ≥0 := ‖fderiv ℝ g z₀‖₊
  have hg_lip : LipschitzOnWith L₀ g (closedBall y (3 * r / 4)) :=
    (convex_closedBall y (3 * r / 4)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z hz ↦ (hg_diffV.differentiableAt (hV.mem_nhds (hcb_V hz))).restrictScalars ℝ)
      (fun z hz ↦ hz₀_max hz)
  let M : ℝ := max (‖g y‖ + (L₀ : ℝ) * (3 * r / 4)) ((r / 2)⁻¹ * (2 * ‖F‖))
  have hM : 0 ≤ M := le_max_of_le_left (by positivity)
  have hg_bd : ∀ z : ℂ, ‖g z‖ ≤ M := fun z ↦ by
    by_cases hz : z ∈ closedBall y (3 * r / 4)
    · have hd := hg_lip.dist_le_mul z hz y (mem_closedBall_self (by positivity))
      simp only [mem_closedBall, dist_eq_norm] at hd hz
      calc ‖g z‖ = ‖g y + (g z - g y)‖ := by ring_nf
        _ ≤ ‖g y‖ + ‖g z - g y‖ := norm_add_le _ _
        _ ≤ ‖g y‖ + (L₀ : ℝ) * (3 * r / 4) := by
            gcongr; exact hd.trans (mul_le_mul_of_nonneg_left hz L₀.coe_nonneg)
        _ ≤ M := le_max_left _ _
    · have hz' : r / 2 < ‖z - y‖ := by
        rw [mem_closedBall, dist_eq_norm, not_le] at hz; linarith
      have hne : z ≠ y := sub_ne_zero.1 (norm_pos_iff.mp ((by positivity : 0 < r / 2).trans hz'))
      rw [show g z = (z - y)⁻¹ * (F z - F y) by simp [g, dslope_of_ne _ hne, slope, smul_eq_mul],
        norm_mul, norm_inv]
      have hFzy : ‖F z - F y‖ ≤ 2 * ‖F‖ :=
        (norm_sub_le _ _).trans (by linarith [F.norm_apply_le z, F.norm_apply_le y])
      calc ‖z - y‖⁻¹ * ‖F z - F y‖ ≤ (r / 2)⁻¹ * (2 * ‖F‖) :=
            mul_le_mul (inv_anti₀ (by positivity) hz'.le) hFzy (norm_nonneg _) (by positivity)
        _ ≤ M := le_max_right _ _
  have hg_little : TauCeti.MemLittleHolder α g := by
    rw [TauCeti.memLittleHolder_iff]
    intro ε hε
    have hsub_pos : 0 < 1 - (α : ℝ) := sub_pos.2 hα1
    have hcont1 : Tendsto (fun t : ℝ ↦ (L₀ : ℝ) * t ^ (1 - (α : ℝ))) (𝓝 0) (𝓝 0) := by
      have h := ((Real.continuous_rpow_const hsub_pos.le).const_mul (L₀ : ℝ)).tendsto 0
      rwa [Real.zero_rpow hsub_pos.ne', mul_zero] at h
    obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ :=
      Metric.eventually_nhds_iff.1 (hcont1.eventually (gt_mem_nhds hε))
    let r₄ : ℝ := r / 4
    have hr₄ : 0 < r₄ := by positivity
    have hF_lit := TauCeti.memLittleHolder_iff.1 (TauCeti.HolderSpace.mem_littleHolder_iff.1 hF)
    obtain ⟨δ₂a, hδ₂a, hδ₂a_spec⟩ := hF_lit (ε / (2 * (r₄⁻¹ + 1))) (by positivity)
    have hcont2 : Tendsto (fun t : ℝ ↦ r₄⁻¹ ^ 2 * (2 * ‖F‖) * t ^ (1 - (α : ℝ))) (𝓝 0)
        (𝓝 0) := by
      have h := ((Real.continuous_rpow_const hsub_pos.le).const_mul
        (r₄⁻¹ ^ 2 * (2 * ‖F‖))).tendsto 0
      rwa [Real.zero_rpow hsub_pos.ne', mul_zero] at h
    obtain ⟨δ₂b, hδ₂b, hδ₂b_lt⟩ :=
      Metric.eventually_nhds_iff.1 (hcont2.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨min r₄ (min δ₁ (min δ₂a δ₂b)), lt_min hr₄ (lt_min hδ₁ (lt_min hδ₂a hδ₂b)),
      fun z₁ z₂ hz ↦ ?_⟩
    have hlt_r4 : dist z₁ z₂ < r₄ := hz.trans_le (min_le_left _ _)
    by_cases h1 : z₁ ∈ closedBall y (r / 2)
    · have h1' : z₁ ∈ closedBall y (3 * r / 4) :=
        closedBall_subset_closedBall (by linarith) h1
      have h2' : z₂ ∈ closedBall y (3 * r / 4) := by
        rw [mem_closedBall, dist_eq_norm] at h1 ⊢
        have htri : ‖z₂ - y‖ ≤ ‖z₁ - y‖ + dist z₁ z₂ := by
          rw [dist_eq_norm, norm_sub_rev z₁ z₂]
          calc ‖z₂ - y‖ = ‖(z₁ - y) + (z₂ - z₁)‖ := by ring_nf
            _ ≤ ‖z₁ - y‖ + ‖z₂ - z₁‖ := norm_add_le _ _
        dsimp only [r₄] at hlt_r4; linarith
      have hd_lip := hg_lip.dist_le_mul z₁ h1' z₂ h2'
      have hd₁ : dist z₁ z₂ < δ₁ :=
        hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hd0 : dist (dist z₁ z₂) 0 < δ₁ := by
        rwa [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]
      have hpow : (L₀ : ℝ) * dist z₁ z₂ ^ (1 - (α : ℝ)) < ε := by
        simpa using hδ₁_lt hd0
      have hsplit : dist z₁ z₂ ^ (1 - (α : ℝ)) * dist z₁ z₂ ^ (α : ℝ) = dist z₁ z₂ := by
        rcases eq_or_lt_of_le (dist_nonneg (x := z₁) (y := z₂)) with h0 | hp
        · rw [← h0, Real.zero_rpow hsub_pos.ne', zero_mul]
        · rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
      calc dist (g z₁) (g z₂) ≤ (L₀ : ℝ) * dist z₁ z₂ := hd_lip
        _ = ((L₀ : ℝ) * dist z₁ z₂ ^ (1 - (α : ℝ))) * dist z₁ z₂ ^ (α : ℝ) := by
            rw [mul_assoc, hsplit]
        _ ≤ ε * dist z₁ z₂ ^ (α : ℝ) := by gcongr
    · have hz₁_ge : r₄ ≤ ‖z₁ - y‖ := by
        rw [mem_closedBall, dist_eq_norm, not_le] at h1; dsimp only [r₄]; linarith
      have hz₂_ge : r₄ ≤ ‖z₂ - y‖ := by
        rw [mem_closedBall, dist_eq_norm, not_le] at h1
        have htri : ‖z₁ - y‖ ≤ dist z₁ z₂ + ‖z₂ - y‖ := by
          rw [dist_eq_norm]; simpa [sub_add_sub_cancel] using norm_add_le (z₁ - z₂) (z₂ - y)
        dsimp only [r₄] at hlt_r4 ⊢; linarith
      have hne₁ : z₁ ≠ y := sub_ne_zero.1 (norm_pos_iff.mp (hr₄.trans_le hz₁_ge))
      have hne₂ : z₂ ≠ y := sub_ne_zero.1 (norm_pos_iff.mp (hr₄.trans_le hz₂_ge))
      have hg₁ : g z₁ = (z₁ - y)⁻¹ * (F z₁ - F y) := by
        simp [g, dslope_of_ne _ hne₁, slope, smul_eq_mul]
      have hg₂ : g z₂ = (z₂ - y)⁻¹ * (F z₂ - F y) := by
        simp [g, dslope_of_ne _ hne₂, slope, smul_eq_mul]
      rw [dist_eq_norm, hg₁, hg₂]
      have hid : (z₁ - y)⁻¹ * (F z₁ - F y) - (z₂ - y)⁻¹ * (F z₂ - F y) =
          (z₁ - y)⁻¹ * (F z₁ - F z₂) + ((z₁ - y)⁻¹ - (z₂ - y)⁻¹) * (F z₂ - F y) := by ring
      rw [hid]
      have hterm1 : ‖(z₁ - y)⁻¹ * (F z₁ - F z₂)‖ ≤ (ε / 2) * dist z₁ z₂ ^ (α : ℝ) := by
        have hd₂a : dist z₁ z₂ < δ₂a :=
          hz.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have hFdiff := hδ₂a_spec z₁ z₂ hd₂a
        rw [dist_eq_norm] at hFdiff
        rw [norm_mul, norm_inv]
        have hratio : r₄⁻¹ / (r₄⁻¹ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        have hr4_ne : (r₄⁻¹ + 1 : ℝ) ≠ 0 := by positivity
        calc ‖z₁ - y‖⁻¹ * ‖F z₁ - F z₂‖
            ≤ r₄⁻¹ * (ε / (2 * (r₄⁻¹ + 1)) * dist z₁ z₂ ^ (α : ℝ)) :=
              mul_le_mul (inv_anti₀ hr₄ hz₁_ge) hFdiff (norm_nonneg _) (by positivity)
          _ = (r₄⁻¹ / (r₄⁻¹ + 1)) * (ε / 2 * dist z₁ z₂ ^ (α : ℝ)) := by
              field_simp [hr4_ne]
          _ ≤ 1 * (ε / 2 * dist z₁ z₂ ^ (α : ℝ)) := by gcongr
          _ = ε / 2 * dist z₁ z₂ ^ (α : ℝ) := one_mul _
      have hterm2 : ‖((z₁ - y)⁻¹ - (z₂ - y)⁻¹) * (F z₂ - F y)‖ ≤
          (ε / 2) * dist z₁ z₂ ^ (α : ℝ) := by
        have hinv : ‖(z₁ - y)⁻¹ - (z₂ - y)⁻¹‖ ≤ r₄⁻¹ ^ 2 * dist z₁ z₂ := by
          have hz₁0 : z₁ - y ≠ 0 := sub_ne_zero.2 hne₁
          have hz₂0 : z₂ - y ≠ 0 := sub_ne_zero.2 hne₂
          have hsub : (z₁ - y)⁻¹ - (z₂ - y)⁻¹ = (z₂ - z₁) / ((z₁ - y) * (z₂ - y)) := by
            field_simp; ring
          rw [hsub, norm_div, norm_mul, norm_sub_rev z₂ z₁, ← dist_eq_norm z₁ z₂, div_eq_mul_inv]
          calc dist z₁ z₂ * (‖z₁ - y‖ * ‖z₂ - y‖)⁻¹
              ≤ dist z₁ z₂ * (r₄ * r₄)⁻¹ :=
                mul_le_mul_of_nonneg_left
                  (inv_anti₀ (by positivity) (mul_le_mul hz₁_ge hz₂_ge hr₄.le (norm_nonneg _)))
                  dist_nonneg
            _ = r₄⁻¹ ^ 2 * dist z₁ z₂ := by ring
        have hF₂ : ‖F z₂ - F y‖ ≤ 2 * ‖F‖ :=
          (norm_sub_le _ _).trans (by linarith [F.norm_apply_le z₂, F.norm_apply_le y])
        have hd₂b : dist z₁ z₂ < δ₂b :=
          hz.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have hd0 : dist (dist z₁ z₂) 0 < δ₂b := by
          rwa [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]
        have hpow : r₄⁻¹ ^ 2 * (2 * ‖F‖) * dist z₁ z₂ ^ (1 - (α : ℝ)) < ε / 2 := by
          simpa using hδ₂b_lt hd0
        have hsplit : dist z₁ z₂ ^ (1 - (α : ℝ)) * dist z₁ z₂ ^ (α : ℝ) = dist z₁ z₂ := by
          rcases eq_or_lt_of_le (dist_nonneg (x := z₁) (y := z₂)) with h0 | hp
          · rw [← h0, Real.zero_rpow hsub_pos.ne', zero_mul]
          · rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
        rw [norm_mul]
        calc ‖(z₁ - y)⁻¹ - (z₂ - y)⁻¹‖ * ‖F z₂ - F y‖
            ≤ (r₄⁻¹ ^ 2 * dist z₁ z₂) * (2 * ‖F‖) :=
              mul_le_mul hinv hF₂ (norm_nonneg _) (by positivity)
          _ = (r₄⁻¹ ^ 2 * (2 * ‖F‖) * dist z₁ z₂ ^ (1 - (α : ℝ))) * dist z₁ z₂ ^ (α : ℝ) := by
              rw [mul_assoc (r₄⁻¹ ^ 2 * (2 * ‖F‖)), hsplit]; ring
          _ ≤ (ε / 2) * dist z₁ z₂ ^ (α : ℝ) := by gcongr
      exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
  have hg_holder : MemHolder α g := by
    obtain ⟨δ₀, hδ₀, hloc₀⟩ := TauCeti.memLittleHolder_iff.1 hg_little 1 one_pos
    let δ₀nn : ℝ≥0 := ⟨δ₀, hδ₀.le⟩
    have hδ₀nn : 0 < δ₀nn := hδ₀
    have hdiam : ∀ z₁ ∈ (Set.univ : Set ℂ), ∀ z₂ ∈ (Set.univ : Set ℂ),
        dist (g z₁) (g z₂) ≤ ((2 * ⟨M, hM⟩ : ℝ≥0) : ℝ) := fun z₁ _ z₂ _ ↦ by
      rw [dist_eq_norm]
      have hM2 : ((2 * ⟨M, hM⟩ : ℝ≥0) : ℝ) = 2 * M := rfl
      rw [hM2]
      exact (norm_sub_le _ _).trans (by linarith [hg_bd z₁, hg_bd z₂])
    have hhol := HolderOnWith.of_dist_lt_of_dist_le (K := 1) (D := 2 * ⟨M, hM⟩) (r := α) hδ₀nn
      (fun z₁ _ z₂ _ hlt ↦ by simpa using hloc₀ z₁ z₂ hlt) hdiam
    exact (holderOnWith_univ.1 hhol).memHolder
  have hg_cont : Continuous g := hg_holder.holderWith.continuous hα0
  let H : TauCeti.HolderSpace α ℂ ℂ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction
      (.ofNormedAddCommGroup g hg_cont M hg_bd)
      (by simpa [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hg_holder)
  have hH_coe : (H : ℂ → ℂ) = g := funext fun z ↦ by simp [H]
  refine ⟨H, hH_coe, ?_, ?_⟩
  · rw [TauCeti.HolderSpace.mem_littleHolder_iff, hH_coe]; exact hg_little
  · rwa [hH_coe]

/-- **Evaluation representation (Theorem 1) at interior points `y ∈ U`:** if `μ` is
supported on `frontier U ×ˢ frontier U` and represents the `t`-th order bounded point derivation at
`x ∈ frontier U`, `evalWeight μ α x y t` exists (`μ`-integrable) and is nonzero, then every
`f : AnalyticLittleHolder U α` satisfies
`f y = c(y)⁻¹ * ∫ ((z-x)^(t+1)(z-y)⁻¹ f z - (w-x)^(t+1)(w-y)⁻¹ f w) / |z-w|^α dμ`. -/
theorem integral_rep_of_boundedPointDerivation_of_mem_open {U : Set ℂ} (hUop : IsOpen U)
    (hUbd : Bornology.IsBounded U) (hUne : U.Nonempty) {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α < 1) {x : ℂ} (hx : x ∈ frontier U) {t : ℕ}
    (ht : AdmitsBoundedPointDerivationAt U α x t) {μ : ComplexMeasure (ℂ × ℂ)}
    (hsupp : μ.variation (frontier U ×ˢ frontier U)ᶜ = 0)
    (hrep : ∀ f : AnalyticLittleHolder U α,
      pointDerivCLM hUop hUne hα0 hα1 hx ht f =
        ∫ᵛ p, HolderSpace.diffQuotKernel α (f.evalClosure hα0) p
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ])
    {y : ℂ} (hy : y ∈ U) (hint_c : μ.Integrable (evalWeightKernel α x y t))
    (hcy : evalWeight μ α x y t ≠ 0) (f : AnalyticLittleHolder U α) :
    μ.Integrable (evalRepKernel α x y t (f.evalClosure hα0)) ∧
      f ⟨y, hy⟩ = (evalWeight μ α x y t)⁻¹ *
        ∫ᵛ p, evalRepKernel α x y t (f.evalClosure hα0) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  obtain ⟨F₀, hF₀_mem, hF₀_diff, hF₀_eq⟩ :=
    f.exists_littleHolder_global_extension hUne hα0 hα1
  obtain ⟨H, hH_coe, hH_mem, hH_diff⟩ :=
    dslope_mem_littleHolder hα0 hα1 F₀ hF₀_mem y hUop hy hF₀_diff
  let hA : AnalyticLittleHolder U α := AnalyticLittleHolder.ofLittleHolder U H hH_mem hH_diff
  let kA : AnalyticLittleHolder U α := AnalyticLittleHolder.subPow hUbd α hα1 x (t + 1) * hA
  have hk_zero : pointDerivCLM hUop hUne hα0 hα1 hx ht kA = 0 :=
    pointDerivCLM_subPow_mul_eq_zero hUop hUbd hUne hα0 hα1 hx ht (Nat.lt_succ_self t) hA
  have hk_eval : ∀ {z : ℂ}, z ∈ frontier U →
      kA.evalClosure hα0 z = (z - x) ^ (t + 1) * (z - y)⁻¹ * (f.evalClosure hα0 z - f ⟨y, hy⟩) := by
    intro z hz
    have hzcl : z ∈ closure U := frontier_subset_closure hz
    have hzy : z ≠ y := fun heq ↦ hz.2 (by rwa [hUop.interior_eq, heq])
    have hHz : H z = (z - y)⁻¹ * (f.evalClosure hα0 z - f ⟨y, hy⟩) := by
      rw [congrFun hH_coe z, dslope_of_ne _ hzy, slope, vsub_eq_sub, smul_eq_mul,
        hF₀_eq z hzcl, hF₀_eq y (subset_closure hy), f.evalClosure_of_mem_U hα0 hy]
    rw [show kA = AnalyticLittleHolder.subPow hUbd α hα1 x (t + 1) * hA from rfl,
      AnalyticLittleHolder.evalClosure_mul,
      AnalyticLittleHolder.subPow_evalClosure hUbd hα0 hα1 x (t + 1) hzcl,
      AnalyticLittleHolder.ofLittleHolder_evalClosure hα0 H hH_mem hH_diff hzcl, hHz]
    ring
  have hdiff_ae : (fun p : ℂ × ℂ ↦
      evalRepKernel α x y t (f.evalClosure hα0) p - f ⟨y, hy⟩ * evalWeightKernel α x y t p)
      =ᵐ[μ.variation] HolderSpace.diffQuotKernel α (kA.evalClosure hα0) := by
    filter_upwards [compl_mem_ae_iff.2 hsupp] with p hp
    simp only [compl_compl, Set.mem_prod] at hp
    by_cases h12 : p.1 = p.2
    · have hp' : p = (p.1, p.1) := Prod.ext rfl h12.symm
      rw [hp', evalRepKernel_self, evalWeightKernel_self, mul_zero, sub_zero,
        HolderSpace.diffQuotKernel_self]
    · have hp_mk : p = (p.1, p.2) := Prod.ext rfl rfl
      rw [hp_mk, evalRepKernel_of_ne α x y t _ h12, evalWeightKernel_of_ne α x y t h12,
        HolderSpace.diffQuotKernel_of_ne h12, hk_eval hp.1, hk_eval hp.2]
      simp only [sub_div, mul_div_assoc]
      ring
  have hk_int : μ.Integrable (HolderSpace.diffQuotKernel α (kA.evalClosure hα0)) := by
    obtain ⟨K₀, hK₀_mem, _, hK₀_eq⟩ := kA.exists_littleHolder_global_extension hUne hα0 hα1
    have hK₀_int : μ.Integrable (HolderSpace.diffQuotKernel α (K₀ : ℂ → ℂ)) :=
      Integrable.of_bound
        (HolderSpace.continuous_diffQuotKernel hK₀_mem).aestronglyMeasurable
        ‖K₀‖ (ae_of_all _ fun p ↦ (HolderSpace.norm_diffQuotKernel_le K₀ p).trans
          (by simpa [TauCeti.HolderSpace.coe_toBoundedContinuousFunction] using
            TauCeti.HolderSpace.nnHolderNorm_le K₀))
    refine hK₀_int.congr ?_
    filter_upwards [compl_mem_ae_iff.2 hsupp] with p hp
    simp only [compl_compl, Set.mem_prod] at hp
    by_cases h12 : p.1 = p.2
    · have hp' : p = (p.1, p.1) := Prod.ext rfl h12.symm
      rw [hp', HolderSpace.diffQuotKernel_self, HolderSpace.diffQuotKernel_self]
    · have hp_mk : p = (p.1, p.2) := Prod.ext rfl rfl
      rw [hp_mk, HolderSpace.diffQuotKernel_of_ne h12,
        HolderSpace.diffQuotKernel_of_ne h12,
        hK₀_eq p.1 (frontier_subset_closure hp.1),
        hK₀_eq p.2 (frontier_subset_closure hp.2)]
  have hrep_sub_int : μ.Integrable (fun p : ℂ × ℂ ↦
      evalRepKernel α x y t (f.evalClosure hα0) p - f ⟨y, hy⟩ * evalWeightKernel α x y t p) :=
    hk_int.congr hdiff_ae.symm
  have hconst_int : μ.Integrable (fun p : ℂ × ℂ ↦ f ⟨y, hy⟩ * evalWeightKernel α x y t p) :=
    hint_c.const_mul (f ⟨y, hy⟩)
  have hrep_int : μ.Integrable (evalRepKernel α x y t (f.evalClosure hα0)) := by
    convert hrep_sub_int.add hconst_int using 1
    ext p
    simp
  refine ⟨hrep_int, ?_⟩
  have hint_zero :
      (∫ᵛ p, evalRepKernel α x y t (f.evalClosure hα0) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) -
        f ⟨y, hy⟩ * evalWeight μ α x y t = 0 := by
    calc (∫ᵛ p, evalRepKernel α x y t (f.evalClosure hα0) p
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) -
          f ⟨y, hy⟩ * evalWeight μ α x y t
        = (∫ᵛ p, evalRepKernel α x y t (f.evalClosure hα0) p
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) -
            ∫ᵛ p, f ⟨y, hy⟩ * evalWeightKernel α x y t p
              ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
            rw [evalWeight_def, VectorMeasure.integral_const_mul]
      _ = ∫ᵛ p, (evalRepKernel α x y t (f.evalClosure hα0) p -
            f ⟨y, hy⟩ * evalWeightKernel α x y t p)
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
          (VectorMeasure.integral_fun_sub hrep_int hconst_int).symm
      _ = ∫ᵛ p, HolderSpace.diffQuotKernel α (kA.evalClosure hα0) p
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
          VectorMeasure.integral_congr_ae hdiff_ae
      _ = pointDerivCLM hUop hUne hα0 hα1 hx ht kA := (hrep kA).symm
      _ = 0 := hk_zero
  have hmul : f ⟨y, hy⟩ * evalWeight μ α x y t =
      ∫ᵛ p, evalRepKernel α x y t (f.evalClosure hα0) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
    (sub_eq_zero.1 hint_zero).symm
  rw [← hmul, mul_comm (f ⟨y, hy⟩), inv_mul_cancel_left₀ hcy]

private lemma integrable_inv_sub_of_lintegral_lt_top {μ : Measure (ℂ × ℂ)}
    {x y : ℂ} (hyx : y ≠ x)
    (hy₁ : (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ / ‖p.1 - y‖ₑ ∂μ) < ⊤) :
    (∀ᵐ p ∂μ, p.1 ≠ y) ∧ Integrable (fun p : ℂ × ℂ ↦ ‖p.1 - y‖⁻¹) μ := by
  have hyx0 : ‖y - x‖ₑ ≠ 0 := by simp [sub_ne_zero.2 hyx]
  have hyx_top : ‖y - x‖ₑ ≠ ⊤ := eNorm_ne_top
  have hmeas : Measurable (fun p : ℂ × ℂ ↦ ‖y - x‖ₑ / ‖p.1 - y‖ₑ) :=
    measurable_const.div (Continuous.eNorm (continuous_fst.sub continuous_const)).measurable
  have hae_top : ∀ᵐ p ∂μ, ‖y - x‖ₑ / ‖p.1 - y‖ₑ < ⊤ := ae_lt_top hmeas hy₁.ne
  have hae_ne : ∀ᵐ p ∂μ, p.1 ≠ y := hae_top.mono fun p hp heq ↦ by
    simp [heq, ENNReal.div_zero hyx0] at hp
  have hfin : (∫⁻ p : ℂ × ℂ, ‖‖p.1 - y‖⁻¹‖ₑ ∂μ) < ⊤ := by
    have hmul : (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ⁻¹ * (‖y - x‖ₑ / ‖p.1 - y‖ₑ) ∂μ) < ⊤ := by
      rw [lintegral_const_mul _ hmeas]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hyx0)) hy₁
    refine (lintegral_mono_ae ?_).trans_lt hmul
    filter_upwards [hae_ne] with p hp
    rw [Real.eNorm_eq_ofReal (by positivity),
      ENNReal.ofReal_inv_of_pos (norm_sub_pos_iff.2 hp), ofReal_norm,
      div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel hyx0 hyx_top, one_mul]
  refine ⟨hae_ne, ⟨?_, hfin⟩⟩
  exact (((Continuous.norm
      (continuous_fst.sub continuous_const)).measurable.inv).aestronglyMeasurable
    : AEStronglyMeasurable (fun p : ℂ × ℂ ↦ ‖p.1 - y‖⁻¹) μ)

private lemma integrable_inv_prod_rpow_of_lintegral_lt_top {μ : Measure (ℂ × ℂ)}
    {x y : ℂ} (hyx : y ≠ x) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hy₃ : (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ / (‖p.2 - y‖ₑ ^ (1 - α) * ‖p.1 - y‖ₑ ^ α) ∂μ) < ⊤) :
    (∀ᵐ p ∂μ, p.1 ≠ y ∧ p.2 ≠ y) ∧
      Integrable (fun p : ℂ × ℂ ↦ (‖p.2 - y‖ ^ (1 - α) * ‖p.1 - y‖ ^ α)⁻¹) μ := by
  have hyx0 : ‖y - x‖ₑ ≠ 0 := by simp [sub_ne_zero.2 hyx]
  have hyx_top : ‖y - x‖ₑ ≠ ⊤ := eNorm_ne_top
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hmeas : Measurable (fun p : ℂ × ℂ ↦
      ‖y - x‖ₑ / (‖p.2 - y‖ₑ ^ (1 - α) * ‖p.1 - y‖ₑ ^ α)) :=
    measurable_const.div
      (((Continuous.eNorm (continuous_snd.sub continuous_const)).measurable.pow_const _).mul
        ((Continuous.eNorm (continuous_fst.sub continuous_const)).measurable.pow_const _))
  have hae_top : ∀ᵐ p ∂μ, ‖y - x‖ₑ / (‖p.2 - y‖ₑ ^ (1 - α) * ‖p.1 - y‖ₑ ^ α) < ⊤ :=
    ae_lt_top hmeas hy₃.ne
  have hae_ne : ∀ᵐ p ∂μ, p.1 ≠ y ∧ p.2 ≠ y := hae_top.mono fun p hp ↦ by
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · simp [h1, ENNReal.zero_rpow_of_pos hα0, ENNReal.div_zero hyx0] at hp
    · simp [h2, ENNReal.zero_rpow_of_pos h1α, ENNReal.div_zero hyx0] at hp
  have hfin : (∫⁻ p : ℂ × ℂ, ‖(‖p.2 - y‖ ^ (1 - α) * ‖p.1 - y‖ ^ α)⁻¹‖ₑ ∂μ) < ⊤ := by
    have hmul : (∫⁻ p : ℂ × ℂ,
        ‖y - x‖ₑ⁻¹ * (‖y - x‖ₑ / (‖p.2 - y‖ₑ ^ (1 - α) * ‖p.1 - y‖ₑ ^ α)) ∂μ) < ⊤ := by
      rw [lintegral_const_mul _ hmeas]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hyx0)) hy₃
    refine (lintegral_mono_ae ?_).trans_lt hmul
    filter_upwards [hae_ne] with p ⟨hp1, hp2⟩
    have hpos1 : 0 < ‖p.1 - y‖ := norm_sub_pos_iff.2 hp1
    have hpos2 : 0 < ‖p.2 - y‖ := norm_sub_pos_iff.2 hp2
    rw [Real.eNorm_eq_ofReal (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_pos hpos2, ← ENNReal.ofReal_rpow_of_pos hpos1,
      ofReal_norm, ofReal_norm, div_eq_mul_inv, ← mul_assoc,
      ENNReal.inv_mul_cancel hyx0 hyx_top, one_mul]
  refine ⟨hae_ne, ⟨?_, hfin⟩⟩
  exact (((((Continuous.norm (continuous_snd.sub continuous_const)).rpow_const
    (fun _ ↦ Or.inr h1α.le)).mul
    ((Continuous.norm (continuous_fst.sub continuous_const)).rpow_const
      (fun _ ↦ Or.inr hα0.le))).measurable.inv).aestronglyMeasurable)

/-- **Evaluation representation (Theorem 1) for general `y ∈ ℂ \ {x}`:** if `μ` is supported
on `closure U ×ˢ closure U` with zero mass on the diagonal and represents the `t`-th order bounded
point derivation at `x ∈ frontier U`, `y ≠ x` satisfies the Set 1 and Set 3 integrability bounds
against `μ.variation`, and `evalWeight μ α x y t` exists (`μ`-integrable) and is nonzero, then
`y ∈ closure U` and for every `f : AnalyticLittleHolder U α`,
`f.evalClosure y = c(y)⁻¹ * ∫ ((z-x)^(t+1)(z-y)⁻¹ f z - (w-x)^(t+1)(w-y)⁻¹ f w) / |z-w|^α dμ`. -/
theorem integral_rep_of_boundedPointDerivation {U : Set ℂ} (hUop : IsOpen U)
    (hUbd : Bornology.IsBounded U) (hUne : U.Nonempty) {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α < 1) {x : ℂ} (hx : x ∈ frontier U) {t : ℕ}
    (ht : AdmitsBoundedPointDerivationAt U α x t) {μ : ComplexMeasure (ℂ × ℂ)}
    (hsupp : μ.variation (closure U ×ˢ closure U)ᶜ = 0)
    (hdiag : μ.variation (Set.diagonal ℂ) = 0)
    (hrep : ∀ f : AnalyticLittleHolder U α,
      pointDerivCLM hUop hUne hα0 hα1 hx ht f =
        ∫ᵛ p, HolderSpace.diffQuotKernel α (f.evalClosure hα0) p
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ])
    {y : ℂ} (hyx : y ≠ x)
    (hy₁ : (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ / ‖p.1 - y‖ₑ ∂μ.variation) < ⊤)
    (hy₃ : (∫⁻ p : ℂ × ℂ,
      ‖y - x‖ₑ / (‖p.2 - y‖ₑ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ₑ ^ (α : ℝ)) ∂μ.variation) < ⊤)
    (hint_c : μ.Integrable (evalWeightKernel α x y t))
    (hcy : evalWeight μ α x y t ≠ 0) :
    y ∈ closure U ∧ ∀ f : AnalyticLittleHolder U α,
      μ.Integrable (evalRepKernel α x y t (f.evalClosure hα0)) ∧
      f.evalClosure hα0 y = (evalWeight μ α x y t)⁻¹ *
        ∫ᵛ p, evalRepKernel α x y t (f.evalClosure hα0) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  have hy_cl : y ∈ closure U := by
    by_contra hy
    exact hcy (evalWeight_eq_zero_of_notMem_closure hUop hUbd hUne hα0 hα1 hx ht hsupp hrep hy)
  refine ⟨hy_cl, fun f ↦ ?_⟩
  obtain ⟨hae₁, hint₁⟩ := integrable_inv_sub_of_lintegral_lt_top hyx hy₁
  obtain ⟨hae₃, hint₃⟩ :=
    integrable_inv_prod_rpow_of_lintegral_lt_top hyx (NNReal.coe_pos.2 hα0) hα1 hy₃
  obtain ⟨F₀, hF₀_mem, hF₀_diff, hF₀_eq⟩ :=
    f.exists_littleHolder_global_extension hUne hα0 hα1
  have hseq_ex : ∀ n : ℕ, ∃ G : TauCeti.HolderSpace α ℂ ℂ,
      G ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ ∧
      (∃ V : Set ℂ, IsOpen V ∧ U ∪ {y} ⊆ V ∧ DifferentiableOn ℂ (G : ℂ → ℂ) V) ∧
      ‖F₀ - G‖ < 1 / ((n : ℝ) + 1) := fun n ↦
    Complex.exists_littleHolder_differentiableOn_nhds_union_singleton hα0 hα1 hUop
      hF₀_mem hF₀_diff y (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  let Gseq : ℕ → TauCeti.HolderSpace α ℂ ℂ := fun n ↦ Classical.choose (hseq_ex n)
  have hG_mem : ∀ n : ℕ, Gseq n ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ :=
    fun n ↦ (Classical.choose_spec (hseq_ex n)).1
  let Vseq : ℕ → Set ℂ := fun n ↦ Classical.choose (Classical.choose_spec (hseq_ex n)).2.1
  have hV_op : ∀ n : ℕ, IsOpen (Vseq n) :=
    fun n ↦ (Classical.choose_spec (Classical.choose_spec (hseq_ex n)).2.1).1
  have hUV_seq : ∀ n : ℕ, U ∪ {y} ⊆ Vseq n :=
    fun n ↦ (Classical.choose_spec (Classical.choose_spec (hseq_ex n)).2.1).2.1
  have hG_diff : ∀ n : ℕ, DifferentiableOn ℂ (Gseq n : ℂ → ℂ) (Vseq n) :=
    fun n ↦ (Classical.choose_spec (Classical.choose_spec (hseq_ex n)).2.1).2.2
  have hFG_dist : ∀ n : ℕ, ‖F₀ - Gseq n‖ < 1 / ((n : ℝ) + 1) :=
    fun n ↦ (Classical.choose_spec (hseq_ex n)).2.2
  have hH_ex : ∀ n : ℕ, ∃ H : TauCeti.HolderSpace α ℂ ℂ,
      (H : ℂ → ℂ) = dslope (Gseq n : ℂ → ℂ) y ∧
      H ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ ∧
      DifferentiableOn ℂ (H : ℂ → ℂ) (Vseq n) := fun n ↦
    dslope_mem_littleHolder hα0 hα1 (Gseq n) (hG_mem n) y (hV_op n) (hUV_seq n (Or.inr rfl))
      (hG_diff n)
  choose Hseq hH_coe hH_mem hH_diff using hH_ex
  let kseq : ℕ → AnalyticLittleHolder U α := fun n ↦
    AnalyticLittleHolder.subPow hUbd α hα1 x (t + 1) *
      AnalyticLittleHolder.ofLittleHolder U (Hseq n) (hH_mem n)
        ((hH_diff n).mono (subset_union_left.trans (hUV_seq n)))
  have hk_zero : ∀ n : ℕ, pointDerivCLM hUop hUne hα0 hα1 hx ht (kseq n) = 0 := fun n ↦
    pointDerivCLM_subPow_mul_eq_zero hUop hUbd hUne hα0 hα1 hx ht (Nat.lt_succ_self t) _
  let remKernel : (ℂ → ℂ) → ℂ × ℂ → ℂ := fun G p ↦
    @ite ℂ (p.1 = p.2) (Classical.propDecidable _) 0
      (((p.1 - x) ^ (t + 1) * (p.1 - y)⁻¹ * (G p.1 - G y) -
        (p.2 - x) ^ (t + 1) * (p.2 - y)⁻¹ * (G p.2 - G y)) /
        ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ))
  have hae_good : ∀ᵐ p ∂μ.variation,
      p ∈ closure U ×ˢ closure U ∧ p.1 ≠ p.2 ∧ p.1 ≠ y ∧ p.2 ≠ y := by
    have hcl_ae : ∀ᵐ p ∂μ.variation, p ∈ closure U ×ˢ closure U := by
      filter_upwards [compl_mem_ae_iff.2 hsupp] with p hp
      simpa [compl_compl] using hp
    have hdiag_ae : ∀ᵐ p ∂μ.variation, p.1 ≠ p.2 := by
      filter_upwards [compl_mem_ae_iff.2 hdiag] with p hp
      simpa [Set.mem_diagonal_iff] using hp
    exact hcl_ae.and (hdiag_ae.and hae₃)
  have hk_eq_rem : ∀ n : ℕ,
      HolderSpace.diffQuotKernel α ((kseq n).evalClosure hα0) =ᵐ[μ.variation]
        remKernel (Gseq n : ℂ → ℂ) := fun n ↦ by
    filter_upwards [hae_good] with p ⟨⟨hp1, hp2⟩, h12, hp1y, hp2y⟩
    have hp_mk : p = (p.1, p.2) := Prod.ext rfl rfl
    have hev : ∀ {z : ℂ}, z ∈ closure U → z ≠ y →
        (kseq n).evalClosure hα0 z = (z - x) ^ (t + 1) * (z - y)⁻¹ * (Gseq n z - Gseq n y) := by
      intro z hz hzy
      rw [show kseq n = AnalyticLittleHolder.subPow hUbd α hα1 x (t + 1) *
          AnalyticLittleHolder.ofLittleHolder U (Hseq n) (hH_mem n)
            ((hH_diff n).mono (subset_union_left.trans (hUV_seq n))) from rfl,
        AnalyticLittleHolder.evalClosure_mul,
        AnalyticLittleHolder.subPow_evalClosure hUbd hα0 hα1 x (t + 1) hz,
        AnalyticLittleHolder.ofLittleHolder_evalClosure hα0 (Hseq n) (hH_mem n)
          ((hH_diff n).mono (subset_union_left.trans (hUV_seq n))) hz,
        congrFun (hH_coe n) z, dslope_of_ne _ hzy, slope, vsub_eq_sub, smul_eq_mul]
      ring
    rw [hp_mk, HolderSpace.diffQuotKernel_of_ne h12, hev hp1 hp1y, hev hp2 hp2y]
    simp [remKernel, h12]
  have hrem_meas : ∀ (G : ℂ → ℂ), Continuous G →
      AEStronglyMeasurable (remKernel G) μ.variation := fun G hGc ↦ by
    have hm_diag : MeasurableSet {p : ℂ × ℂ | p.1 = p.2} := measurableSet_diagonal
    have hm_expr : Measurable fun p : ℂ × ℂ ↦
        (((p.1 - x) ^ (t + 1) * (p.1 - y)⁻¹ * (G p.1 - G y) -
          (p.2 - x) ^ (t + 1) * (p.2 - y)⁻¹ * (G p.2 - G y)) /
          ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ)) := by
      fun_prop
    exact (Measurable.ite hm_diag measurable_const hm_expr).aestronglyMeasurable
  obtain ⟨R, hR_pos, hUR⟩ := hUbd.subset_closedBall_lt 0 x
  let M : ℝ := ‖F₀‖ + 1
  have hM_pos : 0 < M := by positivity
  let H_p : ℝ := _root_.nnHolderNorm α
    ((AnalyticLittleHolder.subPow hUbd α hα1 x (t + 1)).toHolder : U → ℂ)
  let K_dom : ℝ := 2 * R ^ (t + 1) * M + H_p * M * (R + ‖y - x‖) ^ (α : ℝ)
  have hK_dom : 0 ≤ K_dom := by positivity
  let bound : ℂ × ℂ → ℝ := fun p ↦
    K_dom * (‖p.1 - y‖⁻¹ + (‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ))⁻¹)
  have hbound_int : Integrable bound μ.variation := (hint₁.add hint₃).const_mul K_dom
  have hdom_bound : ∀ (G : TauCeti.HolderSpace α ℂ ℂ), ‖G‖ ≤ M →
      ∀ᵐ p ∂μ.variation, ‖remKernel (G : ℂ → ℂ) p‖ ≤ bound p := by
    intro G hGM
    filter_upwards [hae_good] with p ⟨⟨hp1, hp2⟩, h12, hp1y, hp2y⟩
    have hzx : ‖p.1 - x‖ ≤ R := by
      simpa [mem_closedBall, dist_eq_norm] using closure_minimal hUR isClosed_closedBall hp1
    have hzy_bd : ‖p.1 - y‖ ≤ R + ‖y - x‖ := by
      calc ‖p.1 - y‖ = ‖(p.1 - x) - (y - x)‖ := by ring_nf
        _ ≤ ‖p.1 - x‖ + ‖y - x‖ := norm_sub_le _ _
        _ ≤ R + ‖y - x‖ := add_le_add hzx le_rfl
    have hd_pos : 0 < dist p.1 p.2 := dist_pos.2 h12
    have hdα_pos : 0 < dist p.1 p.2 ^ (α : ℝ) := Real.rpow_pos_of_pos hd_pos _
    have hG_diff : ‖G p.1 - G p.2‖ ≤ M * dist p.1 p.2 ^ (α : ℝ) := by
      have h := G.holderWith_nnnorm.dist_le p.1 p.2
      rw [dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_right hGM (by positivity))
    have hG_wy : ‖G p.2 - G y‖ ≤ M * ‖p.2 - y‖ ^ (α : ℝ) := by
      have h := G.holderWith_nnnorm.dist_le p.2 y
      rw [dist_eq_norm, dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_right hGM (by positivity))
    have hpow_diff : ‖(p.1 - x) ^ (t + 1) - (p.2 - x) ^ (t + 1)‖ ≤
        H_p * dist p.1 p.2 ^ (α : ℝ) := by
      have h := (AnalyticLittleHolder.subPow hUbd α hα1 x (t + 1)).norm_evalClosure_sub_le
        hα0 hp1 hp2
      simpa [AnalyticLittleHolder.subPow_evalClosure hUbd hα0 hα1 x (t + 1) hp1,
        AnalyticLittleHolder.subPow_evalClosure hUbd hα0 hα1 x (t + 1) hp2,
        H_p, dist_eq_norm] using h
    have hp1y_pos : 0 < ‖p.1 - y‖ := norm_sub_pos_iff.2 hp1y
    have hp2y_pos : 0 < ‖p.2 - y‖ := norm_sub_pos_iff.2 hp2y
    have h1α : 0 ≤ 1 - (α : ℝ) := sub_nonneg.2 (by exact_mod_cast hα1.le)
    have hsplit : ((p.1 - x) ^ (t + 1) * (p.1 - y)⁻¹ * (G p.1 - G y) -
          (p.2 - x) ^ (t + 1) * (p.2 - y)⁻¹ * (G p.2 - G y)) =
        (p.1 - x) ^ (t + 1) * (p.1 - y)⁻¹ * (G p.1 - G p.2) +
          (p.1 - x) ^ (t + 1) * ((p.2 - p.1) / ((p.1 - y) * (p.2 - y))) * (G p.2 - G y) +
          ((p.1 - x) ^ (t + 1) - (p.2 - x) ^ (t + 1)) * (p.2 - y)⁻¹ * (G p.2 - G y) := by
      have hzp : p.1 - y ≠ 0 := sub_ne_zero.2 hp1y
      have hwp : p.2 - y ≠ 0 := sub_ne_zero.2 hp2y
      field_simp; ring
    have hrem_eq : remKernel (G : ℂ → ℂ) p =
        (((p.1 - x) ^ (t + 1) * (p.1 - y)⁻¹ * (G p.1 - G y) -
          (p.2 - x) ^ (t + 1) * (p.2 - y)⁻¹ * (G p.2 - G y)) /
          ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ)) := by
      simp [remKernel, h12]
    rw [hrem_eq, hsplit, norm_div, Complex.norm_real, Real.norm_of_nonneg hdα_pos.le]
    have ht1 : ‖(p.1 - x) ^ (t + 1) * (p.1 - y)⁻¹ * (G p.1 - G p.2)‖ / dist p.1 p.2 ^ (α : ℝ) ≤
        R ^ (t + 1) * M * ‖p.1 - y‖⁻¹ := by
      rw [norm_mul, norm_mul, norm_pow, norm_inv, div_le_iff₀ hdα_pos]
      calc ‖p.1 - x‖ ^ (t + 1) * ‖p.1 - y‖⁻¹ * ‖G p.1 - G p.2‖
          ≤ R ^ (t + 1) * ‖p.1 - y‖⁻¹ * (M * dist p.1 p.2 ^ (α : ℝ)) := by
              gcongr
        _ = (R ^ (t + 1) * M * ‖p.1 - y‖⁻¹) * dist p.1 p.2 ^ (α : ℝ) := by ring
    have hinv1 : ‖p.1 - y‖⁻¹ =
        (‖p.1 - y‖ ^ (1 - (α : ℝ)))⁻¹ * (‖p.1 - y‖ ^ (α : ℝ))⁻¹ := by
      calc ‖p.1 - y‖⁻¹
          = (‖p.1 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ))⁻¹ := by
              rw [← Real.rpow_add hp1y_pos, sub_add_cancel, Real.rpow_one]
        _ = (‖p.1 - y‖ ^ (1 - (α : ℝ)))⁻¹ * (‖p.1 - y‖ ^ (α : ℝ))⁻¹ := mul_inv _ _
    have hinv2 : ‖p.2 - y‖⁻¹ =
        (‖p.2 - y‖ ^ (1 - (α : ℝ)))⁻¹ * (‖p.2 - y‖ ^ (α : ℝ))⁻¹ := by
      calc ‖p.2 - y‖⁻¹
          = (‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.2 - y‖ ^ (α : ℝ))⁻¹ := by
              rw [← Real.rpow_add hp2y_pos, sub_add_cancel, Real.rpow_one]
        _ = (‖p.2 - y‖ ^ (1 - (α : ℝ)))⁻¹ * (‖p.2 - y‖ ^ (α : ℝ))⁻¹ := mul_inv _ _
    have ht2 : ‖(p.1 - x) ^ (t + 1) * ((p.2 - p.1) / ((p.1 - y) * (p.2 - y))) *
          (G p.2 - G y)‖ / dist p.1 p.2 ^ (α : ℝ) ≤
        R ^ (t + 1) * M *
          (‖p.1 - y‖⁻¹ + (‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ))⁻¹) := by
      have hdist_rpow : ‖p.2 - p.1‖ / dist p.1 p.2 ^ (α : ℝ) = dist p.1 p.2 ^ (1 - (α : ℝ)) := by
        rw [norm_sub_rev p.2 p.1, ← dist_eq_norm p.1 p.2,
          Real.rpow_sub hd_pos, Real.rpow_one]
      have htri_rpow : dist p.1 p.2 ^ (1 - (α : ℝ)) ≤
          ‖p.1 - y‖ ^ (1 - (α : ℝ)) + ‖p.2 - y‖ ^ (1 - (α : ℝ)) := by
        have hle : dist p.1 p.2 ≤ ‖p.1 - y‖ + ‖p.2 - y‖ := by
          rw [dist_eq_norm]
          calc ‖p.1 - p.2‖ = ‖(p.1 - y) - (p.2 - y)‖ := by ring_nf
            _ ≤ ‖p.1 - y‖ + ‖p.2 - y‖ := norm_sub_le _ _
        calc dist p.1 p.2 ^ (1 - (α : ℝ))
            ≤ (‖p.1 - y‖ + ‖p.2 - y‖) ^ (1 - (α : ℝ)) :=
              Real.rpow_le_rpow dist_nonneg hle h1α
          _ ≤ ‖p.1 - y‖ ^ (1 - (α : ℝ)) + ‖p.2 - y‖ ^ (1 - (α : ℝ)) :=
              Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) h1α
                (sub_le_self _ α.coe_nonneg)
      have hfactor : (‖p.1 - y‖ ^ (1 - (α : ℝ)) + ‖p.2 - y‖ ^ (1 - (α : ℝ))) *
          (‖p.1 - y‖ * ‖p.2 - y‖)⁻¹ * ‖p.2 - y‖ ^ (α : ℝ) =
          (‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ))⁻¹ + ‖p.1 - y‖⁻¹ := by
        have h1p : ‖p.1 - y‖ ^ (1 - (α : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hp1y_pos _).ne'
        have h1αp : ‖p.1 - y‖ ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp1y_pos _).ne'
        have h2p : ‖p.2 - y‖ ^ (1 - (α : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hp2y_pos _).ne'
        have h2αp : ‖p.2 - y‖ ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp2y_pos _).ne'
        rw [mul_inv, hinv1, hinv2]
        field_simp
      calc ‖(p.1 - x) ^ (t + 1) * ((p.2 - p.1) / ((p.1 - y) * (p.2 - y))) *
            (G p.2 - G y)‖ / dist p.1 p.2 ^ (α : ℝ)
          = ‖p.1 - x‖ ^ (t + 1) * (‖p.2 - p.1‖ / dist p.1 p.2 ^ (α : ℝ)) *
              (‖p.1 - y‖ * ‖p.2 - y‖)⁻¹ * ‖G p.2 - G y‖ := by
              rw [norm_mul, norm_mul, norm_pow, norm_div, norm_mul, div_eq_mul_inv]
              ring
        _ ≤ R ^ (t + 1) * (‖p.1 - y‖ ^ (1 - (α : ℝ)) + ‖p.2 - y‖ ^ (1 - (α : ℝ))) *
              (‖p.1 - y‖ * ‖p.2 - y‖)⁻¹ * (M * ‖p.2 - y‖ ^ (α : ℝ)) := by
              rw [hdist_rpow]
              gcongr
        _ = R ^ (t + 1) * M * ((‖p.1 - y‖ ^ (1 - (α : ℝ)) + ‖p.2 - y‖ ^ (1 - (α : ℝ))) *
              (‖p.1 - y‖ * ‖p.2 - y‖)⁻¹ * ‖p.2 - y‖ ^ (α : ℝ)) := by ring
        _ = R ^ (t + 1) * M *
              (‖p.1 - y‖⁻¹ + (‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ))⁻¹) := by
              rw [hfactor]; ring
    have ht3 : ‖((p.1 - x) ^ (t + 1) - (p.2 - x) ^ (t + 1)) * (p.2 - y)⁻¹ *
          (G p.2 - G y)‖ / dist p.1 p.2 ^ (α : ℝ) ≤
        H_p * M * (R + ‖y - x‖) ^ (α : ℝ) *
          (‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ))⁻¹ := by
      have hfactor2 : ‖p.2 - y‖⁻¹ * ‖p.2 - y‖ ^ (α : ℝ) =
          ‖p.1 - y‖ ^ (α : ℝ) * (‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ))⁻¹ := by
        have h1αp : ‖p.1 - y‖ ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp1y_pos _).ne'
        have h2p : ‖p.2 - y‖ ^ (1 - (α : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hp2y_pos _).ne'
        have h2αp : ‖p.2 - y‖ ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp2y_pos _).ne'
        rw [hinv2]
        field_simp
      have hrpow_zy : ‖p.1 - y‖ ^ (α : ℝ) ≤ (R + ‖y - x‖) ^ (α : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) hzy_bd α.coe_nonneg
      calc ‖((p.1 - x) ^ (t + 1) - (p.2 - x) ^ (t + 1)) * (p.2 - y)⁻¹ *
              (G p.2 - G y)‖ / dist p.1 p.2 ^ (α : ℝ)
          = (‖(p.1 - x) ^ (t + 1) - (p.2 - x) ^ (t + 1)‖ / dist p.1 p.2 ^ (α : ℝ)) *
              ‖p.2 - y‖⁻¹ * ‖G p.2 - G y‖ := by
              rw [norm_mul, norm_mul, norm_inv]; ring
        _ ≤ H_p * ‖p.2 - y‖⁻¹ * (M * ‖p.2 - y‖ ^ (α : ℝ)) := by
              gcongr
              exact (div_le_iff₀ hdα_pos).2 hpow_diff
        _ = H_p * M * (‖p.2 - y‖⁻¹ * ‖p.2 - y‖ ^ (α : ℝ)) := by ring
        _ = H_p * M * ‖p.1 - y‖ ^ (α : ℝ) *
              (‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ))⁻¹ := by
              rw [hfactor2]; ring
        _ ≤ H_p * M * (R + ‖y - x‖) ^ (α : ℝ) *
              (‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ))⁻¹ := by
              gcongr
    have htri3 : ‖(p.1 - x) ^ (t + 1) * (p.1 - y)⁻¹ * (G p.1 - G p.2) +
          (p.1 - x) ^ (t + 1) * ((p.2 - p.1) / ((p.1 - y) * (p.2 - y))) * (G p.2 - G y) +
          ((p.1 - x) ^ (t + 1) - (p.2 - x) ^ (t + 1)) * (p.2 - y)⁻¹ * (G p.2 - G y)‖ /
          dist p.1 p.2 ^ (α : ℝ) ≤
        R ^ (t + 1) * M * ‖p.1 - y‖⁻¹ +
          R ^ (t + 1) * M *
            (‖p.1 - y‖⁻¹ + (‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ))⁻¹) +
          H_p * M * (R + ‖y - x‖) ^ (α : ℝ) *
            (‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ))⁻¹ := by
      calc _ ≤ (‖(p.1 - x) ^ (t + 1) * (p.1 - y)⁻¹ * (G p.1 - G p.2)‖ +
            ‖(p.1 - x) ^ (t + 1) * ((p.2 - p.1) / ((p.1 - y) * (p.2 - y))) * (G p.2 - G y)‖ +
            ‖((p.1 - x) ^ (t + 1) - (p.2 - x) ^ (t + 1)) * (p.2 - y)⁻¹ * (G p.2 - G y)‖) /
            dist p.1 p.2 ^ (α : ℝ) := by
              gcongr
              exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = ‖(p.1 - x) ^ (t + 1) * (p.1 - y)⁻¹ * (G p.1 - G p.2)‖ / dist p.1 p.2 ^ (α : ℝ) +
            ‖(p.1 - x) ^ (t + 1) * ((p.2 - p.1) / ((p.1 - y) * (p.2 - y))) *
              (G p.2 - G y)‖ / dist p.1 p.2 ^ (α : ℝ) +
            ‖((p.1 - x) ^ (t + 1) - (p.2 - x) ^ (t + 1)) * (p.2 - y)⁻¹ *
              (G p.2 - G y)‖ / dist p.1 p.2 ^ (α : ℝ) := by
              simp only [add_div]
        _ ≤ _ := add_le_add (add_le_add ht1 ht2) ht3
    refine htri3.trans ?_
    let a : ℝ := ‖p.1 - y‖⁻¹
    let b : ℝ := (‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ))⁻¹
    have ha_nn : 0 ≤ a := inv_nonneg.2 hp1y_pos.le
    have hb_nn : 0 ≤ b :=
      inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg hp2y_pos.le _) (Real.rpow_nonneg hp1y_pos.le _))
    have hcoeff1 : 0 ≤ R ^ (t + 1) * M := by positivity
    have hcoeff2 : 0 ≤ H_p * M * (R + ‖y - x‖) ^ (α : ℝ) := by positivity
    calc R ^ (t + 1) * M * a + R ^ (t + 1) * M * (a + b) +
          H_p * M * (R + ‖y - x‖) ^ (α : ℝ) * b
        ≤ (R ^ (t + 1) * M * (a + b) + R ^ (t + 1) * M * (a + b)) +
            H_p * M * (R + ‖y - x‖) ^ (α : ℝ) * (a + b) := by
          gcongr
          · exact le_add_of_nonneg_right hb_nn
          · exact le_add_of_nonneg_left ha_nn
      _ = bound p := by
          dsimp only [bound, K_dom, a, b]
          ring
  have hGseq_bd : ∀ n : ℕ, ‖Gseq n‖ ≤ M := fun n ↦ by
    calc ‖Gseq n‖ = ‖F₀ - (F₀ - Gseq n)‖ := by congr 1; abel
      _ ≤ ‖F₀‖ + ‖F₀ - Gseq n‖ := norm_sub_le _ _
      _ ≤ ‖F₀‖ + 1 / ((n : ℝ) + 1) := add_le_add le_rfl (hFG_dist n).le
      _ ≤ ‖F₀‖ + 1 := by
          gcongr
          exact div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by positivity)
  have hlim_rem : Tendsto (fun n : ℕ ↦
      ∫ᵛ p, remKernel (Gseq n : ℂ → ℂ) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) atTop
      (𝓝 (∫ᵛ p, remKernel (F₀ : ℂ → ℂ) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ])) := by
    refine VectorMeasure.tendsto_integral_of_dominated_convergence bound
      (fun n ↦ hrem_meas _ (Gseq n).continuous) hbound_int
      (fun n ↦ hdom_bound (Gseq n) (hGseq_bd n)) ?_
    filter_upwards [hae_good] with p ⟨_, h12, _, _⟩
    have hpt : ∀ z : ℂ, Tendsto (fun n : ℕ ↦ Gseq n z) atTop (𝓝 (F₀ z)) := by
      intro z
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, norm_sub_rev]
      have hle := ((F₀ - Gseq n).norm_apply_le z).trans_lt (hFG_dist n)
      refine hle.trans (lt_of_le_of_lt ?_ hN)
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hnum_lim : Tendsto (fun n : ℕ ↦
        (((p.1 - x) ^ (t + 1) * (p.1 - y)⁻¹ * (Gseq n p.1 - Gseq n y) -
          (p.2 - x) ^ (t + 1) * (p.2 - y)⁻¹ * (Gseq n p.2 - Gseq n y)) /
          ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ))) atTop
        (𝓝 (((p.1 - x) ^ (t + 1) * (p.1 - y)⁻¹ * (F₀ p.1 - F₀ y) -
          (p.2 - x) ^ (t + 1) * (p.2 - y)⁻¹ * (F₀ p.2 - F₀ y)) /
          ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ))) :=
      (((tendsto_const_nhds.mul ((hpt p.1).sub (hpt y))).sub
        (tendsto_const_nhds.mul ((hpt p.2).sub (hpt y)))).div_const _)
    simpa [remKernel, h12] using hnum_lim
  have hzero_seq : ∀ n : ℕ,
      ∫ᵛ p, remKernel (Gseq n : ℂ → ℂ) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = 0 := fun n ↦ by
    rw [← VectorMeasure.integral_congr_ae (hk_eq_rem n), ← hrep (kseq n), hk_zero n]
  have hrem_zero : ∫ᵛ p, remKernel (F₀ : ℂ → ℂ) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = 0 :=
    tendsto_nhds_unique hlim_rem (by simp [hzero_seq])
  have hF₀_rem_int : μ.Integrable (remKernel (F₀ : ℂ → ℂ)) :=
    hbound_int.mono' (hrem_meas _ F₀.continuous) (hdom_bound F₀ (by linarith [norm_nonneg F₀]))
  have hdiff_ae : (fun p : ℂ × ℂ ↦
      evalRepKernel α x y t (f.evalClosure hα0) p -
        f.evalClosure hα0 y * evalWeightKernel α x y t p) =ᵐ[μ.variation]
      remKernel (F₀ : ℂ → ℂ) := by
    filter_upwards [hae_good] with p ⟨⟨hp1, hp2⟩, h12, _, _⟩
    have hp_mk : p = (p.1, p.2) := Prod.ext rfl rfl
    rw [hp_mk, evalRepKernel_of_ne α x y t _ h12, evalWeightKernel_of_ne α x y t h12]
    simp only [remKernel, h12, ↓reduceIte, hF₀_eq p.1 hp1, hF₀_eq p.2 hp2, hF₀_eq y hy_cl]
    ring
  have hrep_sub_int : μ.Integrable (fun p : ℂ × ℂ ↦
      evalRepKernel α x y t (f.evalClosure hα0) p -
        f.evalClosure hα0 y * evalWeightKernel α x y t p) :=
    hF₀_rem_int.congr hdiff_ae.symm
  have hconst_int : μ.Integrable (fun p : ℂ × ℂ ↦
      f.evalClosure hα0 y * evalWeightKernel α x y t p) :=
    hint_c.const_mul (f.evalClosure hα0 y)
  have hrep_int : μ.Integrable (evalRepKernel α x y t (f.evalClosure hα0)) := by
    convert hrep_sub_int.add hconst_int using 1
    ext p
    simp
  refine ⟨hrep_int, ?_⟩
  have hint_zero :
      (∫ᵛ p, evalRepKernel α x y t (f.evalClosure hα0) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) -
        f.evalClosure hα0 y * evalWeight μ α x y t = 0 := by
    calc (∫ᵛ p, evalRepKernel α x y t (f.evalClosure hα0) p
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) -
          f.evalClosure hα0 y * evalWeight μ α x y t
        = (∫ᵛ p, evalRepKernel α x y t (f.evalClosure hα0) p
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) -
            ∫ᵛ p, f.evalClosure hα0 y * evalWeightKernel α x y t p
              ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
            rw [evalWeight_def, VectorMeasure.integral_const_mul]
      _ = ∫ᵛ p, (evalRepKernel α x y t (f.evalClosure hα0) p -
            f.evalClosure hα0 y * evalWeightKernel α x y t p)
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
          (VectorMeasure.integral_fun_sub hrep_int hconst_int).symm
      _ = ∫ᵛ p, remKernel (F₀ : ℂ → ℂ) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
          VectorMeasure.integral_congr_ae hdiff_ae
      _ = 0 := hrem_zero
  have hmul : f.evalClosure hα0 y * evalWeight μ α x y t =
      ∫ᵛ p, evalRepKernel α x y t (f.evalClosure hα0) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
    (sub_eq_zero.1 hint_zero).symm
  rw [← hmul, mul_comm (f.evalClosure hα0 y), inv_mul_cancel_left₀ hcy]

end YRep

end Papers.arxiv_2408_02522
