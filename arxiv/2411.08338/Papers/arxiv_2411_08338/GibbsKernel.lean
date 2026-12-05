module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuto Miyatake, Kaoru Irie, Takeru Matsuda,
"Quantifying uncertainty in the numerical integration of evolution equations based on Bayesian
isotonic regression", arXiv:2411.08338 (v1), https://arxiv.org/abs/2411.08338. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Probability.MonteCarlo.MetropolisHastings

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Coordinate Gibbs Transition Kernels and Sequential Sweep Composition

This module constructs the measure-theoretic coordinate Gibbs transition kernels and sequential
kernel composition used to prove stationary invariance of Algorithm 1 in Yuto Miyatake, Kaoru Irie,
and Takeru Matsuda, *"Quantifying uncertainty in the numerical integration of evolution equations
based on Bayesian isotonic regression"* (`arXiv:2411.08338v1`, `Bayes_v1.tex`, Section 2.3.2):

1. `exactConditionalMeasure`, `exactConditionalKernel`, `fiberGibbsKernel`, and
   `isReversible_fiberGibbsKernel`: normalized fiber conditional probability measure (with
   a probability fallback on null or infinite normalizing-constant fibers) and its detailed balance
   (`Kernel.IsReversible`) with respect to $(\mu_\alpha \otimes \nu_0).\mathrm{withDensity}(g)$.
2. `coordGibbsKernel` and `invariant_coordGibbsKernel`: pullback of `fiberGibbsKernel` along a
   measure-preserving coordinate equivalence $e : X \simeq^m \alpha \times \beta$, proving
   stationary invariance of $\mu_X.\mathrm{withDensity}(w)$ under $\mu_\alpha$-a.e. finiteness of
   the fiber normalizing constant.
3. `piCoordEquiv` and `measurePreserving_piCoordEquiv`: measure-preserving splitting of a finite
   product space `(Fin n → β)` into `({k : Fin n // k ≠ i} → β) × β`.
4. `composeKernelList`, `isMarkovKernel_composeKernelList`, and `invariant_composeKernelList`:
   finite sequential kernel composition preserving the Markov and invariance properties.
-/

public section

namespace Papers.arxiv_2411_08338

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

section CoordinateGibbsKernel

/-- Normalized conditional probability measure on a coordinate fiber with reference measure $\nu_0$
and unnormalized density $p$, falling back to a probability measure $\mu_0$ on null/infinite
normalizing-constant fibers so the transition kernel is everywhere Markov. -/
noncomputable def exactConditionalMeasure {β : Type*} [MeasurableSpace β]
    (ν₀ μ₀ : Measure β) (p : β → ℝ≥0∞) : Measure β :=
  if ∫⁻ b, p b ∂ν₀ ≠ 0 ∧ ∫⁻ b, p b ∂ν₀ ≠ ⊤ then normalizedDensityMeasure ν₀ p else μ₀

theorem isProbabilityMeasure_exactConditionalMeasure {β : Type*} [MeasurableSpace β]
    (ν₀ μ₀ : Measure β) [IsProbabilityMeasure μ₀] (p : β → ℝ≥0∞) :
    IsProbabilityMeasure (exactConditionalMeasure ν₀ μ₀ p) := by
  rw [exactConditionalMeasure]
  split_ifs with h
  · exact isProbabilityMeasure_normalizedDensityMeasure (pos_iff_ne_zero.mpr h.1) h.2
  · infer_instance

/-- Fiber conditional kernel
$a \mapsto \mathrm{exactConditionalMeasure}(\nu_0, \mu_0, g(a, \cdot))$. -/
noncomputable def exactConditionalKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν₀ μ₀ : Measure β) [SFinite ν₀]
    (g : α → β → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) : Kernel α β where
  toFun a := exactConditionalMeasure ν₀ μ₀ (g a)
  measurable' := by
    have hZ : Measurable (fun a : α ↦ ∫⁻ b, g a b ∂ν₀) := hg.lintegral_prod_right'
    have hset : MeasurableSet {a : α | ∫⁻ b, g a b ∂ν₀ ≠ 0 ∧ ∫⁻ b, g a b ∂ν₀ ≠ ⊤} :=
      ((hZ (measurableSet_singleton 0)).compl).inter ((hZ (measurableSet_singleton ⊤)).compl)
    have hnorm : Measurable (fun a : α ↦ normalizedDensityMeasure ν₀ (g a)) := by
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      simp_rw [normalizedDensityMeasure_apply ν₀ _ hs]
      exact hZ.inv.mul (hg.lintegral_prod_right' (ν := ν₀.restrict s))
    exact Measurable.ite hset hnorm measurable_const

theorem isMarkovKernel_exactConditionalKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν₀ μ₀ : Measure β) [SFinite ν₀] [IsProbabilityMeasure μ₀]
    (g : α → β → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) :
    IsMarkovKernel (exactConditionalKernel ν₀ μ₀ g hg) :=
  ⟨fun a ↦ isProbabilityMeasure_exactConditionalMeasure ν₀ μ₀ (g a)⟩

/-- Single-fiber Gibbs update kernel on $\alpha \times \beta$ fixing $a \in \alpha$ and drawing
$b' \sim \mathrm{exactConditionalMeasure}(\nu_0, \mu_0, g(a, \cdot))$. -/
noncomputable def fiberGibbsKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν₀ μ₀ : Measure β) [SFinite ν₀]
    (g : α → β → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) :
    Kernel (α × β) (α × β) :=
  (Kernel.id.comap Prod.fst measurable_fst) ×ₖ
    ((exactConditionalKernel ν₀ μ₀ g hg).comap Prod.fst measurable_fst)

theorem fiberGibbsKernel_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν₀ μ₀ : Measure β) [SFinite ν₀] [IsProbabilityMeasure μ₀]
    (g : α → β → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) (p : α × β) :
    fiberGibbsKernel ν₀ μ₀ g hg p =
      (Measure.dirac p.1).prod (exactConditionalMeasure ν₀ μ₀ (g p.1)) := by
  have : IsMarkovKernel (exactConditionalKernel ν₀ μ₀ g hg) :=
    isMarkovKernel_exactConditionalKernel ν₀ μ₀ g hg
  rw [fiberGibbsKernel, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]
  rfl

theorem isMarkovKernel_fiberGibbsKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν₀ μ₀ : Measure β) [SFinite ν₀] [IsProbabilityMeasure μ₀]
    (g : α → β → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) :
    IsMarkovKernel (fiberGibbsKernel ν₀ μ₀ g hg) := by
  have : IsMarkovKernel (exactConditionalKernel ν₀ μ₀ g hg) :=
    isMarkovKernel_exactConditionalKernel ν₀ μ₀ g hg
  rw [fiberGibbsKernel]
  infer_instance

private lemma fiberGibbsKernel_apply_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α]
    (ν₀ μ₀ : Measure β) [SFinite ν₀] [IsProbabilityMeasure μ₀]
    (g : α → β → ℝ≥0∞) (hg : Measurable (Function.uncurry g))
    {U : Set ((α × β) × (α × β))} (hU : MeasurableSet U) (a : α) (b : β) :
    fiberGibbsKernel ν₀ μ₀ g hg (a, b) (Prod.mk (a, b) ⁻¹' U) =
      exactConditionalMeasure ν₀ μ₀ (g a) {b' : β | ((a, b), (a, b')) ∈ U} := by
  have hslice : MeasurableSet (Prod.mk (a, b) ⁻¹' U) :=
    (measurable_const.prodMk measurable_id) hU
  rw [fiberGibbsKernel_apply]
  have : IsProbabilityMeasure (exactConditionalMeasure ν₀ μ₀ (g a)) :=
    isProbabilityMeasure_exactConditionalMeasure ν₀ μ₀ (g a)
  rw [Measure.prod_apply hslice, lintegral_dirac]
  rfl

private lemma fiberGibbsKernel_compProd_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α]
    (μ_α : Measure α) (ν₀ μ₀ : Measure β) [SigmaFinite μ_α] [SigmaFinite ν₀]
    [IsProbabilityMeasure μ₀] (g : α → β → ℝ≥0∞) (hg : Measurable (Function.uncurry g))
    {U : Set ((α × β) × (α × β))} (hU : MeasurableSet U) :
    (((μ_α.prod ν₀).withDensity (Function.uncurry g)) ⊗ₘ fiberGibbsKernel ν₀ μ₀ g hg) U =
      ∫⁻ a, ∫⁻ b, g a b *
        exactConditionalMeasure ν₀ μ₀ (g a) {b' : β | ((a, b), (a, b')) ∈ U} ∂ν₀ ∂μ_α := by
  have : IsMarkovKernel (fiberGibbsKernel ν₀ μ₀ g hg) :=
    isMarkovKernel_fiberGibbsKernel ν₀ μ₀ g hg
  rw [Measure.compProd_apply hU]
  have hmeas_slice :
      Measurable (fun p : α × β ↦ fiberGibbsKernel ν₀ μ₀ g hg p (Prod.mk p ⁻¹' U)) :=
    (fiberGibbsKernel ν₀ μ₀ g hg).measurable_kernel_prodMk_left hU
  rw [lintegral_withDensity_eq_lintegral_mul _ hg hmeas_slice]
  have hmul_meas :
      Measurable (fun p : α × β ↦
        Function.uncurry g p * fiberGibbsKernel ν₀ μ₀ g hg p (Prod.mk p ⁻¹' U)) :=
    hg.mul hmeas_slice
  have hcongr :
      (fun p : α × β ↦ Function.uncurry g p * fiberGibbsKernel ν₀ μ₀ g hg p (Prod.mk p ⁻¹' U)) =
        fun p : α × β ↦ g p.1 p.2 *
          exactConditionalMeasure ν₀ μ₀ (g p.1) {b' : β | ((p.1, p.2), (p.1, b')) ∈ U} := by
    ext ⟨a, b⟩
    exact congrArg (g a b * ·) (fiberGibbsKernel_apply_preimage ν₀ μ₀ g hg hU a b)
  rw [hcongr] at hmul_meas
  simp only [Pi.mul_apply]
  rw [hcongr]
  exact lintegral_prod _ hmul_meas.aemeasurable

/-- Detailed balance (`Kernel.IsReversible`) of `fiberGibbsKernel` with respect to
$(\mu_\alpha \otimes \nu_0).\mathrm{withDensity}(\mathrm{uncurry}\ g)$ whenever
$\int g(a, b)\,d\nu_0(b) < \infty$ for $\mu_\alpha$-almost every $a$. -/
theorem isReversible_fiberGibbsKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α]
    (μ_α : Measure α) (ν₀ μ₀ : Measure β) [SigmaFinite μ_α] [SigmaFinite ν₀]
    [IsProbabilityMeasure μ₀] (g : α → β → ℝ≥0∞) (hg : Measurable (Function.uncurry g))
    (hfin : ∀ᵐ a ∂μ_α, ∫⁻ b, g a b ∂ν₀ ≠ ⊤) :
    (fiberGibbsKernel ν₀ μ₀ g hg).IsReversible
      ((μ_α.prod ν₀).withDensity (Function.uncurry g)) := by
  have : IsMarkovKernel (fiberGibbsKernel ν₀ μ₀ g hg) :=
    isMarkovKernel_fiberGibbsKernel ν₀ μ₀ g hg
  refine isReversible_of_map_swap_compProd ?_
  ext U hU
  rw [Measure.map_apply measurable_swap hU,
    fiberGibbsKernel_compProd_apply μ_α ν₀ μ₀ g hg (measurable_swap hU),
    fiberGibbsKernel_compProd_apply μ_α ν₀ μ₀ g hg hU]
  refine lintegral_congr_ae (hfin.mono fun a ha ↦ ?_)
  dsimp only
  set Z : ℝ≥0∞ := ∫⁻ b, g a b ∂ν₀
  by_cases hZ0 : Z = 0
  · have hae : (fun b ↦ g a b) =ᵐ[ν₀] 0 := (lintegral_eq_zero_iff hg.of_uncurry_left).mp hZ0
    have h1 : (∫⁻ b, g a b *
        exactConditionalMeasure ν₀ μ₀ (g a)
          {b' : β | ((a, b), (a, b')) ∈ Prod.swap ⁻¹' U} ∂ν₀) = 0 :=
      lintegral_eq_zero_of_ae_eq_zero (hae.mono fun b hb ↦ by simp [hb])
    have h2 : (∫⁻ b, g a b *
        exactConditionalMeasure ν₀ μ₀ (g a) {b' : β | ((a, b), (a, b')) ∈ U} ∂ν₀) = 0 :=
      lintegral_eq_zero_of_ae_eq_zero (hae.mono fun b hb ↦ by simp [hb])
    rw [h1, h2]
  · have hcond : exactConditionalMeasure ν₀ μ₀ (g a) = Z⁻¹ • ν₀.withDensity (g a) := by
      simp only [exactConditionalMeasure, Z, hZ0, ha, ne_eq, not_false_eq_true, and_self,
        ↓reduceIte, normalizedDensityMeasure_def]
    have hinner : ∀ (V : Set ((α × β) × (α × β))) (hV : MeasurableSet V),
        (∫⁻ b, g a b *
          exactConditionalMeasure ν₀ μ₀ (g a) {b' : β | ((a, b), (a, b')) ∈ V} ∂ν₀) =
          Z⁻¹ * ∫⁻ b, ∫⁻ b',
            {q : β × β | ((a, q.1), (a, q.2)) ∈ V}.indicator
              (fun q : β × β ↦ g a q.1 * g a q.2) (b, b') ∂ν₀ ∂ν₀ := by
      intro V hV
      have hV' : MeasurableSet {q : β × β | ((a, q.1), (a, q.2)) ∈ V} :=
        ((measurable_const.prodMk measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd)) hV
      have hrew_b : ∀ b : β,
          g a b * exactConditionalMeasure ν₀ μ₀ (g a) {b' : β | ((a, b), (a, b')) ∈ V} =
            Z⁻¹ * ∫⁻ b',
              {q : β × β | ((a, q.1), (a, q.2)) ∈ V}.indicator
                (fun q : β × β ↦ g a q.1 * g a q.2) (b, b') ∂ν₀ := fun b ↦ by
        have hslice_b : MeasurableSet {b' : β | ((a, b), (a, b')) ∈ V} :=
          (measurable_const.prodMk (measurable_const.prodMk measurable_id)) hV
        rw [hcond, smul_apply, withDensity_apply _ hslice_b, smul_eq_mul, ← mul_assoc,
          mul_comm (g a b) Z⁻¹, mul_assoc,
          ← lintegral_indicator hslice_b (g a),
          ← lintegral_const_mul _ (hg.of_uncurry_left.indicator hslice_b)]
        congr 1
        refine lintegral_congr fun b' ↦ ?_
        by_cases hmem : ((a, b), (a, b')) ∈ V <;> simp [hmem]
      simp_rw [hrew_b]
      have hm_inner : Measurable (fun b : β ↦
          ∫⁻ b', {q : β × β | ((a, q.1), (a, q.2)) ∈ V}.indicator
            (fun q : β × β ↦ g a q.1 * g a q.2) (b, b') ∂ν₀) :=
        (((hg.of_uncurry_left.comp measurable_fst).mul
          (hg.of_uncurry_left.comp measurable_snd)).indicator hV').lintegral_prod_right'
      rw [lintegral_const_mul _ hm_inner]
    rw [hinner (Prod.swap ⁻¹' U) (measurable_swap hU), hinner U hU]
    congr 1
    have hV_U : MeasurableSet {q : β × β | ((a, q.1), (a, q.2)) ∈ U} :=
      ((measurable_const.prodMk measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd)) hU
    have hm_prod : Measurable (fun q : β × β ↦
        {q : β × β | ((a, q.1), (a, q.2)) ∈ U}.indicator
          (fun q : β × β ↦ g a q.1 * g a q.2) q) :=
      ((hg.of_uncurry_left.comp measurable_fst).mul
        (hg.of_uncurry_left.comp measurable_snd)).indicator hV_U
    have hswap_ind : ∀ b b' : β,
        {q : β × β | ((a, q.1), (a, q.2)) ∈ Prod.swap ⁻¹' U}.indicator
          (fun q : β × β ↦ g a q.1 * g a q.2) (b, b') =
        {q : β × β | ((a, q.1), (a, q.2)) ∈ U}.indicator
          (fun q : β × β ↦ g a q.1 * g a q.2) (b', b) := fun b b' ↦ by
      by_cases hmem : ((a, b'), (a, b)) ∈ U
      · simp [hmem, mul_comm]
      · simp [hmem]
    simp_rw [hswap_ind]
    exact lintegral_lintegral_swap (hm_prod.comp measurable_swap).aemeasurable

/-- Single-coordinate Gibbs update kernel pulled back along a measurable coordinate splitting
$e : X \simeq^m \alpha \times \beta$. -/
noncomputable def coordGibbsKernel {X α β : Type*} [MeasurableSpace X] [MeasurableSpace α]
    [MeasurableSpace β] (e : X ≃ᵐ α × β) (ν₀ μ₀ : Measure β) [SFinite ν₀]
    (w : X → ℝ≥0∞) (hw : Measurable w) : Kernel X X :=
  Kernel.map
    (Kernel.comap
      (fiberGibbsKernel ν₀ μ₀ (fun a b ↦ w (e.symm (a, b))) (hw.comp e.symm.measurable))
      e e.measurable)
    e.symm

theorem isMarkovKernel_coordGibbsKernel {X α β : Type*} [MeasurableSpace X] [MeasurableSpace α]
    [MeasurableSpace β] (e : X ≃ᵐ α × β) (ν₀ μ₀ : Measure β) [SFinite ν₀]
    [IsProbabilityMeasure μ₀] (w : X → ℝ≥0∞) (hw : Measurable w) :
    IsMarkovKernel (coordGibbsKernel e ν₀ μ₀ w hw) := by
  have : IsMarkovKernel
      (fiberGibbsKernel ν₀ μ₀ (fun a b ↦ w (e.symm (a, b))) (hw.comp e.symm.measurable)) :=
    isMarkovKernel_fiberGibbsKernel ν₀ μ₀ _ _
  have : IsMarkovKernel
      ((fiberGibbsKernel ν₀ μ₀ (fun a b ↦ w (e.symm (a, b))) (hw.comp e.symm.measurable)).comap
        e e.measurable) := inferInstance
  rw [coordGibbsKernel]
  exact Kernel.IsMarkovKernel.map _ e.symm.measurable

/-- Every single-coordinate Gibbs update `coordGibbsKernel` leaves the weighted measure
$\mu_X.\mathrm{withDensity}(w)$ invariant whenever $e$ pushes $\mu_X$ forward to
$\mu_\alpha \otimes \nu_0$ and the fiber normalizing constant is $\mu_\alpha$-a.e. finite. -/
theorem invariant_coordGibbsKernel {X α β : Type*} [MeasurableSpace X] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α]
    (μ_X : Measure X) (μ_α : Measure α) (ν₀ μ₀ : Measure β)
    [SigmaFinite μ_α] [SigmaFinite ν₀] [IsProbabilityMeasure μ₀]
    (e : X ≃ᵐ α × β) (he : MeasurePreserving e μ_X (μ_α.prod ν₀))
    (w : X → ℝ≥0∞) (hw : Measurable w)
    (hfin : ∀ᵐ a ∂μ_α, ∫⁻ b, w (e.symm (a, b)) ∂ν₀ ≠ ⊤) :
    (coordGibbsKernel e ν₀ μ₀ w hw).Invariant (μ_X.withDensity w) := by
  have : IsMarkovKernel (coordGibbsKernel e ν₀ μ₀ w hw) :=
    isMarkovKernel_coordGibbsKernel e ν₀ μ₀ w hw
  let g : α → β → ℝ≥0∞ := fun a b ↦ w (e.symm (a, b))
  have hg : Measurable (Function.uncurry g) := hw.comp e.symm.measurable
  have : IsMarkovKernel (fiberGibbsKernel ν₀ μ₀ g hg) :=
    isMarkovKernel_fiberGibbsKernel ν₀ μ₀ g hg
  have hrev := isReversible_fiberGibbsKernel μ_α ν₀ μ₀ g hg hfin
  have hinv_prod : (fiberGibbsKernel ν₀ μ₀ g hg).Invariant
      ((μ_α.prod ν₀).withDensity (Function.uncurry g)) :=
    hrev.invariant
  rw [Kernel.Invariant] at hinv_prod ⊢
  have hpush : (μ_X.withDensity w).map e = (μ_α.prod ν₀).withDensity (Function.uncurry g) := by
    ext S hS
    rw [Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS),
      withDensity_apply _ hS, ← he.map_eq, setLIntegral_map hS hg e.measurable]
    simp only [Function.uncurry, g]
    exact setLIntegral_congr_fun (e.measurable hS) fun x _ ↦ by simp
  have hpull : μ_X.withDensity w =
      ((μ_α.prod ν₀).withDensity (Function.uncurry g)).map e.symm := by
    rw [← hpush, Measure.map_map e.symm.measurable e.measurable]
    simp
  ext S hS
  rw [hpull, Measure.bind_apply hS (coordGibbsKernel e ν₀ μ₀ w hw).aemeasurable,
    Measure.map_apply e.symm.measurable hS,
    lintegral_map (Kernel.measurable_coe _ hS) e.symm.measurable]
  have hbind : ∀ p : α × β,
      coordGibbsKernel e ν₀ μ₀ w hw (e.symm p) S =
        fiberGibbsKernel ν₀ μ₀ g hg p (e.symm ⁻¹' S) := fun p ↦ by
    rw [coordGibbsKernel, Kernel.map_apply' _ e.symm.measurable _ hS,
      Kernel.comap_apply _ e.measurable]
    simp [g]
  simp_rw [hbind]
  rw [← Measure.bind_apply (e.symm.measurable hS) (fiberGibbsKernel ν₀ μ₀ g hg).aemeasurable,
    hinv_prod]

@[instance_reducible]
private def notNeUnique {n : ℕ} (i : Fin n) : Unique {k : Fin n // ¬ k ≠ i} where
  default := ⟨i, not_not.mpr rfl⟩
  uniq := fun ⟨_, hk⟩ ↦ Subtype.ext (not_not.mp hk)

/-- Coordinate splitting `(Fin n → β) ≃ᵐ ({k : Fin n // k ≠ i} → β) × β` isolating
coordinate `i`. -/
noncomputable def piCoordEquiv (β : Type*) [MeasurableSpace β] {n : ℕ} (i : Fin n) :
    (Fin n → β) ≃ᵐ ({k : Fin n // k ≠ i} → β) × β :=
  let _ : Unique {k : Fin n // ¬ k ≠ i} := notNeUnique i
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ β) (fun k : Fin n ↦ k ≠ i)).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piUnique _))

theorem piCoordEquiv_symm_self {β : Type*} [MeasurableSpace β] {n : ℕ} (i : Fin n)
    (rest : {k : Fin n // k ≠ i} → β) (y : β) :
    (piCoordEquiv β i).symm (rest, y) i = y := by
  let _ : Unique {k : Fin n // ¬ k ≠ i} := notNeUnique i
  simp [piCoordEquiv, MeasurableEquiv.piEquivPiSubtypeProd]
  rfl

theorem piCoordEquiv_symm_of_ne {β : Type*} [MeasurableSpace β] {n : ℕ} (i : Fin n)
    (rest : {k : Fin n // k ≠ i} → β) (y : β) {k : Fin n} (hk : k ≠ i) :
    (piCoordEquiv β i).symm (rest, y) k = rest ⟨k, hk⟩ := by
  let _ : Unique {k : Fin n // ¬ k ≠ i} := notNeUnique i
  simp [piCoordEquiv, MeasurableEquiv.piEquivPiSubtypeProd, hk]
  rfl

theorem measurePreserving_piCoordEquiv {β : Type*} [MeasurableSpace β] (μ₀ : Measure β)
    [SigmaFinite μ₀] {n : ℕ} (i : Fin n) :
    MeasurePreserving (piCoordEquiv β i)
      (Measure.pi fun _ : Fin n ↦ μ₀)
      ((Measure.pi fun _ : {k : Fin n // k ≠ i} ↦ μ₀).prod μ₀) := by
  let _ : Unique {k : Fin n // ¬ k ≠ i} := notNeUnique i
  unfold piCoordEquiv
  exact (MeasurePreserving.id _ |>.prod (measurePreserving_piUnique _)).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ μ₀) (fun k : Fin n ↦ k ≠ i))

end CoordinateGibbsKernel

section SequentialKernelComposition

/-- Sequential composition of a finite list of transition kernels from left to right. -/
noncomputable def composeKernelList {X : Type*} [MeasurableSpace X] :
    List (Kernel X X) → Kernel X X
  | [] => Kernel.id
  | κ :: κs => (composeKernelList κs) ∘ₖ κ

theorem isMarkovKernel_composeKernelList {X : Type*} [MeasurableSpace X]
    (κs : List (Kernel X X)) (hκs : ∀ κ ∈ κs, IsMarkovKernel κ) :
    IsMarkovKernel (composeKernelList κs) := by
  induction κs with
  | nil => rw [composeKernelList]; infer_instance
  | cons κ κs ih =>
    rw [composeKernelList]
    have : IsMarkovKernel κ := hκs κ List.mem_cons_self
    have : IsMarkovKernel (composeKernelList κs) :=
      ih fun κ' hmem ↦ hκs κ' (List.mem_cons_of_mem _ hmem)
    infer_instance

theorem invariant_composeKernelList {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (κs : List (Kernel X X)) (hκs : ∀ κ ∈ κs, κ.Invariant μ) :
    (composeKernelList κs).Invariant μ := by
  induction κs with
  | nil =>
    rw [composeKernelList, Kernel.Invariant]
    ext s hs
    rw [Measure.bind_apply hs Kernel.id.aemeasurable]
    simp only [Kernel.id_apply, Measure.dirac_apply' _ hs]
    exact lintegral_indicator_one hs
  | cons κ κs ih =>
    rw [composeKernelList]
    exact (ih fun κ' hmem ↦ hκs κ' (List.mem_cons_of_mem _ hmem)).comp
      (hκs κ List.mem_cons_self)

end SequentialKernelComposition

end Papers.arxiv_2411_08338

end
