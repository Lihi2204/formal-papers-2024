/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Viktoria
   Fodor, "A Hierarchical Federated Learning Approach for the Internet of Things",
   arXiv:2403.01540 (v1), https://arxiv.org/abs/2403.01540. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_01540/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product-Space Martingale Orthogonality and Second-Moment Propagation

Helper lemmas on finite product probability spaces for `L^2` propagation through Markov kernels,
orthogonal decomposition of conditional zero-mean increments, independent coordinate sum Pythagorean
identities, and adapted step-by-step martingale-difference sums.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2403_01540

section LpAndKernelPropagation

/-- Finite-sum closure of `MemLp f p μ` for `1 ≤ p`. -/
theorem memLp_sum_fun {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (_hp : 1 ≤ p)
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have h1 : MemLp (f a) p μ := hf a (Finset.mem_insert_self a s)
    have h2 : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

/-- Composition of a strongly measurable `L^2` random variable `X : Ω₁ → E₁` with a jointly
strongly measurable stochastic kernel `K : E₁ → Ω₂ → E₂` whose second moment grows at most
quadratically yields a strongly measurable `L^2` random variable on `P₁.prod P₂`. -/
theorem memLp_two_comp_kernel {Ω₁ Ω₂ E₁ E₂ : Type*}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {mE₁ : MeasurableSpace E₁}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [NormedAddCommGroup E₁] [BorelSpace E₁] [NormedAddCommGroup E₂]
    {X : Ω₁ → E₁} (hX_meas : StronglyMeasurable X) (hX : MemLp X 2 P₁)
    {K : E₁ → Ω₂ → E₂} (hK_meas : StronglyMeasurable (Function.uncurry K))
    (hK_int : ∀ x, Integrable (fun u ↦ ‖K x u‖ ^ 2) P₂)
    {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hK_bound : ∀ x, ∫ u, ‖K x u‖ ^ 2 ∂P₂ ≤ a + b * ‖x‖ ^ 2) :
    MemLp (fun z : Ω₁ × Ω₂ ↦ K (X z.1) z.2) 2 (P₁.prod P₂) := by
  have hY_meas : StronglyMeasurable (fun z : Ω₁ × Ω₂ ↦ K (X z.1) z.2) :=
    hK_meas.comp_measurable (hX_meas.measurable.prodMap measurable_id)
  rw [memLp_two_iff_integrable_sq_norm hY_meas.aestronglyMeasurable]
  have hsq_meas : AEStronglyMeasurable (fun z : Ω₁ × Ω₂ ↦ ‖K (X z.1) z.2‖ ^ 2) (P₁.prod P₂) :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable hY_meas.aestronglyMeasurable
  rw [integrable_prod_iff hsq_meas]
  refine ⟨Eventually.of_forall fun ω₁ ↦ hK_int (X ω₁), ?_⟩
  have hdom : Integrable (fun ω₁ ↦ a + b * ‖X ω₁‖ ^ 2) P₁ :=
    (integrable_const a).add ((hX.integrable_norm_pow (by norm_num)).const_mul b)
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  refine hdom.mono' ?_ (Eventually.of_forall fun ω₁ ↦ ?_)
  · simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hsq_meas.integral_prod_right'
  · have hnn : 0 ≤ ∫ u, ‖K (X ω₁) u‖ ^ 2 ∂P₂ :=
      integral_nonneg fun u ↦ sq_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact hK_bound (X ω₁)

/-- A coordinate projection `(ω₁, u) ↦ f (ω₁, u i)` of an `L^2` family on `P₁.prod (P₂ i)` is
`MemLp 2` on `P₁.prod (Measure.pi P₂)`. -/
theorem memLp_two_prod_pi_eval {Ω₁ Ω₂ ι E : Type*} [Fintype ι]
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : ι → Measure Ω₂}
    [IsProbabilityMeasure P₁] [∀ i, IsProbabilityMeasure (P₂ i)]
    [NormedAddCommGroup E]
    (i : ι) {f : Ω₁ × Ω₂ → E} (hf : MemLp f 2 (P₁.prod (P₂ i))) :
    MemLp (fun z : Ω₁ × (ι → Ω₂) ↦ f (z.1, z.2 i)) 2 (P₁.prod (Measure.pi P₂)) := by
  have hmp : MeasurePreserving (fun z : Ω₁ × (ι → Ω₂) ↦ (z.1, z.2 i))
      (P₁.prod (Measure.pi P₂)) (P₁.prod (P₂ i)) :=
    (MeasurePreserving.id P₁).prod (measurePreserving_eval P₂ i)
  exact hf.comp_measurePreserving hmp

private lemma integrable_inner_of_memLp_two {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) μ :=
    continuous_inner.comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk
      hg.aestronglyMeasurable)
  have hdom : Integrable (fun ω ↦ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) μ :=
    (hf.integrable_norm_pow (by norm_num)).add (hg.integrable_norm_pow (by norm_num))
  refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : |⟪f ω, g ω⟫_ℝ| ≤ ‖f ω‖ * ‖g ω‖ := abs_real_inner_le_norm (f ω) (g ω)
  have h2 : ‖f ω‖ * ‖g ω‖ ≤ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2 := by nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]
  exact h1.trans h2

/-- Orthogonal squared-norm decomposition on a product probability space: if `X : Ω₁ → E` is in
`L^2(P₁)` and `Y : Ω₁ × Ω₂ → E` is in `L^2(P₁.prod P₂)` with `∀ ω₁, ∫ ω₂, Y (ω₁, ω₂) ∂P₂ = 0`,
then `∫ z, ‖X z.1 + Y z‖^2 = ∫ ω₁, ‖X ω₁‖^2 + ∫ z, ‖Y z‖^2`. -/
theorem integral_prod_add_norm_sq {Ω₁ Ω₂ E : Type*}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Ω₁ → E} (hX : MemLp X 2 P₁)
    {Y : Ω₁ × Ω₂ → E} (hY : MemLp Y 2 (P₁.prod P₂))
    (hY_zero : ∀ ω₁, ∫ ω₂, Y (ω₁, ω₂) ∂P₂ = 0) :
    ∫ z : Ω₁ × Ω₂, ‖X z.1 + Y z‖ ^ 2 ∂(P₁.prod P₂) =
      ∫ ω₁ : Ω₁, ‖X ω₁‖ ^ 2 ∂P₁ + ∫ z : Ω₁ × Ω₂, ‖Y z‖ ^ 2 ∂(P₁.prod P₂) := by
  have hX' : MemLp (fun z : Ω₁ × Ω₂ ↦ X z.1) 2 (P₁.prod P₂) := hX.comp_fst P₂
  have hX_sq : Integrable (fun z : Ω₁ × Ω₂ ↦ ‖X z.1‖ ^ 2) (P₁.prod P₂) :=
    hX'.integrable_norm_pow (by norm_num)
  have hY_sq : Integrable (fun z : Ω₁ × Ω₂ ↦ ‖Y z‖ ^ 2) (P₁.prod P₂) :=
    hY.integrable_norm_pow (by norm_num)
  have hinner : Integrable (fun z : Ω₁ × Ω₂ ↦ ⟪X z.1, Y z⟫_ℝ) (P₁.prod P₂) :=
    integrable_inner_of_memLp_two hX' hY
  have h2inner : Integrable (fun z : Ω₁ × Ω₂ ↦ 2 * ⟪X z.1, Y z⟫_ℝ) (P₁.prod P₂) :=
    hinner.const_mul 2
  have hcross_zero : ∫ z : Ω₁ × Ω₂, ⟪X z.1, Y z⟫_ℝ ∂(P₁.prod P₂) = 0 := by
    rw [integral_prod _ hinner]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(hY.integrable one_le_two).prod_right_ae] with ω₁ hω₁
    change ∫ y : Ω₂, innerSL ℝ (X ω₁) (Y (ω₁, y)) ∂P₂ = 0
    rw [ContinuousLinearMap.integral_comp_comm (innerSL ℝ (X ω₁)) hω₁, hY_zero ω₁,
      map_zero]
  have hfst : ∫ z : Ω₁ × Ω₂, ‖X z.1‖ ^ 2 ∂(P₁.prod P₂) = ∫ ω₁ : Ω₁, ‖X ω₁‖ ^ 2 ∂P₁ := by
    rw [integral_fun_fst (fun ω₁ ↦ ‖X ω₁‖ ^ 2)]
    simp
  have h2cross : ∫ z : Ω₁ × Ω₂, 2 * ⟪X z.1, Y z⟫_ℝ ∂(P₁.prod P₂) = 0 := by
    rw [integral_const_mul, hcross_zero, mul_zero]
  calc ∫ z : Ω₁ × Ω₂, ‖X z.1 + Y z‖ ^ 2 ∂(P₁.prod P₂)
      = ∫ z : Ω₁ × Ω₂, (‖X z.1‖ ^ 2 + 2 * ⟪X z.1, Y z⟫_ℝ) + ‖Y z‖ ^ 2 ∂(P₁.prod P₂) := by
          congr 1; ext z; rw [norm_add_sq_real]
    _ = ∫ z : Ω₁ × Ω₂, (‖X z.1‖ ^ 2 + 2 * ⟪X z.1, Y z⟫_ℝ) ∂(P₁.prod P₂) +
          ∫ z : Ω₁ × Ω₂, ‖Y z‖ ^ 2 ∂(P₁.prod P₂) :=
          integral_add (hX_sq.add h2inner) hY_sq
    _ = (∫ z : Ω₁ × Ω₂, ‖X z.1‖ ^ 2 ∂(P₁.prod P₂) +
          ∫ z : Ω₁ × Ω₂, 2 * ⟪X z.1, Y z⟫_ℝ ∂(P₁.prod P₂)) +
          ∫ z : Ω₁ × Ω₂, ‖Y z‖ ^ 2 ∂(P₁.prod P₂) := by
          rw [integral_add hX_sq h2inner]
    _ = ∫ ω₁ : Ω₁, ‖X ω₁‖ ^ 2 ∂P₁ + ∫ z : Ω₁ × Ω₂, ‖Y z‖ ^ 2 ∂(P₁.prod P₂) := by
          rw [hfst, h2cross, add_zero]

/-- Conditional inner-product expectation identity on `P₁.prod P₂`: if `X : Ω₁ → E` is in
`L^2(P₁)` and `Y : Ω₁ × Ω₂ → E` is in `L^2(P₁.prod P₂)`, then
`∫ z, ⟪X z.1, Y z⟫_ℝ = ∫ ω₁, ⟪X ω₁, ∫ ω₂, Y (ω₁, ω₂) ∂P₂⟫_ℝ`. -/
theorem integral_prod_inner {Ω₁ Ω₂ E : Type*}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Ω₁ → E} (hX : MemLp X 2 P₁)
    {Y : Ω₁ × Ω₂ → E} (hY : MemLp Y 2 (P₁.prod P₂)) :
    ∫ z : Ω₁ × Ω₂, ⟪X z.1, Y z⟫_ℝ ∂(P₁.prod P₂) =
      ∫ ω₁ : Ω₁, ⟪X ω₁, ∫ ω₂ : Ω₂, Y (ω₁, ω₂) ∂P₂⟫_ℝ ∂P₁ := by
  have hX' : MemLp (fun z : Ω₁ × Ω₂ ↦ X z.1) 2 (P₁.prod P₂) := hX.comp_fst P₂
  have hinner : Integrable (fun z : Ω₁ × Ω₂ ↦ ⟪X z.1, Y z⟫_ℝ) (P₁.prod P₂) :=
    integrable_inner_of_memLp_two hX' hY
  rw [integral_prod _ hinner]
  refine integral_congr_ae ?_
  filter_upwards [(hY.integrable one_le_two).prod_right_ae] with ω₁ hω₁
  exact ContinuousLinearMap.integral_comp_comm (innerSL ℝ (X ω₁)) hω₁

end LpAndKernelPropagation

section IndependentSumAndMartingale

private lemma nonempty_of_prob {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : P Set.univ = 1 := IsProbabilityMeasure.measure_univ
  rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
  exact one_ne_zero h1.symm

private lemma integral_fin_pi_zero_mean_sum_norm_sq {Ω₁ Ω₂ E : Type*}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    (P₂ : Fin n → Measure Ω₂) [∀ i, IsProbabilityMeasure (P₂ i)]
    (Y : Fin n → Ω₁ → Ω₂ → E)
    (hY_L2 : ∀ i : Fin n, MemLp (fun z : Ω₁ × Ω₂ ↦ Y i z.1 z.2) 2 (P₁.prod (P₂ i)))
    (hY_zero : ∀ i ω₁, ∫ u, Y i ω₁ u ∂(P₂ i) = 0) :
    ∫ z : Ω₁ × (Fin n → Ω₂), ‖∑ i : Fin n, Y i z.1 (z.2 i)‖ ^ 2
        ∂(P₁.prod (Measure.pi P₂)) =
      ∑ i : Fin n, ∫ z : Ω₁ × Ω₂, ‖Y i z.1 z.2‖ ^ 2 ∂(P₁.prod (P₂ i)) := by
  induction n generalizing P₁ with
  | zero => simp
  | succ n ih =>
    let P₂' : Fin n → Measure Ω₂ := fun j ↦ P₂ j.succ
    let Y' : ∀ j : Fin n, Ω₁ → Ω₂ → E := fun j ↦ Y j.succ
    have hY'_L2 : ∀ j : Fin n, MemLp (fun z : Ω₁ × Ω₂ ↦ Y' j z.1 z.2) 2 (P₁.prod (P₂' j)) :=
      fun j ↦ hY_L2 j.succ
    have hY'_zero : ∀ j ω₁, ∫ u, Y' j ω₁ u ∂(P₂' j) = 0 := fun j ↦ hY_zero j.succ
    let ePi : (Fin (n + 1) → Ω₂) ≃ᵐ Ω₂ × (Fin n → Ω₂) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω₂) 0
    have hmpPi : MeasurePreserving ePi (Measure.pi P₂) ((P₂ 0).prod (Measure.pi P₂')) :=
      measurePreserving_piFinSuccAbove P₂ 0
    let eAll : (Ω₁ × (Fin (n + 1) → Ω₂)) ≃ᵐ ((Ω₁ × (Fin n → Ω₂)) × Ω₂) :=
      ((MeasurableEquiv.refl Ω₁).prodCongr (ePi.trans MeasurableEquiv.prodComm)).trans
        MeasurableEquiv.prodAssoc.symm
    have hmpAll : MeasurePreserving eAll (P₁.prod (Measure.pi P₂))
        ((P₁.prod (Measure.pi P₂')).prod (P₂ 0)) :=
      ((MeasurePreserving.id P₁).prod (hmpPi.trans Measure.measurePreserving_swap)).trans
        (measurePreserving_prodAssoc P₁ (Measure.pi P₂') (P₂ 0)).symm
    have heAll_symm : ∀ (ω₁ : Ω₁) (uRest : Fin n → Ω₂) (u₀ : Ω₂),
        eAll.symm ((ω₁, uRest), u₀) =
          (ω₁, Fin.insertNth (α := fun _ : Fin (n + 1) ↦ Ω₂) 0 u₀ uRest) :=
      fun _ _ _ ↦ rfl
    rw [← hmpAll.symm.integral_comp eAll.symm.measurableEmbedding]
    have hrew :
        (fun w : (Ω₁ × (Fin n → Ω₂)) × Ω₂ ↦
          ‖∑ i : Fin (n + 1), Y i (eAll.symm w).1 ((eAll.symm w).2 i)‖ ^ 2) =
        fun w : (Ω₁ × (Fin n → Ω₂)) × Ω₂ ↦
          ‖(∑ j : Fin n, Y' j w.1.1 (w.1.2 j)) + Y 0 w.1.1 w.2‖ ^ 2 := by
      ext ⟨⟨ω₁, uRest⟩, u₀⟩
      rw [heAll_symm, Fin.sum_univ_succ]
      have h0_eq :
          Fin.insertNth (α := fun _ : Fin (n + 1) ↦ Ω₂) (0 : Fin (n + 1)) u₀ uRest 0 = u₀ :=
        Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) ↦ Ω₂) (0 : Fin (n + 1)) u₀ uRest
      have hsucc_eq : ∀ j : Fin n,
          Fin.insertNth (α := fun _ : Fin (n + 1) ↦ Ω₂) (0 : Fin (n + 1)) u₀ uRest j.succ =
            uRest j := fun j ↦ by
        rw [← Fin.zero_succAbove j]
        exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) ↦ Ω₂)
          (0 : Fin (n + 1)) u₀ uRest j
      simp_rw [h0_eq, hsucc_eq, Y']
      rw [add_comm]
    rw [hrew]
    have hX_L2 : MemLp (fun w : Ω₁ × (Fin n → Ω₂) ↦ ∑ j : Fin n, Y' j w.1 (w.2 j)) 2
        (P₁.prod (Measure.pi P₂')) :=
      memLp_sum_fun (by norm_num) Finset.univ fun j _ ↦ memLp_two_prod_pi_eval j (hY'_L2 j)
    let eFst : ((Ω₁ × (Fin n → Ω₂)) × Ω₂) ≃ᵐ ((Ω₁ × Ω₂) × (Fin n → Ω₂)) :=
      MeasurableEquiv.prodAssoc.trans
        (((MeasurableEquiv.refl Ω₁).prodCongr MeasurableEquiv.prodComm).trans
          MeasurableEquiv.prodAssoc.symm)
    have hmpFst : MeasurePreserving eFst ((P₁.prod (Measure.pi P₂')).prod (P₂ 0))
        ((P₁.prod (P₂ 0)).prod (Measure.pi P₂')) :=
      (measurePreserving_prodAssoc P₁ (Measure.pi P₂') (P₂ 0)).trans
        (((MeasurePreserving.id P₁).prod Measure.measurePreserving_swap).trans
          (measurePreserving_prodAssoc P₁ (P₂ 0) (Measure.pi P₂')).symm)
    have hY0_L2 : MemLp (fun w : (Ω₁ × (Fin n → Ω₂)) × Ω₂ ↦ Y 0 w.1.1 w.2) 2
        ((P₁.prod (Measure.pi P₂')).prod (P₂ 0)) := by
      have hcomp : (fun w : (Ω₁ × (Fin n → Ω₂)) × Ω₂ ↦ Y 0 w.1.1 w.2) =
          (fun q : (Ω₁ × Ω₂) × (Fin n → Ω₂) ↦ Y 0 q.1.1 q.1.2) ∘ eFst := by
        ext ⟨⟨ω₁, uRest⟩, u₀⟩
        rfl
      rw [hcomp]
      exact ((hY_L2 0).comp_fst (Measure.pi P₂')).comp_measurePreserving hmpFst
    rw [integral_prod_add_norm_sq hX_L2 hY0_L2 (fun w ↦ hY_zero 0 w.1)]
    have hih := ih P₂' Y' hY'_L2 hY'_zero
    have h0_eq :
        ∫ w : (Ω₁ × (Fin n → Ω₂)) × Ω₂, ‖Y 0 w.1.1 w.2‖ ^ 2
          ∂((P₁.prod (Measure.pi P₂')).prod (P₂ 0)) =
        ∫ z : Ω₁ × Ω₂, ‖Y 0 z.1 z.2‖ ^ 2 ∂(P₁.prod (P₂ 0)) := by
      have h1 :
          ∫ w : (Ω₁ × (Fin n → Ω₂)) × Ω₂, ‖Y 0 w.1.1 w.2‖ ^ 2
            ∂((P₁.prod (Measure.pi P₂')).prod (P₂ 0)) =
          ∫ q : (Ω₁ × Ω₂) × (Fin n → Ω₂), ‖Y 0 q.1.1 q.1.2‖ ^ 2
            ∂((P₁.prod (P₂ 0)).prod (Measure.pi P₂')) :=
        hmpFst.integral_comp' (g := fun q : (Ω₁ × Ω₂) × (Fin n → Ω₂) ↦ ‖Y 0 q.1.1 q.1.2‖ ^ 2)
      rw [h1, integral_fun_fst (fun z : Ω₁ × Ω₂ ↦ ‖Y 0 z.1 z.2‖ ^ 2)]
      simp
    rw [hih, h0_eq, add_comm, Fin.sum_univ_succ]

/-- Pythagorean identity for an independent zero-mean coordinate sum indexed by any finite type
`ι` on `P₁.prod (Measure.pi P₂)`. -/
theorem integral_pi_zero_mean_sum_norm_sq {Ω₁ Ω₂ ι E : Type*} [Fintype ι]
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : ι → Measure Ω₂}
    [IsProbabilityMeasure P₁] [∀ i, IsProbabilityMeasure (P₂ i)]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Y : ι → Ω₁ → Ω₂ → E)
    (hY_L2 : ∀ i, MemLp (fun z : Ω₁ × Ω₂ ↦ Y i z.1 z.2) 2 (P₁.prod (P₂ i)))
    (hY_zero : ∀ i ω₁, ∫ u, Y i ω₁ u ∂(P₂ i) = 0) :
    ∫ z : Ω₁ × (ι → Ω₂), ‖∑ i : ι, Y i z.1 (z.2 i)‖ ^ 2 ∂(P₁.prod (Measure.pi P₂)) =
      ∑ i : ι, ∫ z : Ω₁ × Ω₂, ‖Y i z.1 z.2‖ ^ 2 ∂(P₁.prod (P₂ i)) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ePi : (Fin (Fintype.card ι) → Ω₂) ≃ᵐ (ι → Ω₂) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Ω₂) e
  have hmpPi : MeasurePreserving ePi (Measure.pi fun k ↦ P₂ (e k)) (Measure.pi P₂) :=
    measurePreserving_piCongrLeft P₂ e
  let eAll : (Ω₁ × (Fin (Fintype.card ι) → Ω₂)) ≃ᵐ (Ω₁ × (ι → Ω₂)) :=
    (MeasurableEquiv.refl Ω₁).prodCongr ePi
  have hmpAll : MeasurePreserving eAll
      (P₁.prod (Measure.pi fun k ↦ P₂ (e k))) (P₁.prod (Measure.pi P₂)) :=
    (MeasurePreserving.id P₁).prod hmpPi
  rw [← hmpAll.integral_comp eAll.measurableEmbedding]
  have hrew :
      (fun z : Ω₁ × (Fin (Fintype.card ι) → Ω₂) ↦
        ‖∑ i : ι, Y i (eAll z).1 ((eAll z).2 i)‖ ^ 2) =
      fun z : Ω₁ × (Fin (Fintype.card ι) → Ω₂) ↦ ‖∑ k, Y (e k) z.1 (z.2 k)‖ ^ 2 := by
    ext ⟨ω₁, v⟩
    congr 2
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change Y (e k) ω₁ (ePi v (e k)) = Y (e k) ω₁ (v k)
    simp [ePi, MeasurableEquiv.piCongrLeft]
  rw [hrew, integral_fin_pi_zero_mean_sum_norm_sq (Fintype.card ι)
    (fun k ↦ P₂ (e k)) (fun k ↦ Y (e k)) (fun k ↦ hY_L2 (e k)) (fun k ↦ hY_zero (e k)),
    ← e.sum_comp]

private lemma integral_fin_succ_adapted_zero_mean_sum_norm_sq {n : ℕ}
    {Ωs : Fin (n + 1) → Type*} {mΩ : ∀ j, MeasurableSpace (Ωs j)}
    (Ps : ∀ j, Measure (Ωs j)) [∀ j, IsProbabilityMeasure (Ps j)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (M : Fin (n + 1) → (∀ r, Ωs r) → E)
    (hM_L2 : ∀ j, MemLp (M j) 2 (Measure.pi Ps))
    (hM_adapt : ∀ j ω ω', (∀ r ≤ j, ω r = ω' r) → M j ω = M j ω')
    (hM_zero : ∀ j ω, ∫ x : Ωs j, M j (Function.update ω j x) ∂(Ps j) = 0)
    (m : ℕ) (hm : m ≤ n + 1) :
    ∫ ω : ∀ r, Ωs r, ‖∑ j : Fin (n + 1), if j.1 < m then M j ω else 0‖ ^ 2
        ∂(Measure.pi Ps) =
      ∑ j : Fin (n + 1),
        if j.1 < m then ∫ ω : ∀ r, Ωs r, ‖M j ω‖ ^ 2 ∂(Measure.pi Ps) else 0 := by
  let partialSum : ℕ → (∀ r, Ωs r) → E := fun k ω ↦
    ∑ j : Fin (n + 1), if j.1 < k then M j ω else 0
  change ∫ ω, ‖partialSum m ω‖ ^ 2 ∂(Measure.pi Ps) = _
  induction m with
  | zero => simp [partialSum]
  | succ m ih =>
    have hm_lt : m < n + 1 := by omega
    let j₀ : Fin (n + 1) := ⟨m, hm_lt⟩
    obtain ⟨x₀⟩ : Nonempty (Ωs j₀) := nonempty_of_prob (Ps j₀)
    let eSplit : (∀ r, Ωs r) ≃ᵐ ((∀ r : Fin n, Ωs (j₀.succAbove r)) × Ωs j₀) :=
      (MeasurableEquiv.piFinSuccAbove Ωs j₀).trans MeasurableEquiv.prodComm
    have hmpSplit : MeasurePreserving eSplit (Measure.pi Ps)
        ((Measure.pi fun r ↦ Ps (j₀.succAbove r)).prod (Ps j₀)) :=
      (measurePreserving_piFinSuccAbove Ps j₀).trans Measure.measurePreserving_swap
    let baseSum : (∀ r : Fin n, Ωs (j₀.succAbove r)) → E := fun ωRest ↦
      partialSum m (j₀.insertNth x₀ ωRest)
    have hbase_eq : ∀ ωRest (x : Ωs j₀),
        partialSum m (j₀.insertNth x ωRest) = baseSum ωRest := by
      intro ωRest _x
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · refine hM_adapt j _ _ fun r hr ↦ ?_
        have hr_lt : r.1 < m := Nat.lt_of_le_of_lt hr hj
        let r' : Fin n := ⟨r.1, by omega⟩
        have hr'_lt : r'.castSucc < j₀ := by simp [Fin.lt_def, r', j₀, hr_lt]
        have hr_eq : j₀.succAbove r' = r := by
          rw [Fin.succAbove_of_castSucc_lt j₀ r' hr'_lt]
          ext
          rfl
        rw [← hr_eq, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      · rfl
    have hpm_L2 : MemLp (partialSum m) 2 (Measure.pi Ps) := by
      refine memLp_sum_fun (by norm_num) Finset.univ fun _j _ ↦ ?_
      split_ifs
      · exact hM_L2 _j
      · exact (MemLp.zero : MemLp (0 : (∀ r, Ωs r) → E) 2 (Measure.pi Ps))
    have hprod_L2 : MemLp
        (fun w : (∀ r : Fin n, Ωs (j₀.succAbove r)) × Ωs j₀ ↦
          partialSum m (eSplit.symm w)) 2
        ((Measure.pi fun r ↦ Ps (j₀.succAbove r)).prod (Ps j₀)) :=
      hpm_L2.comp_measurePreserving hmpSplit.symm
    have heSplit_symm : ∀ (ωRest : ∀ r : Fin n, Ωs (j₀.succAbove r)) (x : Ωs j₀),
        eSplit.symm (ωRest, x) = j₀.insertNth x ωRest := fun _ _ ↦ rfl
    have hconst_prod :
        (fun w : (∀ r : Fin n, Ωs (j₀.succAbove r)) × Ωs j₀ ↦ ‖baseSum w.1‖ ^ 2) =
        (fun w : (∀ r : Fin n, Ωs (j₀.succAbove r)) × Ωs j₀ ↦
          ‖partialSum m (eSplit.symm w)‖ ^ 2) := by
      ext ⟨ωRest, x⟩
      rw [heSplit_symm, hbase_eq ωRest x]
    have hX_L2 : MemLp baseSum 2 (Measure.pi fun r ↦ Ps (j₀.succAbove r)) := by
      have hmeas_base : AEStronglyMeasurable baseSum
          (Measure.pi fun r ↦ Ps (j₀.succAbove r)) := by
        have hcomp_base :
            (fun w : (∀ r : Fin n, Ωs (j₀.succAbove r)) × Ωs j₀ ↦ baseSum w.1) =
            (fun w : (∀ r : Fin n, Ωs (j₀.succAbove r)) × Ωs j₀ ↦
              partialSum m (eSplit.symm w)) := by
          ext ⟨ωRest, x⟩
          rw [heSplit_symm, hbase_eq ωRest x]
        have hae : AEStronglyMeasurable
            (fun w : (∀ r : Fin n, Ωs (j₀.succAbove r)) × Ωs j₀ ↦ baseSum w.1)
            ((Measure.pi fun r ↦ Ps (j₀.succAbove r)).prod (Ps j₀)) := by
          rw [hcomp_base]
          exact hprod_L2.aestronglyMeasurable
        exact hae.of_comp_fst (IsProbabilityMeasure.ne_zero (Ps j₀))
      rw [memLp_two_iff_integrable_sq_norm hmeas_base]
      have hsq_prod : Integrable
          (fun w : (∀ r : Fin n, Ωs (j₀.succAbove r)) × Ωs j₀ ↦
            ‖partialSum m (eSplit.symm w)‖ ^ 2)
          ((Measure.pi fun r ↦ Ps (j₀.succAbove r)).prod (Ps j₀)) :=
        hprod_L2.integrable_norm_pow (by norm_num)
      rw [← hconst_prod] at hsq_prod
      exact hsq_prod.of_comp_fst (IsProbabilityMeasure.ne_zero (Ps j₀))
    have hMj₀_L2 : MemLp (fun w : (∀ r : Fin n, Ωs (j₀.succAbove r)) × Ωs j₀ ↦
        M j₀ (eSplit.symm w)) 2
        ((Measure.pi fun r ↦ Ps (j₀.succAbove r)).prod (Ps j₀)) :=
      (hM_L2 j₀).comp_measurePreserving hmpSplit.symm
    have hMj₀_zero : ∀ ωRest,
        ∫ x : Ωs j₀, M j₀ (eSplit.symm (ωRest, x)) ∂(Ps j₀) = 0 := by
      intro ωRest
      have hupd : ∀ x : Ωs j₀,
          eSplit.symm (ωRest, x) = Function.update (j₀.insertNth x₀ ωRest) j₀ x := by
        intro x
        rw [heSplit_symm]
        ext r
        by_cases hr : r = j₀
        · subst hr; simp
        · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hr
          simp [Fin.succAbove_ne j₀ r']
      simp_rw [hupd]
      exact hM_zero j₀ (j₀.insertNth x₀ ωRest)
    have hsucc_eq : ∀ ω, partialSum (m + 1) ω = partialSum m ω + M j₀ ω := by
      intro ω
      simp only [partialSum]
      have hsplit : ∀ j : Fin (n + 1),
          (if j.1 < m + 1 then M j ω else 0) =
            (if j.1 < m then M j ω else 0) + (if j = j₀ then M j ω else 0) := by
        intro j
        by_cases h1 : j.1 < m
        · have h2 : j.1 < m + 1 := Nat.lt_succ_of_lt h1
          have h3 : j ≠ j₀ := fun h ↦ by subst h; simp [j₀] at h1
          simp [h1, h2, h3]
        · by_cases h2 : j.1 < m + 1
          · have h3 : j = j₀ := by ext; simp [j₀]; omega
            subst h3
            simp [h1, h2]
          · have h3 : j ≠ j₀ := fun h ↦ by subst h; simp [j₀] at h2
            simp [h1, h2, h3]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [← hmpSplit.symm.integral_comp eSplit.symm.measurableEmbedding]
    have hrew_lhs :
        (fun w : (∀ r : Fin n, Ωs (j₀.succAbove r)) × Ωs j₀ ↦
          ‖partialSum (m + 1) (eSplit.symm w)‖ ^ 2) =
        fun w : (∀ r : Fin n, Ωs (j₀.succAbove r)) × Ωs j₀ ↦
          ‖baseSum w.1 + M j₀ (eSplit.symm w)‖ ^ 2 := by
      ext ⟨ωRest, x⟩
      rw [hsucc_eq, heSplit_symm, hbase_eq ωRest x]
    rw [hrew_lhs, integral_prod_add_norm_sq hX_L2 hMj₀_L2 hMj₀_zero]
    have hbase_int :
        ∫ ωRest : ∀ r : Fin n, Ωs (j₀.succAbove r), ‖baseSum ωRest‖ ^ 2
          ∂(Measure.pi fun r ↦ Ps (j₀.succAbove r)) =
        ∫ ω : ∀ r, Ωs r, ‖partialSum m ω‖ ^ 2 ∂(Measure.pi Ps) := by
      rw [← hmpSplit.symm.integral_comp eSplit.symm.measurableEmbedding]
      change _ = ∫ w : (∀ r : Fin n, Ωs (j₀.succAbove r)) × Ωs j₀,
        ‖partialSum m (eSplit.symm w)‖ ^ 2
        ∂((Measure.pi fun r ↦ Ps (j₀.succAbove r)).prod (Ps j₀))
      rw [← hconst_prod]
      symm
      rw [integral_fun_fst (fun ωRest : ∀ r : Fin n, Ωs (j₀.succAbove r) ↦ ‖baseSum ωRest‖ ^ 2)]
      simp
    have hMj₀_int :
        ∫ w : (∀ r : Fin n, Ωs (j₀.succAbove r)) × Ωs j₀,
          ‖M j₀ (eSplit.symm w)‖ ^ 2
          ∂((Measure.pi fun r ↦ Ps (j₀.succAbove r)).prod (Ps j₀)) =
        ∫ ω : ∀ r, Ωs r, ‖M j₀ ω‖ ^ 2 ∂(Measure.pi Ps) :=
      hmpSplit.symm.integral_comp eSplit.symm.measurableEmbedding (fun ω ↦ ‖M j₀ ω‖ ^ 2)
    rw [hbase_int, hMj₀_int, ih (Nat.le_of_succ_le hm)]
    have hsplit_int : ∀ j : Fin (n + 1),
        (if j.1 < m + 1 then ∫ ω, ‖M j ω‖ ^ 2 ∂(Measure.pi Ps) else 0) =
          (if j.1 < m then ∫ ω, ‖M j ω‖ ^ 2 ∂(Measure.pi Ps) else 0) +
            (if j = j₀ then ∫ ω, ‖M j ω‖ ^ 2 ∂(Measure.pi Ps) else 0) := by
      intro j
      by_cases h1 : j.1 < m
      · have h2 : j.1 < m + 1 := Nat.lt_succ_of_lt h1
        have h3 : j ≠ j₀ := fun h ↦ by subst h; simp [j₀] at h1
        simp [h1, h2, h3]
      · by_cases h2 : j.1 < m + 1
        · have h3 : j = j₀ := by ext; simp [j₀]; omega
          subst h3
          simp [h1, h2]
        · have h3 : j ≠ j₀ := fun h ↦ by subst h; simp [j₀] at h2
          simp [h1, h2, h3]
    simp_rw [hsplit_int]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp

/-- Adapted step-by-step martingale-difference Pythagorean identity on `Measure.pi Ps` over
`Fin k`: if each `M j` is in `L^2`, depends only on coordinates `≤ j`, and has zero integral over
coordinate `j` for every fixed configuration of the remaining coordinates, then
`∫ ω, ‖∑ j, M j ω‖^2 = ∑ j, ∫ ω, ‖M j ω‖^2`. -/
theorem integral_fin_adapted_zero_mean_sum_norm_sq {k : ℕ} {Ωs : Fin k → Type*}
    {mΩ : ∀ j, MeasurableSpace (Ωs j)} (Ps : ∀ j, Measure (Ωs j))
    [∀ j, IsProbabilityMeasure (Ps j)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (M : Fin k → (∀ r, Ωs r) → E)
    (hM_L2 : ∀ j, MemLp (M j) 2 (Measure.pi Ps))
    (hM_adapt : ∀ j ω ω', (∀ r ≤ j, ω r = ω' r) → M j ω = M j ω')
    (hM_zero : ∀ j ω, ∫ x : Ωs j, M j (Function.update ω j x) ∂(Ps j) = 0) :
    ∫ ω : ∀ r, Ωs r, ‖∑ j : Fin k, M j ω‖ ^ 2 ∂(Measure.pi Ps) =
      ∑ j : Fin k, ∫ ω : ∀ r, Ωs r, ‖M j ω‖ ^ 2 ∂(Measure.pi Ps) := by
  cases k with
  | zero => simp
  | succ n =>
    have h := integral_fin_succ_adapted_zero_mean_sum_norm_sq Ps M hM_L2 hM_adapt hM_zero
      (n + 1) le_rfl
    have h1 : ∀ (ω : ∀ r, Ωs r) (j : Fin (n + 1)),
        (if j.1 < n + 1 then M j ω else 0) = M j ω := fun _ω j ↦
      ite_eq_left_iff.mpr fun hlt ↦ False.elim (hlt j.isLt)
    have h2 : ∀ j : Fin (n + 1),
        (if j.1 < n + 1 then ∫ ω : ∀ r, Ωs r, ‖M j ω‖ ^ 2 ∂(Measure.pi Ps) else 0) =
        ∫ ω : ∀ r, Ωs r, ‖M j ω‖ ^ 2 ∂(Measure.pi Ps) := fun j ↦
      ite_eq_left_iff.mpr fun hlt ↦ False.elim (hlt j.isLt)
    simp_rw [h1, h2] at h
    exact h

end IndependentSumAndMartingale

end Papers.arxiv_2403_01540
