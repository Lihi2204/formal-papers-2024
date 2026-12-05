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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2403_01540.ConvergenceQHetFedOneRound
public import Papers.arxiv_2403_01540.ProbabilityTools
public import Papers.arxiv_2403_01540.QHetFedProbability
public import Papers.arxiv_2403_01540.QHetFedRoundExpectation
public import Papers.arxiv_2403_01540.SystemAndAlgorithms

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Step-Wise Second-Moment Bounds for `QHetFed`

Establishes nested cluster-device Cauchy–Schwarz bounds, indicator sum identities, `L^2`
composition for Lipschitz gradients, and single-step weighted variance bounds for intra-set
quantized stochastic gradients and local SGD batches.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_01540

section StepVarianceHelpers

private lemma memLp_prod_clusterDev {Ω₀ Ω E : Type*} {C : ℕ} {N : Fin C → ℕ}
    {mΩ₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
    {P₀ : Measure Ω₀} {P : ∀ l : Fin C, Fin (N l) → Measure Ω}
    [IsProbabilityMeasure P₀] [∀ l n, IsProbabilityMeasure (P l n)]
    [NormedAddCommGroup E]
    (l : Fin C) (n : Fin (N l)) {f : Ω₀ × Ω → E}
    (hf_meas : StronglyMeasurable f) (hf_L2 : MemLp f 2 (P₀.prod (P l n))) :
    StronglyMeasurable (fun z : Ω₀ × (∀ l' : Fin C, Fin (N l') → Ω) ↦ f (z.1, z.2 l n)) ∧
    MemLp (fun z : Ω₀ × (∀ l' : Fin C, Fin (N l') → Ω) ↦ f (z.1, z.2 l n)) 2
      (P₀.prod (Measure.pi fun l' ↦ Measure.pi fun n' ↦ P l' n')) := by
  have hmp := (MeasurePreserving.id P₀).prod (measurePreserving_clusterDevEval N P l n)
  exact ⟨hf_meas.comp_measurable hmp.measurable, hf_L2.comp_measurePreserving hmp⟩

/-- Weighted Cauchy–Schwarz inequality for non-negative nested cluster-device weights summing
to `1`: `‖∑ l, ∑ n, a l n • v l n‖^2 ≤ ∑ l, ∑ n, a l n * ‖v l n‖^2`. -/
theorem sq_norm_weighted_nested_sum_le {C : ℕ} {N : Fin C → ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ∀ l : Fin C, Fin (N l) → ℝ)
    (ha_nonneg : ∀ l n, 0 ≤ a l n)
    (ha_sum : (∑ l : Fin C, ∑ n : Fin (N l), a l n) = 1)
    (v : ∀ l : Fin C, Fin (N l) → E) :
    ‖∑ l : Fin C, ∑ n : Fin (N l), a l n • v l n‖ ^ 2 ≤
      ∑ l : Fin C, ∑ n : Fin (N l), a l n * ‖v l n‖ ^ 2 := by
  let s : Finset (Σ l : Fin C, Fin (N l)) :=
    (Finset.univ : Finset (Fin C)).sigma fun l ↦ (Finset.univ : Finset (Fin (N l)))
  have h1 : ‖∑ l : Fin C, ∑ n : Fin (N l), a l n • v l n‖ ≤
      ∑ x ∈ s, Real.sqrt (a x.1 x.2) * (Real.sqrt (a x.1 x.2) * ‖v x.1 x.2‖) := by
    calc ‖∑ l : Fin C, ∑ n : Fin (N l), a l n • v l n‖
        ≤ ∑ l : Fin C, ‖∑ n : Fin (N l), a l n • v l n‖ := norm_sum_le _ _
      _ ≤ ∑ l : Fin C, ∑ n : Fin (N l), ‖a l n • v l n‖ :=
          Finset.sum_le_sum fun l _ ↦ norm_sum_le _ _
      _ = ∑ l : Fin C, ∑ n : Fin (N l),
            Real.sqrt (a l n) * (Real.sqrt (a l n) * ‖v l n‖) := by
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (ha_nonneg l n), ← mul_assoc,
            Real.mul_self_sqrt (ha_nonneg l n)]
      _ = ∑ x ∈ s, Real.sqrt (a x.1 x.2) * (Real.sqrt (a x.1 x.2) * ‖v x.1 x.2‖) := by
          rw [Finset.sum_sigma']
  have h2 : ‖∑ l : Fin C, ∑ n : Fin (N l), a l n • v l n‖ ^ 2 ≤
      (∑ x ∈ s, Real.sqrt (a x.1 x.2) * (Real.sqrt (a x.1 x.2) * ‖v x.1 x.2‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun x ↦ Real.sqrt (a x.1 x.2)) (fun x ↦ Real.sqrt (a x.1 x.2) * ‖v x.1 x.2‖)
  have hf_sq : (∑ x ∈ s, Real.sqrt (a x.1 x.2) ^ 2) = 1 := by
    have hs1 : (∑ x ∈ s, Real.sqrt (a x.1 x.2) ^ 2) =
        ∑ l : Fin C, ∑ n : Fin (N l), Real.sqrt (a l n) ^ 2 :=
      (Finset.sum_sigma' (Finset.univ : Finset (Fin C))
        (fun l ↦ (Finset.univ : Finset (Fin (N l)))) (fun l n ↦ Real.sqrt (a l n) ^ 2)).symm
    rw [hs1, ← ha_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦
      Real.sq_sqrt (ha_nonneg l n)
  have hg_sq : (∑ x ∈ s, (Real.sqrt (a x.1 x.2) * ‖v x.1 x.2‖) ^ 2) =
      ∑ l : Fin C, ∑ n : Fin (N l), a l n * ‖v l n‖ ^ 2 := by
    have hs2 : (∑ x ∈ s, (Real.sqrt (a x.1 x.2) * ‖v x.1 x.2‖) ^ 2) =
        ∑ l : Fin C, ∑ n : Fin (N l), (Real.sqrt (a l n) * ‖v l n‖) ^ 2 :=
      (Finset.sum_sigma' (Finset.univ : Finset (Fin C))
        (fun l ↦ (Finset.univ : Finset (Fin (N l))))
        (fun l n ↦ (Real.sqrt (a l n) * ‖v l n‖) ^ 2)).symm
    rw [hs2]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (ha_nonneg l n)]
  rw [hf_sq, hg_sq, one_mul] at hcs
  exact h2.trans hcs

/-- Indicator sum identity over `Fin τ` for any cutoff `k ≤ τ`:
`∑ i : Fin τ, (if i.1 < k then f i.1 i.isLt else 0) = ∑ i : Fin k, f i.1 ...`. -/
theorem sum_ite_lt_eq_sum_fin {M : Type*} [AddCommMonoid M]
    (τ k : ℕ) (hk : k ≤ τ) (f : ∀ i : ℕ, i < τ → M) :
    (∑ i : Fin τ, if i.1 < k then f i.1 i.isLt else 0) =
      ∑ i : Fin k, f i.1 (lt_of_lt_of_le i.isLt hk) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let kFin : Fin τ := ⟨k, hk⟩
    have hpt : ∀ i : Fin τ,
        (if i.1 < k + 1 then f i.1 i.isLt else 0) =
          (if i.1 < k then f i.1 i.isLt else 0) + (if i = kFin then f i.1 i.isLt else 0) := by
      intro i
      by_cases h1 : i.1 < k
      · have h2 : i.1 < k + 1 := Nat.lt_succ_of_lt h1
        have h3 : i ≠ kFin := fun h ↦ by subst h; simp [kFin] at h1
        simp [h1, h2, h3]
      · by_cases h2 : i.1 < k + 1
        · have h3 : i = kFin := by ext; simp [kFin]; omega
          subst h3
          simp [h1, h2]
        · have h3 : i ≠ kFin := fun h ↦ by subst h; simp [kFin] at h2
          simp [h1, h2, h3]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ih (Nat.le_of_succ_le hk), Finset.sum_ite_eq']
    simp [Fin.sum_univ_castSucc, kFin]

/-- Cardinality indicator sum over `Fin τ`:
`∑ i : Fin τ, (if i.1 < k then (1 : ℝ) else 0) = k` for `k ≤ τ`. -/
theorem sum_fin_ite_lt (τ k : ℕ) (hk : k ≤ τ) :
    (∑ i : Fin τ, if i.1 < k then (1 : ℝ) else 0) = (k : ℝ) := by
  rw [sum_ite_lt_eq_sum_fin τ k hk (fun _ _ ↦ (1 : ℝ))]
  simp

/-- Composition of an `L^2` model variable `W` with an `L`-Lipschitz gradient map `g` is strongly
measurable and `MemLp 2`. -/
theorem memLp_grad_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hg_lip : ∀ w₁ w₂, ‖g w₁ - g w₂‖ ≤ L * ‖w₁ - w₂‖)
    {W : Ω → EuclideanSpace ℝ (Fin d)}
    (hW_meas : StronglyMeasurable W) (hW_L2 : MemLp W 2 P) :
    StronglyMeasurable (fun ω ↦ g (W ω)) ∧ MemLp (fun ω ↦ g (W ω)) 2 P := by
  have hg_cont : Continuous g := by
    by_cases hL : 0 ≤ L
    · let K : ℝ≥0 := ⟨L, hL⟩
      exact ((lipschitzWith_iff_norm_sub_le (C := K)).mpr hg_lip).continuous
    · have hconst : g = fun _ ↦ g 0 := by
        funext w
        have h1 : ‖g w - g 0‖ ≤ L * ‖w - 0‖ := hg_lip w 0
        have h2 : L * ‖w - 0‖ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hL) (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (h1.trans h2) (norm_nonneg _)))
      rw [hconst]
      exact continuous_const
  have hg_meas : StronglyMeasurable (fun ω ↦ g (W ω)) := hg_cont.comp_stronglyMeasurable hW_meas
  refine ⟨hg_meas, (memLp_two_iff_integrable_sq_norm hg_meas.aestronglyMeasurable).2 ?_⟩
  have hdom : Integrable (fun ω ↦ 2 * ‖g 0‖ ^ 2 + 2 * L ^ 2 * ‖W ω‖ ^ 2) P :=
    (integrable_const _).add ((hW_L2.integrable_norm_pow (by norm_num)).const_mul _)
  refine hdom.mono' ((continuous_norm.pow 2).comp_stronglyMeasurable hg_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖g (W ω)‖ ≤ ‖g 0‖ + ‖g (W ω) - g 0‖ := by simpa using norm_add_le (g 0) (g (W ω) - g 0)
  have h2 : ‖g (W ω) - g 0‖ ≤ L * ‖W ω‖ := by simpa using hg_lip (W ω) 0
  have h3 : ‖g (W ω)‖ ≤ ‖g 0‖ + L * ‖W ω‖ := h1.trans (add_le_add le_rfl h2)
  have h4 : ‖g (W ω)‖ ^ 2 ≤ (‖g 0‖ + L * ‖W ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  nlinarith [sq_nonneg (‖g 0‖ - L * ‖W ω‖)]

private lemma memLp_quantized_sg_point {d : ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    {Pξ : Measure Ωξ} {PQ₁ : Measure ΩQ₁}
    [IsProbabilityMeasure Pξ] [IsProbabilityMeasure PQ₁]
    {sg : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)}
    {varBound L q₁ : ℝ}
    (hsg : IsUnbiasedStochGrad Pξ sg g varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ w₁ w₂, ‖g w₁ - g w₂‖ ≤ L * ‖w₁ - w₂‖)
    (w : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun z : Ωξ × ΩQ₁ ↦ Q₁ (sg w z.1) z.2) 2 (Pξ.prod PQ₁) := by
  have h1 := (memLp_quantized_stochGrad_comp (P₀ := Measure.dirac ()) hQ₁ hsg hg_lip
    stronglyMeasurable_const (memLp_const w)).2
  have hmp : MeasurePreserving (fun z : Ωξ × ΩQ₁ ↦ ((), z))
      (Pξ.prod PQ₁) ((Measure.dirac ()).prod (Pξ.prod PQ₁)) := by
    have hm : Measurable (fun z : Ωξ × ΩQ₁ ↦ ((), z)) := measurable_const.prodMk measurable_id
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs, Measure.prod_apply hs, lintegral_dirac]
  exact h1.comp_measurePreserving hmp

/-- Variance of a quantized stochastic gradient `Q₁ (sg w ξ) u` around the exact gradient `g w`:
`∫ ‖Q₁ (sg w ξ) u - g w‖^2 ∂(Pξ.prod PQ₁) ≤ q₁ * ‖g w‖^2 + (1 + q₁) * varBound`. -/
theorem integral_quantized_sg_diff_sq {d : ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    {Pξ : Measure Ωξ} {PQ₁ : Measure ΩQ₁}
    [IsProbabilityMeasure Pξ] [IsProbabilityMeasure PQ₁]
    {sg : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)}
    {varBound q₁ : ℝ}
    (hsg : IsUnbiasedStochGrad Pξ sg g varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∫ z : Ωξ × ΩQ₁, ‖Q₁ (sg w z.1) z.2 - g w‖ ^ 2 ∂(Pξ.prod PQ₁) ≤
      q₁ * ‖g w‖ ^ 2 + (1 + q₁) * varBound := by
  have hsg_L2 := (memLp_and_sq_norm_stochGrad hsg w).1
  have hsg_meas : StronglyMeasurable (sg w) :=
    hsg.2.1.comp_measurable (measurable_const.prodMk measurable_id)
  have hX : MemLp (fun ξ : Ωξ ↦ sg w ξ - g w) 2 Pξ := hsg_L2.sub (memLp_const (g w))
  let Kdiff : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d) := fun x u ↦ Q₁ x u - x
  have hK_meas : StronglyMeasurable (Function.uncurry Kdiff) :=
    hQ₁.2.1.sub measurable_fst.stronglyMeasurable
  have hY : MemLp (fun z : Ωξ × ΩQ₁ ↦ Kdiff (sg w z.1) z.2) 2 (Pξ.prod PQ₁) := by
    refine memLp_two_comp_kernel hsg_meas hsg_L2 hK_meas hQ₁.2.2.2.1
      le_rfl hQ₁.1 fun x ↦ ?_
    simpa [Kdiff] using hQ₁.2.2.2.2.2 x
  have hY_zero : ∀ ξ : Ωξ, ∫ u : ΩQ₁, Kdiff (sg w ξ) u ∂PQ₁ = 0 := by
    intro ξ
    change ∫ u : ΩQ₁, (Q₁ (sg w ξ) u - sg w ξ) ∂PQ₁ = 0
    rw [integral_sub (hQ₁.2.2.1 (sg w ξ)) (integrable_const _), hQ₁.2.2.2.2.1 (sg w ξ),
      integral_const]
    simp
  have horth := integral_prod_add_norm_sq hX hY hY_zero
  have hrew : (fun z : Ωξ × ΩQ₁ ↦ ‖(sg w z.1 - g w) + Kdiff (sg w z.1) z.2‖ ^ 2) =
      fun z : Ωξ × ΩQ₁ ↦ ‖Q₁ (sg w z.1) z.2 - g w‖ ^ 2 := by
    funext z
    simp [Kdiff]
  rw [hrew] at horth
  have hsq_Y : Integrable (fun z : Ωξ × ΩQ₁ ↦ ‖Kdiff (sg w z.1) z.2‖ ^ 2) (Pξ.prod PQ₁) :=
    hY.integrable_norm_pow (by norm_num)
  have hbound_Y : ∫ z : Ωξ × ΩQ₁, ‖Kdiff (sg w z.1) z.2‖ ^ 2 ∂(Pξ.prod PQ₁) ≤
      q₁ * (‖g w‖ ^ 2 + varBound) := by
    rw [integral_prod _ hsq_Y]
    have hint_R : Integrable (fun ξ : Ωξ ↦ q₁ * ‖sg w ξ‖ ^ 2) Pξ :=
      (hsg_L2.integrable_norm_pow (by norm_num)).const_mul q₁
    calc ∫ ξ : Ωξ, ∫ u : ΩQ₁, ‖Kdiff (sg w ξ) u‖ ^ 2 ∂PQ₁ ∂Pξ
        ≤ ∫ ξ : Ωξ, q₁ * ‖sg w ξ‖ ^ 2 ∂Pξ :=
          integral_mono hsq_Y.integral_prod_left hint_R fun ξ ↦ hQ₁.2.2.2.2.2 (sg w ξ)
      _ = q₁ * ∫ ξ : Ωξ, ‖sg w ξ‖ ^ 2 ∂Pξ := integral_const_mul _ _
      _ ≤ q₁ * (‖g w‖ ^ 2 + varBound) :=
          mul_le_mul_of_nonneg_left (memLp_and_sq_norm_stochGrad hsg w).2 hQ₁.1
  have hvar := hsg.2.2.2.2.2 w
  linarith

/-- Single intra-set step weighted stochastic-quantized variance bound on
`P₀.prod (intraStepMeasure N Pξ PQ₁)`. -/
theorem integral_intraStep_weighted_diff_sq {Ω₀ Ωξ ΩQ₁ : Type*} {d C : ℕ} {N : Fin C → ℕ}
    {mΩ₀ : MeasurableSpace Ω₀} {mΩξ : MeasurableSpace Ωξ} {mΩQ₁ : MeasurableSpace ΩQ₁}
    {P₀ : Measure Ω₀} (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [IsProbabilityMeasure P₀] [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    {W : Ω₀ → Fin C → EuclideanSpace ℝ (Fin d)}
    (hW_meas : StronglyMeasurable W) (hW_L2 : MemLp W 2 P₀)
    (c : ∀ l : Fin C, Fin (N l) → ℝ) :
    MemLp (fun z : Ω₀ × IntraStepSpace C N Ωξ ΩQ₁ ↦
      ∑ l : Fin C, ∑ n : Fin (N l),
        c l n • (Q₁ (sg l n (W z.1 l) (z.2.1 l n)) (z.2.2 l n) - g l n (W z.1 l))) 2
      (P₀.prod (intraStepMeasure N Pξ PQ₁)) ∧
    ∫ z : Ω₀ × IntraStepSpace C N Ωξ ΩQ₁,
      ‖∑ l : Fin C, ∑ n : Fin (N l),
        c l n • (Q₁ (sg l n (W z.1 l) (z.2.1 l n)) (z.2.2 l n) - g l n (W z.1 l))‖ ^ 2
        ∂(P₀.prod (intraStepMeasure N Pξ PQ₁)) ≤
      ∑ l : Fin C, ∑ n : Fin (N l), (c l n) ^ 2 *
        (q₁ * ∫ ω₀ : Ω₀, ‖g l n (W ω₀ l)‖ ^ 2 ∂P₀ + (1 + q₁) * varBound) := by
  let ΩξAll := ∀ l : Fin C, Fin (N l) → Ωξ
  let PξAll : Measure ΩξAll := Measure.pi fun l ↦ Measure.pi fun n : Fin (N l) ↦ Pξ l n
  let ΩQ₁All := ∀ l : Fin C, Fin (N l) → ΩQ₁
  let PQ₁All : Measure ΩQ₁All := Measure.pi fun l ↦ Measure.pi fun _ : Fin (N l) ↦ PQ₁
  let eAssoc :=
    (@MeasurableEquiv.prodAssoc Ω₀ ΩξAll ΩQ₁All _ _ _).symm
  have hmpAssoc : MeasurePreserving eAssoc
      (P₀.prod (PξAll.prod PQ₁All)) ((P₀.prod PξAll).prod PQ₁All) :=
    (measurePreserving_prodAssoc P₀ PξAll PQ₁All).symm
  have hWl_L2 : ∀ l : Fin C,
      StronglyMeasurable (fun ω₀ ↦ W ω₀ l) ∧ MemLp (fun ω₀ ↦ W ω₀ l) 2 P₀ := by
    intro l
    have hm : StronglyMeasurable (fun ω₀ ↦ W ω₀ l) :=
      (continuous_apply l).comp_stronglyMeasurable hW_meas
    refine ⟨hm, hW_L2.mono hm.aestronglyMeasurable
      (Eventually.of_forall fun ω₀ ↦ norm_le_pi_norm (W ω₀) l)⟩
  let X : ∀ l : Fin C, Fin (N l) → Ω₀ → Ωξ → EuclideanSpace ℝ (Fin d) :=
    fun l n ω₀ ξ ↦ c l n • (sg l n (W ω₀ l) ξ - g l n (W ω₀ l))
  have hX_L2 : ∀ l n,
      StronglyMeasurable (fun q : Ω₀ × Ωξ ↦ X l n q.1 q.2) ∧
      MemLp (fun q : Ω₀ × Ωξ ↦ X l n q.1 q.2) 2 (P₀.prod (Pξ l n)) := by
    intro l n
    obtain ⟨h1_meas, h1_L2⟩ := hWl_L2 l
    obtain ⟨hsg_meas, hsg_L2⟩ := memLp_stochGrad_comp (hsg l n) (hg_lip l n) h1_meas h1_L2
    obtain ⟨hg_meas, hg_L2⟩ := memLp_grad_comp (hg_lip l n) h1_meas h1_L2
    exact ⟨(hsg_meas.sub (hg_meas.comp_measurable measurable_fst)).const_smul (c l n),
      (hsg_L2.sub (hg_L2.comp_fst (Pξ l n))).const_smul (c l n)⟩
  have hX_meas : ∀ l n ω₀, StronglyMeasurable (X l n ω₀) := by
    intro l n ω₀
    have h1 : StronglyMeasurable (sg l n (W ω₀ l)) :=
      (hsg l n).2.1.comp_measurable (measurable_const.prodMk measurable_id)
    exact (h1.sub stronglyMeasurable_const).const_smul (c l n)
  have hX_int : ∀ l n ω₀, Integrable (X l n ω₀) (Pξ l n) :=
    fun l n ω₀ ↦ (((hsg l n).2.2.1 _).sub (integrable_const _)).smul (c l n)
  have hX_zero : ∀ l n ω₀, ∫ ξ : Ωξ, X l n ω₀ ξ ∂(Pξ l n) = 0 := by
    intro l n ω₀
    change ∫ ξ : Ωξ, c l n • (sg l n (W ω₀ l) ξ - g l n (W ω₀ l)) ∂(Pξ l n) = 0
    rw [integral_smul, integral_sub ((hsg l n).2.2.1 _) (integrable_const _),
      (hsg l n).2.2.2.2.1 _, integral_const]
    simp
  let SX : Ω₀ × ΩξAll → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ ∑ l : Fin C, ∑ n : Fin (N l), X l n p.1 (p.2 l n)
  have hSX_L2 : MemLp SX 2 (P₀.prod PξAll) := by
    refine memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦
      memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦ ?_
    exact (memLp_prod_clusterDev (P₀ := P₀) (P := Pξ) l n
      (hX_L2 l n).1 (hX_L2 l n).2).2
  let S_sg : ∀ l : Fin C, Fin (N l) → Ω₀ × ΩξAll → EuclideanSpace ℝ (Fin d) :=
    fun l n p ↦ sg l n (W p.1 l) (p.2 l n)
  have hS_sg_L2 : ∀ l n,
      StronglyMeasurable (S_sg l n) ∧ MemLp (S_sg l n) 2 (P₀.prod PξAll) := by
    intro l n
    obtain ⟨h1_meas, h1_L2⟩ := hWl_L2 l
    obtain ⟨hs_meas, hs_L2⟩ := memLp_stochGrad_comp (hsg l n) (hg_lip l n) h1_meas h1_L2
    exact memLp_prod_clusterDev (P₀ := P₀) (P := Pξ) l n hs_meas hs_L2
  let Kdiff : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d) := fun x u ↦ Q₁ x u - x
  have hKdiff_meas : StronglyMeasurable (Function.uncurry Kdiff) :=
    hQ₁.2.1.sub measurable_fst.stronglyMeasurable
  let Y : ∀ l : Fin C, Fin (N l) → (Ω₀ × ΩξAll) → ΩQ₁ → EuclideanSpace ℝ (Fin d) :=
    fun l n p u ↦ c l n • Kdiff (S_sg l n p) u
  have hY_L2 : ∀ l n,
      StronglyMeasurable (fun q : (Ω₀ × ΩξAll) × ΩQ₁ ↦ Y l n q.1 q.2) ∧
      MemLp (fun q : (Ω₀ × ΩξAll) × ΩQ₁ ↦ Y l n q.1 q.2) 2 ((P₀.prod PξAll).prod PQ₁) := by
    intro l n
    obtain ⟨hs_meas, hs_L2⟩ := hS_sg_L2 l n
    have hkd_meas : StronglyMeasurable
        (fun q : (Ω₀ × ΩξAll) × ΩQ₁ ↦ Kdiff (S_sg l n q.1) q.2) :=
      hKdiff_meas.comp_measurable (hs_meas.measurable.prodMap measurable_id)
    have hkd : MemLp (fun q : (Ω₀ × ΩξAll) × ΩQ₁ ↦ Kdiff (S_sg l n q.1) q.2) 2
        ((P₀.prod PξAll).prod PQ₁) := by
      refine memLp_two_comp_kernel hs_meas hs_L2 hKdiff_meas hQ₁.2.2.2.1 le_rfl hQ₁.1 fun x ↦ ?_
      simpa [Kdiff] using hQ₁.2.2.2.2.2 x
    exact ⟨hkd_meas.const_smul (c l n), hkd.const_smul (c l n)⟩
  have hY_meas : ∀ l n p, StronglyMeasurable (Y l n p) := by
    intro l n p
    exact (hKdiff_meas.comp_measurable (measurable_const.prodMk measurable_id)).const_smul (c l n)
  have hY_int : ∀ l n p, Integrable (Y l n p) PQ₁ := by
    intro l n p
    exact ((hQ₁.2.2.1 (S_sg l n p)).sub (integrable_const _)).smul (c l n)
  have hY_zero : ∀ l n p, ∫ u : ΩQ₁, Y l n p u ∂PQ₁ = 0 := by
    intro l n p
    change ∫ u : ΩQ₁, c l n • (Q₁ (S_sg l n p) u - S_sg l n p) ∂PQ₁ = 0
    rw [integral_smul, integral_sub (hQ₁.2.2.1 _) (integrable_const _),
      hQ₁.2.2.2.2.1 _, integral_const]
    simp
  let SY : (Ω₀ × ΩξAll) × ΩQ₁All → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ ∑ l : Fin C, ∑ n : Fin (N l), Y l n q.1 (q.2 l n)
  have hSY_L2 : MemLp SY 2 ((P₀.prod PξAll).prod PQ₁All) := by
    refine memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦
      memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦ ?_
    exact (memLp_prod_clusterDev (P₀ := P₀.prod PξAll) (P := fun _ _ ↦ PQ₁) l n
      (hY_L2 l n).1 (hY_L2 l n).2).2
  have hSY_zero : ∀ p : Ω₀ × ΩξAll, ∫ uAll : ΩQ₁All, SY (p, uAll) ∂PQ₁All = 0 := by
    intro p
    change ∫ uAll : ΩQ₁All, ∑ l : Fin C, ∑ n : Fin (N l), Y l n p (uAll l n) ∂PQ₁All = 0
    have hint_ln : ∀ l : Fin C, ∀ n : Fin (N l),
        Integrable (fun uAll : ΩQ₁All ↦ Y l n p (uAll l n)) PQ₁All := fun l n ↦
      (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n).integrable_comp_of_integrable
        (hY_int l n p)
    rw [integral_finsetSum Finset.univ fun l _ ↦
      integrable_finsetSum Finset.univ fun n _ ↦ hint_ln l n]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun n _ ↦ hint_ln l n]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hmp := measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n
    have hae : AEStronglyMeasurable (Y l n p) (Measure.map (fun u : ΩQ₁All ↦ u l n) PQ₁All) := by
      rw [hmp.map_eq]
      exact (hY_meas l n p).aestronglyMeasurable
    have hmap := integral_map hmp.measurable.aemeasurable hae
    rw [hmp.map_eq, hY_zero l n p] at hmap
    exact hmap.symm
  have hpt_z : ∀ z : Ω₀ × IntraStepSpace C N Ωξ ΩQ₁,
      (∑ l : Fin C, ∑ n : Fin (N l),
        c l n • (Q₁ (sg l n (W z.1 l) (z.2.1 l n)) (z.2.2 l n) - g l n (W z.1 l))) =
      SX (eAssoc z).1 + SY (eAssoc z) := by
    intro ⟨ω₀, ξStep, uStep⟩
    dsimp only [eAssoc, SX, SY, X, Y, Kdiff, S_sg]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← smul_add]
    congr 1
    exact (add_comm _ _ |>.trans (sub_add_sub_cancel _ _ _)).symm
  have hcomp_eq :
      (fun z : Ω₀ × IntraStepSpace C N Ωξ ΩQ₁ ↦
        ∑ l : Fin C, ∑ n : Fin (N l),
          c l n • (Q₁ (sg l n (W z.1 l) (z.2.1 l n)) (z.2.2 l n) - g l n (W z.1 l))) =
      (fun q : (Ω₀ × ΩξAll) × ΩQ₁All ↦ SX q.1 + SY q) ∘ eAssoc :=
    funext hpt_z
  refine ⟨hcomp_eq ▸ (hSX_L2.comp_fst PQ₁All |>.add hSY_L2).comp_measurePreserving hmpAssoc, ?_⟩
  have hnorm_eq :
      (fun z : Ω₀ × IntraStepSpace C N Ωξ ΩQ₁ ↦
        ‖∑ l : Fin C, ∑ n : Fin (N l),
          c l n • (Q₁ (sg l n (W z.1 l) (z.2.1 l n)) (z.2.2 l n) - g l n (W z.1 l))‖ ^ 2) =
      fun z ↦ ‖SX (eAssoc z).1 + SY (eAssoc z)‖ ^ 2 := by
    funext z
    rw [hpt_z z]
  rw [hnorm_eq]
  change ∫ z : Ω₀ × ΩξAll × ΩQ₁All, ‖SX (eAssoc z).1 + SY (eAssoc z)‖ ^ 2
      ∂(P₀.prod (PξAll.prod PQ₁All)) ≤ _
  rw [hmpAssoc.integral_comp' (g := fun q : (Ω₀ × ΩξAll) × ΩQ₁All ↦
    ‖SX q.1 + SY q‖ ^ 2), integral_prod_add_norm_sq hSX_L2 hSY_L2 hSY_zero]
  have hSX_eq : ∫ p : Ω₀ × ΩξAll, ‖SX p‖ ^ 2 ∂(P₀.prod PξAll) =
      ∑ l : Fin C, ∑ n : Fin (N l), ∫ z : Ω₀ × Ωξ, ‖X l n z.1 z.2‖ ^ 2 ∂(P₀.prod (Pξ l n)) :=
    integral_nested_pi_zero_mean_sum_norm_sq X
      (fun l n ↦ (hX_L2 l n).2) hX_meas hX_int hX_zero
  have hSY_eq : ∫ q : (Ω₀ × ΩξAll) × ΩQ₁All, ‖SY q‖ ^ 2 ∂((P₀.prod PξAll).prod PQ₁All) =
      ∑ l : Fin C, ∑ n : Fin (N l),
        ∫ q : (Ω₀ × ΩξAll) × ΩQ₁, ‖Y l n q.1 q.2‖ ^ 2 ∂((P₀.prod PξAll).prod PQ₁) :=
    integral_nested_pi_zero_mean_sum_norm_sq Y
      (fun l n ↦ (hY_L2 l n).2) hY_meas hY_int hY_zero
  have hSX_le : ∫ p : Ω₀ × ΩξAll, ‖SX p‖ ^ 2 ∂(P₀.prod PξAll) ≤
      ∑ l : Fin C, ∑ n : Fin (N l), (c l n) ^ 2 * varBound := by
    rw [hSX_eq]
    refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
    have hint_sq : Integrable (fun z : Ω₀ × Ωξ ↦ ‖X l n z.1 z.2‖ ^ 2) (P₀.prod (Pξ l n)) :=
      (hX_L2 l n).2.integrable_norm_pow (by norm_num)
    rw [integral_prod _ hint_sq]
    have hinner : ∀ ω₀ : Ω₀, ∫ ξ : Ωξ, ‖X l n ω₀ ξ‖ ^ 2 ∂(Pξ l n) ≤ (c l n) ^ 2 * varBound := by
      intro ω₀
      have heq : (fun ξ : Ωξ ↦ ‖X l n ω₀ ξ‖ ^ 2) =
          fun ξ : Ωξ ↦ (c l n) ^ 2 * ‖sg l n (W ω₀ l) ξ - g l n (W ω₀ l)‖ ^ 2 := by
        funext ξ
        simp only [X, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [heq, integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((hsg l n).2.2.2.2.2 (W ω₀ l)) (sq_nonneg _)
    calc ∫ ω₀ : Ω₀, ∫ ξ : Ωξ, ‖X l n ω₀ ξ‖ ^ 2 ∂(Pξ l n) ∂P₀
        ≤ ∫ _ω₀ : Ω₀, (c l n) ^ 2 * varBound ∂P₀ :=
          integral_mono hint_sq.integral_prod_left (integrable_const _) hinner
      _ = (c l n) ^ 2 * varBound := by
          rw [integral_const]
          simp only [probReal_univ, smul_eq_mul, one_mul]
  have hSY_le : ∫ q : (Ω₀ × ΩξAll) × ΩQ₁All, ‖SY q‖ ^ 2 ∂((P₀.prod PξAll).prod PQ₁All) ≤
      ∑ l : Fin C, ∑ n : Fin (N l),
        (c l n) ^ 2 * (q₁ * (∫ ω₀ : Ω₀, ‖g l n (W ω₀ l)‖ ^ 2 ∂P₀ + varBound)) := by
    rw [hSY_eq]
    refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
    have hint_sq : Integrable (fun q : (Ω₀ × ΩξAll) × ΩQ₁ ↦ ‖Y l n q.1 q.2‖ ^ 2)
        ((P₀.prod PξAll).prod PQ₁) := (hY_L2 l n).2.integrable_norm_pow (by norm_num)
    rw [integral_prod _ hint_sq]
    have hinner : ∀ p : Ω₀ × ΩξAll,
        ∫ u : ΩQ₁, ‖Y l n p u‖ ^ 2 ∂PQ₁ ≤ (c l n) ^ 2 * (q₁ * ‖S_sg l n p‖ ^ 2) := by
      intro p
      have heq : (fun u : ΩQ₁ ↦ ‖Y l n p u‖ ^ 2) =
          fun u : ΩQ₁ ↦ (c l n) ^ 2 * ‖Q₁ (S_sg l n p) u - S_sg l n p‖ ^ 2 := by
        funext u
        simp only [Y, Kdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [heq, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hQ₁.2.2.2.2.2 (S_sg l n p)) (sq_nonneg _)
    have hint_R : Integrable (fun p : Ω₀ × ΩξAll ↦ (c l n) ^ 2 * (q₁ * ‖S_sg l n p‖ ^ 2))
        (P₀.prod PξAll) :=
      (((hS_sg_L2 l n).2.integrable_norm_pow (by norm_num)).const_mul q₁).const_mul _
    have hsg_sq_bound : ∫ p : Ω₀ × ΩξAll, ‖S_sg l n p‖ ^ 2 ∂(P₀.prod PξAll) ≤
        ∫ ω₀ : Ω₀, ‖g l n (W ω₀ l)‖ ^ 2 ∂P₀ + varBound := by
      have hint_s : Integrable (fun p : Ω₀ × ΩξAll ↦ ‖S_sg l n p‖ ^ 2) (P₀.prod PξAll) :=
        (hS_sg_L2 l n).2.integrable_norm_pow (by norm_num)
      rw [integral_prod _ hint_s]
      have hinner_s : ∀ ω₀ : Ω₀,
          ∫ ξStep : ΩξAll, ‖sg l n (W ω₀ l) (ξStep l n)‖ ^ 2 ∂PξAll ≤
            ‖g l n (W ω₀ l)‖ ^ 2 + varBound := by
        intro ω₀
        have hmp := measurePreserving_clusterDevEval N Pξ l n
        have h1 : StronglyMeasurable (sg l n (W ω₀ l)) :=
          (hsg l n).2.1.comp_measurable (measurable_const.prodMk measurable_id)
        have hae : AEStronglyMeasurable (fun ξ ↦ ‖sg l n (W ω₀ l) ξ‖ ^ 2)
            (Measure.map (fun u : ΩξAll ↦ u l n) PξAll) := by
          rw [hmp.map_eq]
          exact ((continuous_norm.pow 2).comp_stronglyMeasurable h1).aestronglyMeasurable
        have hmap := integral_map hmp.measurable.aemeasurable hae
        rw [hmp.map_eq] at hmap
        change ∫ ξStep : ΩξAll, (fun ξ ↦ ‖sg l n (W ω₀ l) ξ‖ ^ 2) (ξStep l n) ∂PξAll ≤ _
        rw [← hmap]
        exact (memLp_and_sq_norm_stochGrad (hsg l n) (W ω₀ l)).2
      obtain ⟨h1_meas, h1_L2⟩ := hWl_L2 l
      obtain ⟨_, hg_L2⟩ := memLp_grad_comp (hg_lip l n) h1_meas h1_L2
      have hint_g : Integrable (fun ω₀ : Ω₀ ↦ ‖g l n (W ω₀ l)‖ ^ 2 + varBound) P₀ :=
        (hg_L2.integrable_norm_pow (by norm_num)).add (integrable_const _)
      calc ∫ ω₀ : Ω₀, ∫ ξStep : ΩξAll, ‖S_sg l n (ω₀, ξStep)‖ ^ 2 ∂PξAll ∂P₀
          ≤ ∫ ω₀ : Ω₀, (‖g l n (W ω₀ l)‖ ^ 2 + varBound) ∂P₀ :=
            integral_mono hint_s.integral_prod_left hint_g hinner_s
        _ = ∫ ω₀ : Ω₀, ‖g l n (W ω₀ l)‖ ^ 2 ∂P₀ + varBound := by
            rw [integral_add (hg_L2.integrable_norm_pow (by norm_num)) (integrable_const _),
              integral_const]
            simp
    calc ∫ p : Ω₀ × ΩξAll, ∫ u : ΩQ₁, ‖Y l n p u‖ ^ 2 ∂PQ₁ ∂(P₀.prod PξAll)
        ≤ ∫ p : Ω₀ × ΩξAll, (c l n) ^ 2 * (q₁ * ‖S_sg l n p‖ ^ 2) ∂(P₀.prod PξAll) :=
          integral_mono hint_sq.integral_prod_left hint_R hinner
      _ = (c l n) ^ 2 * (q₁ * ∫ p : Ω₀ × ΩξAll, ‖S_sg l n p‖ ^ 2 ∂(P₀.prod PξAll)) := by
          rw [integral_const_mul, integral_const_mul]
      _ ≤ (c l n) ^ 2 * (q₁ * (∫ ω₀ : Ω₀, ‖g l n (W ω₀ l)‖ ^ 2 ∂P₀ + varBound)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsg_sq_bound hQ₁.1)
            (sq_nonneg _)
  calc ∫ p : Ω₀ × ΩξAll, ‖SX p‖ ^ 2 ∂(P₀.prod PξAll) +
        ∫ q : (Ω₀ × ΩξAll) × ΩQ₁All, ‖SY q‖ ^ 2 ∂((P₀.prod PξAll).prod PQ₁All)
      ≤ (∑ l : Fin C, ∑ n : Fin (N l), (c l n) ^ 2 * varBound) +
        (∑ l : Fin C, ∑ n : Fin (N l),
          (c l n) ^ 2 * (q₁ * (∫ ω₀ : Ω₀, ‖g l n (W ω₀ l)‖ ^ 2 ∂P₀ + varBound))) :=
        add_le_add hSX_le hSY_le
    _ = ∑ l : Fin C, ∑ n : Fin (N l), (c l n) ^ 2 *
          (q₁ * ∫ ω₀ : Ω₀, ‖g l n (W ω₀ l)‖ ^ 2 ∂P₀ + (1 + q₁) * varBound) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        ring

/-- Single local SGD batch step weighted variance bound on
`P₀.prod (Measure.pi fun l ↦ Measure.pi fun n ↦ Pξ l n)`. -/
theorem integral_localStep_weighted_diff_sq {Ω₀ Ωξ : Type*} {d C : ℕ} {N : Fin C → ℕ}
    {mΩ₀ : MeasurableSpace Ω₀} {mΩξ : MeasurableSpace Ωξ}
    {P₀ : Measure Ω₀} (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    [IsProbabilityMeasure P₀] [∀ l n, IsProbabilityMeasure (Pξ l n)]
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {varBound L : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    {W : Ω₀ → ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d)}
    (hW_meas : StronglyMeasurable W) (hW_L2 : MemLp W 2 P₀)
    (c : ∀ l : Fin C, Fin (N l) → ℝ) :
    MemLp (fun z : Ω₀ × (∀ l : Fin C, Fin (N l) → Ωξ) ↦
      ∑ l : Fin C, ∑ n : Fin (N l),
        c l n • (sg l n (W z.1 l n) (z.2 l n) - g l n (W z.1 l n))) 2
      (P₀.prod (Measure.pi fun l ↦ Measure.pi fun n ↦ Pξ l n)) ∧
    ∫ z : Ω₀ × (∀ l : Fin C, Fin (N l) → Ωξ),
      ‖∑ l : Fin C, ∑ n : Fin (N l),
        c l n • (sg l n (W z.1 l n) (z.2 l n) - g l n (W z.1 l n))‖ ^ 2
        ∂(P₀.prod (Measure.pi fun l ↦ Measure.pi fun n ↦ Pξ l n)) ≤
      ∑ l : Fin C, ∑ n : Fin (N l), (c l n) ^ 2 * varBound := by
  let Y : ∀ l : Fin C, Fin (N l) → Ω₀ → Ωξ → EuclideanSpace ℝ (Fin d) :=
    fun l n ω₀ ξ ↦ c l n • (sg l n (W ω₀ l n) ξ - g l n (W ω₀ l n))
  have hY_L2 : ∀ l n,
      StronglyMeasurable (fun q : Ω₀ × Ωξ ↦ Y l n q.1 q.2) ∧
      MemLp (fun q : Ω₀ × Ωξ ↦ Y l n q.1 q.2) 2 (P₀.prod (Pξ l n)) := by
    intro l n
    have hWln_meas : StronglyMeasurable (fun ω₀ ↦ W ω₀ l n) :=
      (continuous_apply n).comp_stronglyMeasurable
        ((continuous_apply l).comp_stronglyMeasurable hW_meas)
    have hWln_L2 : MemLp (fun ω₀ ↦ W ω₀ l n) 2 P₀ := memLp_eval_cluster_dev hW_L2 l n
    obtain ⟨hsg_meas, hsg_L2⟩ := memLp_stochGrad_comp (hsg l n) (hg_lip l n) hWln_meas hWln_L2
    obtain ⟨hg_meas, hg_L2⟩ := memLp_grad_comp (hg_lip l n) hWln_meas hWln_L2
    exact ⟨(hsg_meas.sub (hg_meas.comp_measurable measurable_fst)).const_smul (c l n),
      (hsg_L2.sub (hg_L2.comp_fst (Pξ l n))).const_smul (c l n)⟩
  have hY_meas : ∀ l n ω₀, StronglyMeasurable (Y l n ω₀) := by
    intro l n ω₀
    have h1 : StronglyMeasurable (sg l n (W ω₀ l n)) :=
      (hsg l n).2.1.comp_measurable (measurable_const.prodMk measurable_id)
    exact (h1.sub stronglyMeasurable_const).const_smul (c l n)
  have hY_int : ∀ l n ω₀, Integrable (Y l n ω₀) (Pξ l n) :=
    fun l n ω₀ ↦ (((hsg l n).2.2.1 _).sub (integrable_const _)).smul (c l n)
  have hY_zero : ∀ l n ω₀, ∫ ξ : Ωξ, Y l n ω₀ ξ ∂(Pξ l n) = 0 := by
    intro l n ω₀
    change ∫ ξ : Ωξ, c l n • (sg l n (W ω₀ l n) ξ - g l n (W ω₀ l n)) ∂(Pξ l n) = 0
    rw [integral_smul, integral_sub ((hsg l n).2.2.1 _) (integrable_const _),
      (hsg l n).2.2.2.2.1 _, integral_const]
    simp
  have hAll_L2 : MemLp
      (fun z : Ω₀ × (∀ l : Fin C, Fin (N l) → Ωξ) ↦
        ∑ l : Fin C, ∑ n : Fin (N l), Y l n z.1 (z.2 l n)) 2
      (P₀.prod (Measure.pi fun l ↦ Measure.pi fun n ↦ Pξ l n)) := by
    refine memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦
      memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦ ?_
    exact (memLp_prod_clusterDev (P₀ := P₀) (P := Pξ) l n
      (hY_L2 l n).1 (hY_L2 l n).2).2
  refine ⟨hAll_L2, ?_⟩
  have horth := integral_nested_pi_zero_mean_sum_norm_sq Y
    (fun l n ↦ (hY_L2 l n).2) hY_meas hY_int hY_zero
  calc ∫ z : Ω₀ × (∀ l : Fin C, Fin (N l) → Ωξ),
        ‖∑ l : Fin C, ∑ n : Fin (N l),
          c l n • (sg l n (W z.1 l n) (z.2 l n) - g l n (W z.1 l n))‖ ^ 2
        ∂(P₀.prod (Measure.pi fun l ↦ Measure.pi fun n ↦ Pξ l n))
      = ∫ z : Ω₀ × (∀ l : Fin C, Fin (N l) → Ωξ),
          ‖∑ l : Fin C, ∑ n : Fin (N l), Y l n z.1 (z.2 l n)‖ ^ 2
          ∂(P₀.prod (Measure.pi fun l ↦ Measure.pi fun n ↦ Pξ l n)) := rfl
    _ = ∑ l : Fin C, ∑ n : Fin (N l),
          ∫ z : Ω₀ × Ωξ, ‖Y l n z.1 z.2‖ ^ 2 ∂(P₀.prod (Pξ l n)) := horth
    _ ≤ ∑ l : Fin C, ∑ n : Fin (N l), (c l n) ^ 2 * varBound := by
        refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
        have hint_sq : Integrable (fun q : Ω₀ × Ωξ ↦ ‖Y l n q.1 q.2‖ ^ 2) (P₀.prod (Pξ l n)) :=
          (hY_L2 l n).2.integrable_norm_pow (by norm_num)
        rw [integral_prod _ hint_sq]
        have hinner_b : ∀ ω₀ : Ω₀,
            ∫ ξ : Ωξ, ‖Y l n ω₀ ξ‖ ^ 2 ∂(Pξ l n) ≤ (c l n) ^ 2 * varBound := by
          intro ω₀
          have heq : (fun ξ : Ωξ ↦ ‖Y l n ω₀ ξ‖ ^ 2) =
              fun ξ : Ωξ ↦ (c l n) ^ 2 * ‖sg l n (W ω₀ l n) ξ - g l n (W ω₀ l n)‖ ^ 2 := by
            funext ξ
            simp only [Y, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          rw [heq, integral_const_mul]
          exact mul_le_mul_of_nonneg_left ((hsg l n).2.2.2.2.2 (W ω₀ l n)) (sq_nonneg _)
        calc ∫ ω₀ : Ω₀, ∫ ξ : Ωξ, ‖Y l n ω₀ ξ‖ ^ 2 ∂(Pξ l n) ∂P₀
            ≤ ∫ _ω₀ : Ω₀, (c l n) ^ 2 * varBound ∂P₀ :=
              integral_mono hint_sq.integral_prod_left (integrable_const _) hinner_b
          _ = (c l n) ^ 2 * varBound := by
              rw [integral_const]
              simp only [probReal_univ, smul_eq_mul, one_mul]

end StepVarianceHelpers

end Papers.arxiv_2403_01540
