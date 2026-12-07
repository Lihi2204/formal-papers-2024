module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Zhou, Yanglei Song, Serdar Yüksel,
   "Robustness to Model Approximation, Model Learning From Data, and Sample Complexity in
   Wasserstein Regular MDPs", arXiv:2410.14116 (v6), https://arxiv.org/abs/2410.14116v6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2410_14116.Defs
public import Papers.arxiv_2410_14116.OptimalityEquations

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Vanishing-Discount ACOE and Lipschitz Regularity of Value Functions

Lipschitz regularity of optimal discounted and minorized relative value functions, the bridge from
average-cost Wasserstein contraction to discounted equicontinuity, vanishing-discount canonical
triplets via Arzelà–Ascoli, joint Wasserstein-Lipschitz kernel integrals, and common-subsequence
extraction for two MDPs (`arXiv:2410.14116v6`, Section 2.1 and Section 2.4).

## Main declarations

- `Papers.arxiv_2410_14116.lipschitzWith_optDiscountedValue`:
  Lemma 2.3, Lipschitz regularity of `optDiscountedValue c T β` with
  constant `Lc / (1 - β * LT)` under `WassersteinRegular c T β Lc LT`.
- `Papers.arxiv_2410_14116.lipschitzWith_minorRelValue`:
  Lemma 2.4, Lipschitz regularity of `minorRelValue c T ρ ε` with constant
  `Lc / (1 - LT)` under `AverageWassersteinRegular c T Lc LT` and `Minorization T ρ ε`.
- `Papers.arxiv_2410_14116.AverageWassersteinRegular.toEquicontinuousAssump`:
  bridge deriving `EquicontinuousAssump c T (Lc / (1 - LT))` from `AverageWassersteinRegular`.
- `Papers.arxiv_2410_14116.shiftedDiscountedValue`,
  `Papers.arxiv_2410_14116.IsCanonicalTriplet`,
  `Papers.arxiv_2410_14116.vanishIntegral`:
  shifted relative discounted value functions, canonical ACOE triplets, and kernel integral maps.
- `Papers.arxiv_2410_14116.vanishing_discount_subseq`:
  Theorem 2.3 (part 1) and Remark 2.5,
  extracting a vanishing-discount subsequence converging to a canonical triplet `(g*, h*, γ*)`.
- `Papers.arxiv_2410_14116.vanishIntegral_lipschitz`,
  `Papers.arxiv_2410_14116.vanishIntegral_tendstoUniformly`,
  `Papers.arxiv_2410_14116.vanishIntegral_lipschitz_and_tendsto`:
  Theorem 2.3 (part 2), `(L * Ltilde)`-Lipschitz regularity in the product $\ell_1$ metric and
  uniform/pointwise convergence of kernel integrals under `KernelJointWassersteinLipschitz`.
- `Papers.arxiv_2410_14116.thrm_vanish_main`,
  `Papers.arxiv_2410_14116.thrm_vanish_main_joint`:
  full Theorem 2.3 statements with an explicit strictly increasing sequence `β n → 1`.
- `Papers.arxiv_2410_14116.exists_common_vanishing_discount_subseq`:
  joint subsequence corollary yielding canonical triplets for two MDPs along the same sequence `β`.

## Source correspondence

Corresponds to `ZSYModelApproximation.tex` (`arXiv:2410.14116v6`):
- Section 2.1:
  vanishing-discount existence of canonical triplets and joint Lipschitz kernel integrals.
- Section 2.4 (`\label{lipbellman}`, and the bridge after `\label{acoelip}`):
  Lipschitz constants of optimal discounted and minorized relative value functions.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2410_14116

section Helpers

private lemma integrable_of_bdd_meas {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (hbdd : ∃ M : ℝ, ∀ ω, |f ω| ≤ M) :
    Integrable f μ :=
  let ⟨M, hM⟩ := hbdd
  .of_bound hf.aestronglyMeasurable M (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hM ω)

private lemma bdd_of_bcf {X : Type*} [TopologicalSpace X] (v : X →ᵇ ℝ) :
    ∃ M : ℝ, ∀ x, |v x| ≤ M :=
  ⟨‖v‖, fun x ↦ by simpa [Real.norm_eq_abs] using v.norm_coe_le_norm x⟩

private lemma bddBelow_range_of_bdd {ι : Type*} {f : ι → ℝ} (h : ∃ M : ℝ, ∀ i, |f i| ≤ M) :
    BddBelow (Set.range f) :=
  let ⟨M, hM⟩ := h
  ⟨-M, forall_mem_range.2 fun i ↦ (abs_le.1 (hM i)).1⟩

private lemma abs_integral_prob_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ ω, |f ω| ≤ M) :
    |∫ ω, f ω ∂μ| ≤ M := by
  by_cases hi : Integrable f μ
  · exact abs_integral_le_integral_abs.trans
      ((integral_mono hi.abs (integrable_const M) hf).trans (by simp))
  · rw [integral_undef hi, abs_zero]
    exact hM

private lemma abs_ciInf_sub_ciInf_le {ι : Type*} [Nonempty ι] {f g : ι → ℝ} {D : ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g)) (hfg : ∀ i, |f i - g i| ≤ D) :
    |(⨅ i, f i) - (⨅ i, g i)| ≤ D := by
  have h1 : (⨅ i, g i) - D ≤ ⨅ i, f i :=
    le_ciInf fun i ↦ by linarith [ciInf_le hg i, (abs_le.1 (hfg i)).1]
  have h2 : (⨅ i, f i) - D ≤ ⨅ i, g i :=
    le_ciInf fun i ↦ by linarith [ciInf_le hf i, (abs_le.1 (hfg i)).2]
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma isClosed_lipschitzWith_bcf {X : Type*} [PseudoMetricSpace X] (K : ℝ≥0) :
    IsClosed {v : X →ᵇ ℝ | LipschitzWith K v} := by
  rw [← isSeqClosed_iff_isClosed]
  intro f v hf hv
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hpt : ∀ z : X, Tendsto (fun n : ℕ ↦ f n z) atTop (𝓝 (v z)) := fun z ↦
    ((BoundedContinuousFunction.lipschitz_eval_const z).continuous.tendsto v).comp hv
  exact le_of_tendsto ((hpt x).dist (hpt y))
    (Eventually.of_forall fun n ↦ (hf n).dist_le_mul x y)

private lemma abs_integral_sub_le_of_lipschitz_wasserstein {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ≥0} {v : X → ℝ} (hv : LipschitzWith L v) (hμ : Integrable v μ) (hν : Integrable v ν)
    {C : ℝ} (hC0 : 0 ≤ C) (hW : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal C) :
    |∫ y, v y ∂μ - ∫ y, v y ∂ν| ≤ (L : ℝ) * C := by
  have hle : ENNReal.ofReal |∫ y, v y ∂μ - ∫ y, v y ∂ν| ≤ ENNReal.ofReal ((L : ℝ) * C) := by
    calc ENNReal.ofReal |∫ y, v y ∂μ - ∫ y, v y ∂ν|
        ≤ (L : ℝ≥0∞) * TauCeti.wassersteinEDist 1 μ ν :=
          ofReal_abs_integral_sub_le_mul_wassersteinEDist hv hμ hν
      _ ≤ (L : ℝ≥0∞) * ENNReal.ofReal C := mul_le_mul_right hW (L : ℝ≥0∞)
      _ = ENNReal.ofReal ((L : ℝ) * C) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg L.coe_nonneg hC0)).1 hle

private lemma abs_bellman_step_sub_le {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSpace U] [Nonempty U]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T]
    {β : ℝ} (hβ0 : 0 ≤ β) {Lc LT K : ℝ≥0}
    (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M)
    (hc_lip : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    (hT_lip : ∀ u : U, ∀ x y : X,
      TauCeti.wassersteinEDist 1 (T (x, u)) (T (y, u)) ≤ (LT : ℝ≥0∞) * edist x y)
    {v : X → ℝ} (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M) (hv_lip : LipschitzWith K v) (x y : X) :
    |bellmanOp c T β v x - bellmanOp c T β v y| ≤
      ((Lc : ℝ) + β * (K : ℝ) * (LT : ℝ)) * dist x y := by
  obtain ⟨Mc, hMc⟩ := hc_bdd
  obtain ⟨Mv, hMv⟩ := hv_bdd
  have hMv0 : 0 ≤ Mv := le_trans (abs_nonneg (v x)) (hMv x)
  have hbdd_at : ∀ z : X,
      BddBelow (Set.range fun u : U ↦ c (z, u) + β * ∫ w, v w ∂(T (z, u))) := fun z ↦
    bddBelow_range_of_bdd ⟨Mc + β * Mv, fun u ↦ (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_of_nonneg hβ0]
      exact add_le_add (hMc (z, u))
        (mul_le_mul_of_nonneg_left (abs_integral_prob_le hMv0 hMv) hβ0)⟩
  rw [bellmanOp_apply, bellmanOp_apply]
  refine abs_ciInf_sub_ciInf_le (hbdd_at x) (hbdd_at y) fun u ↦ ?_
  have hc_xy : |c (x, u) - c (y, u)| ≤ (Lc : ℝ) * dist x y := by
    simpa [Real.dist_eq] using (hc_lip u).dist_le_mul x y
  have hW_xy : TauCeti.wassersteinEDist 1 (T (x, u)) (T (y, u)) ≤
      ENNReal.ofReal ((LT : ℝ) * dist x y) := by
    refine (hT_lip u x y).trans_eq ?_
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul LT.coe_nonneg]
  have hint_xy : |∫ w, v w ∂(T (x, u)) - ∫ w, v w ∂(T (y, u))| ≤
      (K : ℝ) * ((LT : ℝ) * dist x y) :=
    abs_integral_sub_le_of_lipschitz_wasserstein hv_lip
      (integrable_of_bdd_meas hv_lip.continuous.measurable ⟨Mv, hMv⟩)
      (integrable_of_bdd_meas hv_lip.continuous.measurable ⟨Mv, hMv⟩)
      (mul_nonneg LT.coe_nonneg dist_nonneg) hW_xy
  calc |(c (x, u) + β * ∫ w, v w ∂(T (x, u))) - (c (y, u) + β * ∫ w, v w ∂(T (y, u)))|
      = |(c (x, u) - c (y, u)) + β * (∫ w, v w ∂(T (x, u)) - ∫ w, v w ∂(T (y, u)))| := by
        congr 1; ring
    _ ≤ |c (x, u) - c (y, u)| + β * |∫ w, v w ∂(T (x, u)) - ∫ w, v w ∂(T (y, u))| := by
        have htri := abs_add_le (c (x, u) - c (y, u))
          (β * (∫ w, v w ∂(T (x, u)) - ∫ w, v w ∂(T (y, u))))
        rwa [abs_mul, abs_of_nonneg hβ0] at htri
    _ ≤ (Lc : ℝ) * dist x y + β * ((K : ℝ) * ((LT : ℝ) * dist x y)) :=
        add_le_add hc_xy (mul_le_mul_of_nonneg_left hint_xy hβ0)
    _ = ((Lc : ℝ) + β * (K : ℝ) * (LT : ℝ)) * dist x y := by ring

end Helpers

/-! ### 1. Lipschitz Regularity of Optimal Value Functions (Lemmas 2.3 and 2.4) -/

section ValueFunctionLipschitz

/-- **Lemma 2.3**: under `WassersteinRegular c T β Lc LT`, the optimal
`β`-discounted value function `optDiscountedValue c T β` is `Lc / (1 - β * LT)`-Lipschitz with
respect to the state variable. -/
theorem lipschitzWith_optDiscountedValue {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {β : ℝ} {Lc LT : ℝ≥0}
    (hW : WassersteinRegular c T β Lc LT) :
    LipschitzWith
      (⟨(Lc : ℝ) / (1 - β * (LT : ℝ)),
        div_nonneg Lc.coe_nonneg (sub_pos.2 hW.beta_mul_LT_lt_one).le⟩ : ℝ≥0)
      (optDiscountedValue c T β) := by
  set K : ℝ≥0 :=
    ⟨(Lc : ℝ) / (1 - β * (LT : ℝ)),
      div_nonneg Lc.coe_nonneg (sub_pos.2 hW.beta_mul_LT_lt_one).le⟩
  set S : Set (X →ᵇ ℝ) := {v | LipschitzWith K v}
  set F : (X →ᵇ ℝ) → (X →ᵇ ℝ) := bellmanOpBdd hW.toBasicRegularity hW.beta_pos.le
  have h1 : 0 < 1 - β * (LT : ℝ) := sub_pos.2 hW.beta_mul_LT_lt_one
  have hKeq : (Lc : ℝ) + β * (K : ℝ) * (LT : ℝ) = (K : ℝ) := by
    change (Lc : ℝ) + β * ((Lc : ℝ) / (1 - β * (LT : ℝ))) * (LT : ℝ) =
      (Lc : ℝ) / (1 - β * (LT : ℝ))
    field_simp [h1.ne']
    ring
  have hS_closed : IsClosed S := isClosed_lipschitzWith_bcf K
  have h0_mem : (0 : X →ᵇ ℝ) ∈ S :=
    LipschitzWith.of_dist_le_mul fun _ _ ↦ by
      simp only [FunLike.coe_zero, Pi.zero_apply, dist_self]
      exact mul_nonneg K.coe_nonneg dist_nonneg
  have hmaps : MapsTo F S S := by
    intro v hv
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, bellmanOpBdd_apply, bellmanOpBdd_apply]
    have hstep := abs_bellman_step_sub_le (T := T) hW.beta_pos.le hW.cost_bdd
      hW.cost_lipschitz_x hW.kernel_lipschitz_x (bdd_of_bcf v) hv x y
    rwa [hKeq] at hstep
  have hiter_mem : ∀ n : ℕ, F^[n] 0 ∈ S := fun n ↦ hmaps.iterate n h0_mem
  have htend : Tendsto (fun n : ℕ ↦ F^[n] 0) atTop
      (𝓝 (optDiscountedValueBdd hW.toBasicRegularity hW.beta_pos.le hW.beta_lt_one)) := by
    rw [optDiscountedValueBdd_def]
    exact (contractingWith_bellmanOpBdd hW.toBasicRegularity hW.beta_pos.le
      hW.beta_lt_one).tendsto_iterate_fixedPoint 0
  have hlim_mem : optDiscountedValueBdd hW.toBasicRegularity hW.beta_pos.le hW.beta_lt_one ∈ S :=
    hS_closed.mem_of_tendsto htend (Eventually.of_forall hiter_mem)
  have hfun : optDiscountedValue c T β =
      ⇑(optDiscountedValueBdd hW.toBasicRegularity hW.beta_pos.le hW.beta_lt_one) :=
    funext fun x ↦ (optDiscountedValueBdd_apply hW.toBasicRegularity hW.beta_pos.le
      hW.beta_lt_one x).symm
  exact hfun ▸ hlim_mem

/-- **Lemma 2.4**: under `AverageWassersteinRegular c T Lc LT` and
`Minorization T ρ ε`, the minorized relative value function `minorRelValue c T ρ ε` is
`Lc / (1 - LT)`-Lipschitz with respect to the state variable (independently of `ε`). -/
theorem lipschitzWith_minorRelValue {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T]
    {ρ : Measure X} {ε : ℝ} {Lc LT : ℝ≥0}
    (hAW : AverageWassersteinRegular c T Lc LT) (hmin : Minorization T ρ ε) :
    LipschitzWith
      (⟨(Lc : ℝ) / (1 - (LT : ℝ)),
        div_nonneg Lc.coe_nonneg (sub_pos.2 hAW.LT_lt_one).le⟩ : ℝ≥0)
      (minorRelValue c T ρ ε) := by
  set K : ℝ≥0 :=
    ⟨(Lc : ℝ) / (1 - (LT : ℝ)), div_nonneg Lc.coe_nonneg (sub_pos.2 hAW.LT_lt_one).le⟩
  set S : Set (X →ᵇ ℝ) := {v | LipschitzWith K v}
  set F : (X →ᵇ ℝ) → (X →ᵇ ℝ) := minorBellmanOpBdd hAW.toBasicRegularity hmin
  have h1 : 0 < 1 - (LT : ℝ) := sub_pos.2 hAW.LT_lt_one
  have hKeq : (Lc : ℝ) + (K : ℝ) * (LT : ℝ) = (K : ℝ) := by
    change (Lc : ℝ) + ((Lc : ℝ) / (1 - (LT : ℝ))) * (LT : ℝ) = (Lc : ℝ) / (1 - (LT : ℝ))
    field_simp [h1.ne']
    ring
  have hS_closed : IsClosed S := isClosed_lipschitzWith_bcf K
  have h0_mem : (0 : X →ᵇ ℝ) ∈ S :=
    LipschitzWith.of_dist_le_mul fun _ _ ↦ by
      simp only [FunLike.coe_zero, Pi.zero_apply, dist_self]
      exact mul_nonneg K.coe_nonneg dist_nonneg
  have hmaps : MapsTo F S S := by
    intro v hv
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, minorBellmanOpBdd_apply, minorBellmanOpBdd_apply,
      minorBellmanOp_eq_sub T ρ ε hAW.cost_bdd (bdd_of_bcf v) x,
      minorBellmanOp_eq_sub T ρ ε hAW.cost_bdd (bdd_of_bcf v) y, sub_sub_sub_cancel_right]
    have hstep := abs_bellman_step_sub_le (T := T) (β := 1) zero_le_one hAW.cost_bdd
      hAW.cost_lipschitz_x hAW.kernel_lipschitz_x (bdd_of_bcf v) hv x y
    simp only [bellmanOp_apply, one_mul] at hstep
    rwa [hKeq] at hstep
  have hiter_mem : ∀ n : ℕ, F^[n] 0 ∈ S := fun n ↦ hmaps.iterate n h0_mem
  have htend : Tendsto (fun n : ℕ ↦ F^[n] 0) atTop
      (𝓝 (minorRelValueBdd hAW.toBasicRegularity hmin)) := by
    rw [minorRelValueBdd_def]
    exact (contractingWith_minorBellmanOpBdd hAW.toBasicRegularity
      hmin).tendsto_iterate_fixedPoint 0
  have hlim_mem : minorRelValueBdd hAW.toBasicRegularity hmin ∈ S :=
    hS_closed.mem_of_tendsto htend (Eventually.of_forall hiter_mem)
  have hfun : minorRelValue c T ρ ε = ⇑(minorRelValueBdd hAW.toBasicRegularity hmin) :=
    funext fun x ↦ (minorRelValueBdd_apply hAW.toBasicRegularity hmin x).symm
  exact hfun ▸ hlim_mem

/-- Bridge from `AverageWassersteinRegular` (Assumption 2.2) to `EquicontinuousAssump`
(Assumption 2.1(b)) with uniform Lipschitz constant `Lc / (1 - LT)`. -/
theorem AverageWassersteinRegular.toEquicontinuousAssump {X U : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace U] [PolishSpace U]
    [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {Lc LT : ℝ≥0}
    (hAW : AverageWassersteinRegular c T Lc LT) :
    EquicontinuousAssump c T
      ⟨(Lc : ℝ) / (1 - (LT : ℝ)),
        div_nonneg Lc.coe_nonneg (sub_pos.2 hAW.LT_lt_one).le⟩ := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun β hβ_ge hβ_lt ↦ ?_⟩
  have hβ_pos : 0 < β := by linarith
  have hW := hAW.toWassersteinRegular hβ_pos hβ_lt
  have hlip := lipschitzWith_optDiscountedValue hW
  refine hlip.weaken ?_
  change (Lc : ℝ) / (1 - β * (LT : ℝ)) ≤ (Lc : ℝ) / (1 - (LT : ℝ))
  have hden1 : 0 < 1 - (LT : ℝ) := sub_pos.2 hAW.LT_lt_one
  have hden2 : 1 - (LT : ℝ) ≤ 1 - β * (LT : ℝ) := by
    have hLT0 : (0 : ℝ) ≤ LT := LT.coe_nonneg
    nlinarith
  exact div_le_div_of_nonneg_left Lc.coe_nonneg hden1 hden2

end ValueFunctionLipschitz

/-! ### 2. Shifted Value Functions, Canonical Triplets, and Kernel Integrals -/

section VanishingDiscountDefs

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- Shifted discounted value function `h_{c, T, β}(x) = J_β^*(c, T)(x) - J_β^*(c, T)(z)` anchored
at a reference state `z : X`. -/
noncomputable def shiftedDiscountedValue (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T]
    (β : ℝ) (z x : X) : ℝ :=
  optDiscountedValue c T β x - optDiscountedValue c T β z

/-- Definitional unfolding of `shiftedDiscountedValue`. -/
theorem shiftedDiscountedValue_def (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T]
    (β : ℝ) (z : X) :
    shiftedDiscountedValue c T β z = fun x ↦ optDiscountedValue c T β x -
      optDiscountedValue c T β z := by
  funext x
  rw [shiftedDiscountedValue]

/-- Pointwise evaluation of `shiftedDiscountedValue`. -/
@[simp]
theorem shiftedDiscountedValue_apply (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T]
    (β : ℝ) (z x : X) :
    shiftedDiscountedValue c T β z x = optDiscountedValue c T β x - optDiscountedValue c T β z := by
  rw [shiftedDiscountedValue_def]

/-- `shiftedDiscountedValue` vanishes at its anchor state `z`. -/
theorem shiftedDiscountedValue_self (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T]
    (β : ℝ) (z : X) :
    shiftedDiscountedValue c T β z z = 0 := by
  rw [shiftedDiscountedValue_apply, sub_self]

/-- A canonical ACOE triplet `(g, h, γ)` for the MDP `(c, T)`: `h` is bounded measurable, `γ` is a
measurable stationary selector, `(g, h)` solves the ACOE, `γ` attains the ACOE pointwise, and both
`optAverageValue c T` and `averageValue c T (stationaryPolicy γ γ_meas)` equal the constant `g`. -/
structure IsCanonicalTriplet (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T]
    (g : ℝ) (h : X → ℝ) (γ : X → U) : Prop where
  /-- The relative value function `h` is measurable. -/
  h_meas : Measurable h
  /-- The relative value function `h` is uniformly bounded. -/
  h_bdd : ∃ M : ℝ, ∀ x, |h x| ≤ M
  /-- The stationary selector `γ` is measurable. -/
  γ_meas : Measurable γ
  /-- `(g, h)` solves the Average Cost Optimality Equation pointwise. -/
  acoe : ∀ x, g + h x = ⨅ u : U, (c (x, u) + ∫ y, h y ∂(T (x, u)))
  /-- The stationary selector `γ` attains the ACOE infimum pointwise. -/
  attain : ∀ x, g + h x = c (x, γ x) + ∫ y, h y ∂(T (x, γ x))
  /-- The optimal average cost equals `g` for every initial state. -/
  optAverageValue_eq : ∀ x, optAverageValue c T x = g
  /-- The stationary policy `γ` achieves average cost `g` for every initial state. -/
  averageValue_eq : ∀ x, averageValue c T (stationaryPolicy γ γ_meas) x = g

/-- Characterization of `IsCanonicalTriplet`. -/
@[simp, grind =]
theorem isCanonicalTriplet_iff (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T]
    (g : ℝ) (h : X → ℝ) (γ : X → U) :
    IsCanonicalTriplet c T g h γ ↔
      Measurable h ∧ (∃ M : ℝ, ∀ x, |h x| ≤ M) ∧
        (∃ hγ : Measurable γ,
          (∀ x, g + h x = ⨅ u : U, (c (x, u) + ∫ y, h y ∂(T (x, u)))) ∧
          (∀ x, g + h x = c (x, γ x) + ∫ y, h y ∂(T (x, γ x))) ∧
          (∀ x, optAverageValue c T x = g) ∧
          (∀ x, averageValue c T (stationaryPolicy γ hγ) x = g)) :=
  ⟨fun ht ↦ ⟨ht.h_meas, ht.h_bdd, ht.γ_meas, ht.acoe, ht.attain, ht.optAverageValue_eq,
      ht.averageValue_eq⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Kernel expectation map `mathcal{I}_h(x, u) = ∫ h(x') T(dx' | x, u)` on `X × U`. -/
noncomputable def vanishIntegral (T : Kernel (X × U) X) (h : X → ℝ) (p : X × U) : ℝ :=
  ∫ x', h x' ∂(T p)

/-- Definitional unfolding of `vanishIntegral`. -/
theorem vanishIntegral_def (T : Kernel (X × U) X) (h : X → ℝ) :
    vanishIntegral T h = fun p ↦ ∫ x', h x' ∂(T p) := by
  funext p
  rw [vanishIntegral]

/-- Pointwise evaluation of `vanishIntegral`. -/
@[simp]
theorem vanishIntegral_apply (T : Kernel (X × U) X) (h : X → ℝ) (p : X × U) :
    vanishIntegral T h p = ∫ x', h x' ∂(T p) := by
  rw [vanishIntegral_def]

end VanishingDiscountDefs

/-! ### 3. Vanishing-Discount ACOE (Theorem 2.3 and Remark 2.5) -/

section VanishingDiscountMain

private lemma shifted_dcoe {X U : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T]
    (hreg : BasicRegularity c T) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (z x : X) :
    (1 - β) * optDiscountedValue c T β z + shiftedDiscountedValue c T β z x =
      ⨅ u : U, (c (x, u) + β * ∫ y, shiftedDiscountedValue c T β z y ∂(T (x, u))) := by
  obtain ⟨hcont, hbdd, hfix, -, -⟩ := dcoe_basicRegularity hreg hβ0 hβ1
  obtain ⟨Mc, hMc⟩ := hreg.cost_bdd
  obtain ⟨Mv, hMv⟩ := hbdd
  have hMv0 : 0 ≤ Mv := le_trans (abs_nonneg (optDiscountedValue c T β z)) (hMv z)
  have hJ_int : ∀ u : U, Integrable (optDiscountedValue c T β) (T (x, u)) := fun u ↦
    integrable_of_bdd_meas hcont.measurable ⟨Mv, hMv⟩
  have hshift_int : ∀ u : U,
      ∫ y, shiftedDiscountedValue c T β z y ∂(T (x, u)) =
        (∫ y, optDiscountedValue c T β y ∂(T (x, u))) - optDiscountedValue c T β z := fun u ↦ by
    simp only [shiftedDiscountedValue_def]
    rw [integral_sub (hJ_int u) (integrable_const _)]
    simp [integral_const]
  have hbdd1 : BddBelow (Set.range fun u : U ↦
      c (x, u) + β * ∫ y, optDiscountedValue c T β y ∂(T (x, u))) :=
    bddBelow_range_of_bdd ⟨Mc + β * Mv, fun u ↦ (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_of_nonneg hβ0]
      exact add_le_add (hMc (x, u))
        (mul_le_mul_of_nonneg_left (abs_integral_prob_le hMv0 hMv) hβ0)⟩
  have hbdd2 : BddBelow (Set.range fun u : U ↦
      c (x, u) + β * ∫ y, shiftedDiscountedValue c T β z y ∂(T (x, u))) :=
    bddBelow_range_of_bdd ⟨Mc + β * Mv + |β * optDiscountedValue c T β z|, fun u ↦ by
      rw [hshift_int u,
        show c (x, u) + β * ((∫ y, optDiscountedValue c T β y ∂(T (x, u))) -
          optDiscountedValue c T β z) =
          (c (x, u) + β * ∫ y, optDiscountedValue c T β y ∂(T (x, u))) -
            β * optDiscountedValue c T β z by ring]
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
      rw [abs_mul, abs_of_nonneg hβ0]
      exact add_le_add (hMc (x, u))
        (mul_le_mul_of_nonneg_left (abs_integral_prob_le hMv0 hMv) hβ0)⟩
  have hinf_eq :
      (⨅ u : U, (c (x, u) + β * ∫ y, shiftedDiscountedValue c T β z y ∂(T (x, u)))) =
        (⨅ u : U, (c (x, u) + β * ∫ y, optDiscountedValue c T β y ∂(T (x, u)))) -
          β * optDiscountedValue c T β z := by
    refine le_antisymm ?_ (le_ciInf fun u ↦ by
      rw [hshift_int u]
      linarith [ciInf_le hbdd1 u])
    have hle :
        (⨅ u : U, (c (x, u) + β * ∫ y, shiftedDiscountedValue c T β z y ∂(T (x, u)))) +
          β * optDiscountedValue c T β z ≤
        ⨅ u : U, (c (x, u) + β * ∫ y, optDiscountedValue c T β y ∂(T (x, u))) :=
      le_ciInf fun u ↦ by
        have hu := ciInf_le hbdd2 u
        rw [hshift_int u] at hu
        linarith
    linarith
  have hx := hfix x
  rw [bellmanOp_apply] at hx
  rw [hinf_eq, ← hx, shiftedDiscountedValue_apply]
  ring

private lemma tendsto_inf_vanish {X U : Type*} [MeasurableSpace X] [MeasurableSpace U] [Nonempty U]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T]
    (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M)
    {β : ℕ → ℝ} (hβ0 : ∀ k, 0 ≤ β k) (hβ_lim : Tendsto β atTop (𝓝 1))
    {hSeq : ℕ → X → ℝ} {hStar : X → ℝ}
    (hhSeq_meas : ∀ k, Measurable (hSeq k)) (hhStar_meas : Measurable hStar)
    (hhStar_bdd : ∃ M : ℝ, ∀ y, |hStar y| ≤ M)
    (hUnif : TendstoUniformly hSeq hStar atTop) (x : X) :
    Tendsto
      (fun k ↦ ⨅ u : U, (c (x, u) + β k * ∫ y, hSeq k y ∂(T (x, u))))
      atTop
      (𝓝 (⨅ u : U, (c (x, u) + ∫ y, hStar y ∂(T (x, u))))) := by
  obtain ⟨Mc, hMc⟩ := hc_bdd
  obtain ⟨Mh, hMh⟩ := hhStar_bdd
  have hMh0 : 0 ≤ Mh := le_trans (abs_nonneg (hStar x)) (hMh x)
  have hsup_tend : Tendsto (fun k ↦ supNorm (fun y ↦ hSeq k y - hStar y)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (Metric.tendstoUniformly_iff.1 hUnif (ε / 2) (half_pos hε))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNorm_nonneg _)]
    have hle : supNorm (fun y ↦ hSeq k y - hStar y) ≤ ε / 2 :=
      supNorm_le (half_pos hε).le fun y ↦ by
        have hy := hN k hk y
        rw [Real.dist_eq, abs_sub_comm] at hy
        exact hy.le
    linarith
  have hβ_bound : ∀ᶠ k in atTop, β k ≤ 2 := by
    filter_upwards [(tendsto_order.1 hβ_lim).2 2 (by norm_num)] with k hk using hk.le
  have hseq_bdd : ∀ᶠ k in atTop, ∀ y, |hSeq k y| ≤ Mh + 1 := by
    filter_upwards [Metric.tendstoUniformly_iff.1 hUnif 1 zero_lt_one] with k hk y
    have hy := hk y
    rw [Real.dist_eq, abs_sub_comm] at hy
    linarith [abs_sub_abs_le_abs_sub (hSeq k y) (hStar y), hMh y]
  have hbound_tend : Tendsto
      (fun k ↦ β k * supNorm (fun y ↦ hSeq k y - hStar y) + |β k - 1| * Mh) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ β k * supNorm (fun y ↦ hSeq k y - hStar y)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hβ_lim.mul hsup_tend
    have h2 : Tendsto (fun k ↦ |β k - 1| * Mh) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ |β k - 1|) atTop (𝓝 0) := by
        simpa only [sub_self, abs_zero] using
          (hβ_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
      simpa only [zero_mul] using hsub.mul_const Mh
    simpa only [add_zero] using h1.add h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hbound_tend
  filter_upwards [hseq_bdd] with k hk_bdd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  have hbdd_k : BddBelow (Set.range fun u : U ↦ c (x, u) + β k * ∫ y, hSeq k y ∂(T (x, u))) :=
    bddBelow_range_of_bdd ⟨Mc + β k * (Mh + 1), fun u ↦ (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_of_nonneg (hβ0 k)]
      exact add_le_add (hMc (x, u))
        (mul_le_mul_of_nonneg_left (abs_integral_prob_le (by linarith) hk_bdd) (hβ0 k))⟩
  have hbdd_inf : BddBelow (Set.range fun u : U ↦ c (x, u) + ∫ y, hStar y ∂(T (x, u))) :=
    bddBelow_range_of_bdd ⟨Mc + Mh, fun u ↦
      (abs_add_le _ _).trans (add_le_add (hMc (x, u)) (abs_integral_prob_le hMh0 hMh))⟩
  refine abs_ciInf_sub_ciInf_le hbdd_k hbdd_inf fun u ↦ ?_
  have hdiff_bdd : ∃ M : ℝ, ∀ y, |hSeq k y - hStar y| ≤ M :=
    ⟨Mh + 1 + Mh, fun y ↦ (abs_sub _ _).trans (add_le_add (hk_bdd y) (hMh y))⟩
  have h1 : |∫ y, hSeq k y ∂(T (x, u)) - ∫ y, hStar y ∂(T (x, u))| ≤
      supNorm (fun y ↦ hSeq k y - hStar y) := by
    rw [← integral_sub (integrable_of_bdd_meas (hhSeq_meas k) ⟨Mh + 1, hk_bdd⟩)
      (integrable_of_bdd_meas hhStar_meas ⟨Mh, hMh⟩)]
    exact abs_integral_prob_le (supNorm_nonneg _)
      (fun y ↦ abs_le_supNorm_of_bdd hdiff_bdd y)
  have h2 : |∫ y, hStar y ∂(T (x, u))| ≤ Mh := abs_integral_prob_le hMh0 hMh
  calc |(c (x, u) + β k * ∫ y, hSeq k y ∂(T (x, u))) -
        (c (x, u) + ∫ y, hStar y ∂(T (x, u)))|
      = |β k * (∫ y, hSeq k y ∂(T (x, u)) - ∫ y, hStar y ∂(T (x, u))) +
          (β k - 1) * ∫ y, hStar y ∂(T (x, u))| := by congr 1; ring
    _ ≤ |β k * (∫ y, hSeq k y ∂(T (x, u)) - ∫ y, hStar y ∂(T (x, u)))| +
          |(β k - 1) * ∫ y, hStar y ∂(T (x, u))| := abs_add_le _ _
    _ = β k * |∫ y, hSeq k y ∂(T (x, u)) - ∫ y, hStar y ∂(T (x, u))| +
          |β k - 1| * |∫ y, hStar y ∂(T (x, u))| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hβ0 k)]
    _ ≤ β k * supNorm (fun y ↦ hSeq k y - hStar y) + |β k - 1| * Mh :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (hβ0 k))
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))

/-- **Theorem 2.3 (part 1) and Remark 2.5**: on a compact metric state space `X` and compact
Polish action
space `U`, under `BasicRegularity c T` and `EquicontinuousAssump c T L`, for any anchor state
`z : X` and any sequence `β : ℕ → ℝ` in `(0, 1)` converging to `1`, there exist a strictly
increasing extraction `φ : ℕ → ℕ` and a canonical triplet `(gStar, hStar, γStar)` with `hStar`
continuous, `L`-Lipschitz, and `hStar z = 0`, such that `(1 - β (φ k)) * J^*_{β (φ k)}(x) → gStar`
for every `x` and `shiftedDiscountedValue c T (β (φ k)) z → hStar` uniformly on `X`. -/
theorem vanishing_discount_subseq {X U : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U]
    [Nonempty U] [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {L : ℝ≥0}
    (hreg : BasicRegularity c T) (heq : EquicontinuousAssump c T L)
    (z : X) {β : ℕ → ℝ} (hβ_mem : ∀ n, 0 < β n ∧ β n < 1)
    (hβ_lim : Tendsto β atTop (𝓝 1)) :
    ∃ (φ : ℕ → ℕ) (gStar : ℝ) (hStar : X → ℝ) (γStar : X → U),
      StrictMono φ ∧
      IsCanonicalTriplet c T gStar hStar γStar ∧
      Continuous hStar ∧
      LipschitzWith L hStar ∧
      hStar z = 0 ∧
      (∀ x : X,
        Tendsto (fun k ↦ (1 - β (φ k)) * optDiscountedValue c T (β (φ k)) x) atTop (𝓝 gStar)) ∧
      TendstoUniformly (fun k ↦ shiftedDiscountedValue c T (β (φ k)) z) hStar atTop := by
  obtain ⟨βStar, hβStar0, hβStar1, hLip_tail⟩ := heq.exists_betaStar
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_order.1 hβ_lim).1 βStar hβStar1)
  have hβ_ge : ∀ m : ℕ, βStar ≤ β (N₀ + m) := fun m ↦ (hN₀ (N₀ + m) (Nat.le_add_right N₀ m)).le
  have hLip_m : ∀ m : ℕ, LipschitzWith L (shiftedDiscountedValue c T (β (N₀ + m)) z) := fun m ↦ by
    have hL := hLip_tail (β (N₀ + m)) (hβ_ge m) (hβ_mem (N₀ + m)).2
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa only [shiftedDiscountedValue_apply, Real.dist_eq, sub_sub_sub_cancel_right] using
      hL.dist_le_mul x y
  set R : ℝ := (L : ℝ) * Metric.diam (Set.univ : Set X)
  have hR0 : 0 ≤ R := mul_nonneg L.coe_nonneg Metric.diam_nonneg
  have hbd_m : ∀ m : ℕ, ∀ x : X, |shiftedDiscountedValue c T (β (N₀ + m)) z x| ≤ R := fun m x ↦ by
    have h1 := (hLip_m m).dist_le_mul x z
    rw [shiftedDiscountedValue_self, Real.dist_eq, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ z)) L.coe_nonneg)
  let hBdd : ℕ → X →ᵇ ℝ := fun m ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (shiftedDiscountedValue c T (β (N₀ + m)) z)
      (hLip_m m).continuous R
      (fun x ↦ by simpa only [Real.norm_eq_abs] using hbd_m m x)
  have hBdd_apply : ∀ m x, hBdd m x = shiftedDiscountedValue c T (β (N₀ + m)) z x :=
    fun _ _ ↦ rfl
  have hA_comp : IsCompact (closure (Set.range hBdd)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-R) R) isCompact_Icc
      (Set.range hBdd) ?_ ?_
    · rintro _ x ⟨m, rfl⟩
      exact abs_le.1 (hbd_m m x)
    · have hmod : Tendsto (fun t : ℝ ↦ (L : ℝ) * t) (𝓝 0) (𝓝 0) := by
        simpa only [id_eq, mul_zero] using (continuous_id.const_mul (L : ℝ)).tendsto 0
      refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ ↦ (L : ℝ) * t) hmod
        ((↑) : Set.range hBdd → X → ℝ) fun x y f ↦ ?_
      rcases f.2 with ⟨m, hm⟩
      simpa only [← hm, hBdd_apply] using (hLip_m m).dist_le_mul x y
  obtain ⟨hStarBdd, -, φ₁, hφ₁_mono, hφ₁_lim⟩ :=
    hA_comp.isSeqCompact fun m ↦ subset_closure ⟨m, rfl⟩
  obtain ⟨Mc, hMc⟩ := hreg.cost_bdd
  have hMc0 : 0 ≤ Mc := le_trans (hreg.cost_nonneg (z, Classical.choice ‹Nonempty U›))
    (by simpa [abs_of_nonneg (hreg.cost_nonneg _)] using hMc (z, Classical.choice ‹Nonempty U›))
  let aSeq : ℕ → ℝ := fun k ↦ (1 - β (N₀ + φ₁ k)) * optDiscountedValue c T (β (N₀ + φ₁ k)) z
  have ha_mem : ∀ k : ℕ, aSeq k ∈ Set.Icc (0 : ℝ) Mc := fun k ↦ by
    have hβk := hβ_mem (N₀ + φ₁ k)
    have h1β : 0 < 1 - β (N₀ + φ₁ k) := sub_pos.2 hβk.2
    refine ⟨mul_nonneg h1β.le (optDiscountedValue_nonneg T hβk.1.le z hreg.cost_nonneg), ?_⟩
    have hle := optDiscountedValue_le_div T hβk.1.le hβk.2 z hreg.cost_nonneg
      (fun p ↦ (le_abs_self _).trans (hMc p))
    calc (1 - β (N₀ + φ₁ k)) * optDiscountedValue c T (β (N₀ + φ₁ k)) z
        ≤ (1 - β (N₀ + φ₁ k)) * (Mc / (1 - β (N₀ + φ₁ k))) :=
          mul_le_mul_of_nonneg_left hle h1β.le
      _ = Mc := mul_div_cancel₀ Mc h1β.ne'
  obtain ⟨gStar, -, φ₂, hφ₂_mono, hφ₂_lim⟩ := isCompact_Icc.isSeqCompact ha_mem
  let φ : ℕ → ℕ := fun k ↦ N₀ + φ₁ (φ₂ k)
  have hφ_mono : StrictMono φ := fun a b hab ↦
    Nat.add_lt_add_left (hφ₁_mono (hφ₂_mono hab)) N₀
  have hβφ_lim : Tendsto (fun k ↦ β (φ k)) atTop (𝓝 1) :=
    hβ_lim.comp hφ_mono.tendsto_atTop
  have hh_lim_bcf : Tendsto (fun k ↦ hBdd (φ₁ (φ₂ k))) atTop (𝓝 hStarBdd) :=
    hφ₁_lim.comp hφ₂_mono.tendsto_atTop
  have hh_unif : TendstoUniformly
      (fun k ↦ shiftedDiscountedValue c T (β (φ k)) z) (⇑hStarBdd) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hh_lim_bcf
  have hh_pt : ∀ x : X, Tendsto (fun k ↦ shiftedDiscountedValue c T (β (φ k)) z x) atTop
      (𝓝 (hStarBdd x)) := fun x ↦ hh_unif.tendsto_at x
  have hh_lip : LipschitzWith L (⇑hStarBdd) :=
    (isClosed_lipschitzWith_bcf L).mem_of_tendsto hh_lim_bcf
      (Eventually.of_forall fun k ↦ hLip_m (φ₁ (φ₂ k)))
  have hh_z : hStarBdd z = 0 := by
    have hz := hh_pt z
    simp only [shiftedDiscountedValue_self] at hz
    exact tendsto_nhds_unique hz tendsto_const_nhds
  have hg_all : ∀ x : X,
      Tendsto (fun k ↦ (1 - β (φ k)) * optDiscountedValue c T (β (φ k)) x) atTop (𝓝 gStar) := by
    intro x
    have hident : ∀ k : ℕ, (1 - β (φ k)) * optDiscountedValue c T (β (φ k)) x =
        aSeq (φ₂ k) + (1 - β (φ k)) * shiftedDiscountedValue c T (β (φ k)) z x := fun k ↦ by
      simp only [aSeq, φ, shiftedDiscountedValue_apply]
      ring
    simp_rw [hident]
    have h1β0 : Tendsto (fun k ↦ 1 - β (φ k)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hβφ_lim
    have ha_lim : Tendsto (fun k ↦ aSeq (φ₂ k)) atTop (𝓝 gStar) := hφ₂_lim
    simpa only [zero_mul, add_zero] using ha_lim.add (h1β0.mul (hh_pt x))
  have hacoe : ∀ x : X,
      gStar + hStarBdd x = ⨅ u : U, (c (x, u) + ∫ y, hStarBdd y ∂(T (x, u))) := by
    intro x
    have hlhs : Tendsto
        (fun k ↦ (1 - β (φ k)) * optDiscountedValue c T (β (φ k)) z +
          shiftedDiscountedValue c T (β (φ k)) z x)
        atTop (𝓝 (gStar + hStarBdd x)) := (hg_all z).add (hh_pt x)
    have hrhs : Tendsto
        (fun k ↦ ⨅ u : U, (c (x, u) + β (φ k) *
          ∫ y, shiftedDiscountedValue c T (β (φ k)) z y ∂(T (x, u))))
        atTop (𝓝 (⨅ u : U, (c (x, u) + ∫ y, hStarBdd y ∂(T (x, u))))) :=
      tendsto_inf_vanish hreg.cost_bdd (fun k ↦ (hβ_mem (φ k)).1.le) hβφ_lim
        (fun k ↦ (hLip_m (φ₁ (φ₂ k))).continuous.measurable)
        hStarBdd.continuous.measurable (bdd_of_bcf hStarBdd) hh_unif x
    have heq_k : ∀ k : ℕ,
        (1 - β (φ k)) * optDiscountedValue c T (β (φ k)) z +
          shiftedDiscountedValue c T (β (φ k)) z x =
        ⨅ u : U, (c (x, u) + β (φ k) *
          ∫ y, shiftedDiscountedValue c T (β (φ k)) z y ∂(T (x, u))) := fun k ↦
      shifted_dcoe hreg (hβ_mem (φ k)).1.le (hβ_mem (φ k)).2 z x
    exact tendsto_nhds_unique hlhs (by simpa only [← heq_k] using hrhs)
  obtain ⟨γStar, hγStar_meas, hγStar_att⟩ := exists_measurable_argmin_of_compactSpace
    (F := fun p : X × U ↦ c p + ∫ y, hStarBdd y ∂(T p))
    (hreg.cost_continuous.add (hreg.kernel_weaklyContinuous hStarBdd))
  have hle_all : ∀ x u, gStar + hStarBdd x ≤ c (x, u) + ∫ y, hStarBdd y ∂(T (x, u)) := fun x u ↦ by
    rw [hacoe x]
    simpa only [bellmanOp_apply, one_mul] using
      bellmanOp_le T (β := 1) zero_le_one hreg.cost_bdd (bdd_of_bcf hStarBdd) x u
  have heq_γ : ∀ x, gStar + hStarBdd x = c (x, γStar x) + ∫ y, hStarBdd y ∂(T (x, γStar x)) :=
    fun x ↦ by rw [hacoe x, ← hγStar_att x]
  obtain ⟨havg_γ, hopt_avg⟩ := optAverageValue_eq_of_acoe T hreg.cost_continuous.measurable
    hreg.cost_bdd hStarBdd.continuous.measurable (bdd_of_bcf hStarBdd) hγStar_meas hle_all heq_γ
  refine ⟨φ, gStar, ⇑hStarBdd, γStar, hφ_mono, ?_, hStarBdd.continuous, hh_lip, hh_z, hg_all,
    hh_unif⟩
  exact ⟨hStarBdd.continuous.measurable, bdd_of_bcf hStarBdd, hγStar_meas, hacoe, heq_γ,
    hopt_avg, havg_γ⟩

/-- **Theorem 2.3 (part 2, Lipschitz bound)**: under `KernelJointWassersteinLipschitz T Ltilde`
(Assumption 2.1(c)), for any bounded `L`-Lipschitz function `h : X → ℝ`, `vanishIntegral T h` is
`(L * Ltilde)`-Lipschitz with respect to the $\ell_1$ product metric on `X × U`. -/
theorem vanishIntegral_lipschitz {X U : Type*} [PseudoMetricSpace X] [PseudoMetricSpace U]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace U]
    {T : Kernel (X × U) X} [IsMarkovKernel T] {L Ltilde : ℝ≥0}
    (hJ : KernelJointWassersteinLipschitz T Ltilde) {h : X → ℝ}
    (hh_lip : LipschitzWith L h) (hh_bdd : ∃ M : ℝ, ∀ y, |h y| ≤ M)
    (x y : X) (u u' : U) :
    |vanishIntegral T h (x, u) - vanishIntegral T h (y, u')| ≤
      (L : ℝ) * (Ltilde : ℝ) * (dist x y + dist u u') := by
  rw [vanishIntegral_apply, vanishIntegral_apply]
  have hW : TauCeti.wassersteinEDist 1 (T (x, u)) (T (y, u')) ≤
      ENNReal.ofReal ((Ltilde : ℝ) * (dist x y + dist u u')) := by
    refine ((kernelJointWassersteinLipschitz_iff T Ltilde).1 hJ x y u u').trans_eq ?_
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Ltilde.coe_nonneg]
  have hbound := abs_integral_sub_le_of_lipschitz_wasserstein hh_lip
    (integrable_of_bdd_meas hh_lip.continuous.measurable hh_bdd)
    (integrable_of_bdd_meas hh_lip.continuous.measurable hh_bdd)
    (mul_nonneg Ltilde.coe_nonneg (add_nonneg dist_nonneg dist_nonneg)) hW
  linarith

/-- **Theorem 2.3 (part 2, uniform convergence)**: if `hSeq k → hStar` uniformly on `X` with
measurable functions and `hStar` bounded, then `vanishIntegral T (hSeq k) → vanishIntegral T hStar`
uniformly on `X × U`. -/
theorem vanishIntegral_tendstoUniformly {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (T : Kernel (X × U) X) [IsMarkovKernel T]
    {hSeq : ℕ → X → ℝ} {hStar : X → ℝ}
    (hhSeq_meas : ∀ k, Measurable (hSeq k)) (hhStar_meas : Measurable hStar)
    (hhStar_bdd : ∃ M : ℝ, ∀ y, |hStar y| ≤ M)
    (hUnif : TendstoUniformly hSeq hStar atTop) :
    TendstoUniformly (fun k ↦ vanishIntegral T (hSeq k)) (vanishIntegral T hStar) atTop := by
  obtain ⟨Mh, hMh⟩ := hhStar_bdd
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 hUnif (min (ε / 2) 1)
      (lt_min (half_pos hε) zero_lt_one)] with k hk p
  have hdiff_le : ∀ y, |hSeq k y - hStar y| ≤ min (ε / 2) 1 := fun y ↦ by
    have hy := hk y
    rw [Real.dist_eq, abs_sub_comm] at hy
    exact hy.le
  have hk_bdd : ∃ M : ℝ, ∀ y, |hSeq k y| ≤ M := ⟨Mh + 1, fun y ↦ by
    linarith [abs_sub_abs_le_abs_sub (hSeq k y) (hStar y), hMh y,
      (hdiff_le y).trans (min_le_right _ _)]⟩
  rw [Real.dist_eq, vanishIntegral_apply, vanishIntegral_apply,
    ← integral_sub (integrable_of_bdd_meas hhStar_meas ⟨Mh, hMh⟩)
      (integrable_of_bdd_meas (hhSeq_meas k) hk_bdd)]
  have hle : |∫ y, (hStar y - hSeq k y) ∂(T p)| ≤ ε / 2 :=
    abs_integral_prob_le (half_pos hε).le fun y ↦ by
      rw [abs_sub_comm]
      exact (hdiff_le y).trans (min_le_left _ _)
  linarith

/-- **Theorem 2.3 (part 2, combined)**: under `KernelJointWassersteinLipschitz T Ltilde`, a
uniformly convergent sequence `hSeq k → hStar` of bounded `L`-Lipschitz functions induces
`(L * Ltilde)`-Lipschitz kernel integrals `vanishIntegral T (hSeq k)` and `vanishIntegral T hStar`
on `X × U` (in the $\ell_1$ product metric) converging uniformly (hence pointwise) on `X × U`. -/
theorem vanishIntegral_lipschitz_and_tendsto {X U : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace U] [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace U]
    {T : Kernel (X × U) X} [IsMarkovKernel T] {L Ltilde : ℝ≥0}
    (hJ : KernelJointWassersteinLipschitz T Ltilde)
    {hSeq : ℕ → X → ℝ} {hStar : X → ℝ}
    (hhSeq_lip : ∀ k, LipschitzWith L (hSeq k))
    (hhSeq_bdd : ∀ k, ∃ M : ℝ, ∀ y, |hSeq k y| ≤ M)
    (hhStar_lip : LipschitzWith L hStar)
    (hhStar_bdd : ∃ M : ℝ, ∀ y, |hStar y| ≤ M)
    (hUnif : TendstoUniformly hSeq hStar atTop) :
    (∀ k x y u u',
      |vanishIntegral T (hSeq k) (x, u) - vanishIntegral T (hSeq k) (y, u')| ≤
        (L : ℝ) * (Ltilde : ℝ) * (dist x y + dist u u')) ∧
    (∀ x y u u',
      |vanishIntegral T hStar (x, u) - vanishIntegral T hStar (y, u')| ≤
        (L : ℝ) * (Ltilde : ℝ) * (dist x y + dist u u')) ∧
    TendstoUniformly (fun k ↦ vanishIntegral T (hSeq k)) (vanishIntegral T hStar) atTop ∧
    (∀ p : X × U,
      Tendsto (fun k ↦ vanishIntegral T (hSeq k) p) atTop (𝓝 (vanishIntegral T hStar p))) := by
  have hunifI := vanishIntegral_tendstoUniformly T (fun k ↦ (hhSeq_lip k).continuous.measurable)
    hhStar_lip.continuous.measurable hhStar_bdd hUnif
  exact ⟨fun k ↦ vanishIntegral_lipschitz hJ (hhSeq_lip k) (hhSeq_bdd k),
    vanishIntegral_lipschitz hJ hhStar_lip hhStar_bdd,
    hunifI, fun p ↦ hunifI.tendsto_at p⟩

private lemma defaultBeta_strictMono :
    StrictMono (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) := by
  intro m n hmn
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hlt : (m : ℝ) + 2 < (n : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hmn 2
  have hinv : ((n : ℝ) + 2)⁻¹ < ((m : ℝ) + 2)⁻¹ := (inv_lt_inv₀ (hm.trans hlt) hm).2 hlt
  linarith

private lemma defaultBeta_mem (n : ℕ) :
    0 < 1 - ((n : ℝ) + 2)⁻¹ ∧ 1 - ((n : ℝ) + 2)⁻¹ < 1 := by
  have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.2 hpos
  have hinv_le : ((n : ℝ) + 2)⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ hpos (by norm_num)).2 hn
  exact ⟨by linarith, by linarith⟩

private lemma defaultBeta_tendsto :
    Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
  have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hadd
  simpa only [sub_zero] using tendsto_const_nhds.sub hinv

/-- **Theorem 2.3 (`\label{thrm:vanish_main}`, parts 1 and 2 without Assumption 2.1(c))**:
under `BasicRegularity c T` and `EquicontinuousAssump c T L` on a compact metric state space `X`
and compact Polish action space `U`, for any anchor `z : X`, there exist a canonical triplet
`(gStar, hStar, γStar)` with `hStar` continuous, `L`-Lipschitz, and `hStar z = 0`, together with a
strictly increasing sequence `β : ℕ → ℝ` in `(0, 1)` converging to `1`, such that
`(1 - β k) * J^*_{β k}(x) → gStar` for all `x` and `shiftedDiscountedValue c T (β k) z → hStar`
uniformly on `X`. -/
theorem thrm_vanish_main {X U : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U]
    [Nonempty U] [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {L : ℝ≥0}
    (hreg : BasicRegularity c T) (heq : EquicontinuousAssump c T L) (z : X) :
    ∃ (β : ℕ → ℝ) (gStar : ℝ) (hStar : X → ℝ) (γStar : X → U),
      StrictMono β ∧
      (∀ k, 0 < β k ∧ β k < 1) ∧
      Tendsto β atTop (𝓝 1) ∧
      IsCanonicalTriplet c T gStar hStar γStar ∧
      Continuous hStar ∧
      LipschitzWith L hStar ∧
      hStar z = 0 ∧
      (∀ x : X,
        Tendsto (fun k ↦ (1 - β k) * optDiscountedValue c T (β k) x) atTop (𝓝 gStar)) ∧
      TendstoUniformly (fun k ↦ shiftedDiscountedValue c T (β k) z) hStar atTop := by
  obtain ⟨φ, gStar, hStar, γStar, hφ_mono, htrip, hcont, hlip, hz, hg_lim, hh_unif⟩ :=
    vanishing_discount_subseq hreg heq z defaultBeta_mem defaultBeta_tendsto
  exact ⟨fun k ↦ 1 - ((φ k : ℝ) + 2)⁻¹, gStar, hStar, γStar,
    defaultBeta_strictMono.comp hφ_mono, fun k ↦ defaultBeta_mem (φ k),
    defaultBeta_tendsto.comp hφ_mono.tendsto_atTop, htrip, hcont, hlip, hz, hg_lim, hh_unif⟩

/-- **Theorem 2.3 (`\label{thrm:vanish_main}`, full statement including Assumption 2.1(c))**:
under `BasicRegularity c T`, `EquicontinuousAssump c T L`, and
`KernelJointWassersteinLipschitz T Ltilde`, for any anchor `z : X`, there exist a strictly
increasing sequence `β : ℕ → ℝ` in `(0, 1)` converging to `1` and a canonical triplet
`(gStar, hStar, γStar)` satisfying both the vanishing-discount convergence conclusions and the
`(L * Ltilde)`-Lipschitz regularity and uniform/pointwise convergence of `vanishIntegral T` along
`shiftedDiscountedValue c T (β k) z` and `hStar`. -/
theorem thrm_vanish_main_joint {X U : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace U] [PolishSpace U] [CompactSpace U]
    [Nonempty U] [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {L Ltilde : ℝ≥0}
    (hreg : BasicRegularity c T) (heq : EquicontinuousAssump c T L)
    (hJ : KernelJointWassersteinLipschitz T Ltilde) (z : X) :
    ∃ (β : ℕ → ℝ) (gStar : ℝ) (hStar : X → ℝ) (γStar : X → U),
      StrictMono β ∧
      (∀ k, 0 < β k ∧ β k < 1) ∧
      Tendsto β atTop (𝓝 1) ∧
      IsCanonicalTriplet c T gStar hStar γStar ∧
      Continuous hStar ∧
      LipschitzWith L hStar ∧
      hStar z = 0 ∧
      (∀ x : X,
        Tendsto (fun k ↦ (1 - β k) * optDiscountedValue c T (β k) x) atTop (𝓝 gStar)) ∧
      TendstoUniformly (fun k ↦ shiftedDiscountedValue c T (β k) z) hStar atTop ∧
      (∀ k x y u u',
        |vanishIntegral T (shiftedDiscountedValue c T (β k) z) (x, u) -
          vanishIntegral T (shiftedDiscountedValue c T (β k) z) (y, u')| ≤
          (L : ℝ) * (Ltilde : ℝ) * (dist x y + dist u u')) ∧
      (∀ x y u u',
        |vanishIntegral T hStar (x, u) - vanishIntegral T hStar (y, u')| ≤
          (L : ℝ) * (Ltilde : ℝ) * (dist x y + dist u u')) ∧
      TendstoUniformly (fun k ↦ vanishIntegral T (shiftedDiscountedValue c T (β k) z))
        (vanishIntegral T hStar) atTop ∧
      (∀ p : X × U,
        Tendsto (fun k ↦ vanishIntegral T (shiftedDiscountedValue c T (β k) z) p)
          atTop (𝓝 (vanishIntegral T hStar p))) := by
  obtain ⟨βStar, -, hβStar1, hLip_tail⟩ := heq.exists_betaStar
  obtain ⟨β₀, gStar, hStar, γStar, hβ₀_mono, hβ₀_mem, hβ₀_lim, htrip, hcont, hlip, hz,
    hg_lim, hh_unif⟩ := thrm_vanish_main hreg heq z
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_order.1 hβ₀_lim).1 βStar hβStar1)
  let shift : ℕ → ℕ := fun k ↦ N₀ + k
  have hshift_mono : StrictMono shift := fun _ _ hab ↦ Nat.add_lt_add_left hab N₀
  let β : ℕ → ℝ := fun k ↦ β₀ (shift k)
  have hβ_ge : ∀ k, βStar ≤ β k := fun k ↦ (hN₀ (N₀ + k) (Nat.le_add_right N₀ k)).le
  have hhSeq_lip : ∀ k, LipschitzWith L (shiftedDiscountedValue c T (β k) z) := fun k ↦ by
    have hL := hLip_tail (β k) (hβ_ge k) (hβ₀_mem (shift k)).2
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa only [shiftedDiscountedValue_apply, Real.dist_eq, sub_sub_sub_cancel_right] using
      hL.dist_le_mul x y
  have hhSeq_bdd : ∀ k, ∃ M : ℝ, ∀ y, |shiftedDiscountedValue c T (β k) z y| ≤ M := fun k ↦ by
    refine ⟨(L : ℝ) * Metric.diam (Set.univ : Set X), fun y ↦ ?_⟩
    have h1 := (hhSeq_lip k).dist_le_mul y z
    rw [shiftedDiscountedValue_self, Real.dist_eq, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ y) (mem_univ z)) L.coe_nonneg)
  have hh_unif' : TendstoUniformly (fun k ↦ shiftedDiscountedValue c T (β k) z) hStar atTop :=
    fun u hu ↦ hshift_mono.tendsto_atTop.eventually (hh_unif u hu)
  obtain ⟨hI_lip_k, hI_lip_inf, hI_unif, hI_pt⟩ :=
    vanishIntegral_lipschitz_and_tendsto hJ hhSeq_lip hhSeq_bdd hlip htrip.h_bdd hh_unif'
  exact ⟨β, gStar, hStar, γStar, hβ₀_mono.comp hshift_mono, fun k ↦ hβ₀_mem (shift k),
    hβ₀_lim.comp hshift_mono.tendsto_atTop, htrip, hcont, hlip, hz,
    fun x ↦ (hg_lim x).comp hshift_mono.tendsto_atTop, hh_unif',
    hI_lip_k, hI_lip_inf, hI_unif, hI_pt⟩

/-- **Joint vanishing-discount subsequence for two MDPs** (used in Theorems 2.5 and 2.8 via
Theorem 2.3 and Remark 2.5): given two MDPs `(c, T)` and `(cHat, S)` on a compact metric space `X`
and compact Polish action space `U` satisfying `BasicRegularity` and `EquicontinuousAssump`, there
exist a single strictly increasing sequence `β : ℕ → ℝ` in `(0, 1)` with `β k → 1` and canonical
triplets `(g₁, h₁, γ₁)` for `(c, T)` and `(g₂, h₂, γ₂)` for `(cHat, S)` along the same sequence
`β`. -/
theorem exists_common_vanishing_discount_subseq {X U : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U]
    [Nonempty U] [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {L₁ L₂ : ℝ≥0}
    (hreg₁ : BasicRegularity c T) (hreg₂ : BasicRegularity cHat S)
    (heq₁ : EquicontinuousAssump c T L₁) (heq₂ : EquicontinuousAssump cHat S L₂)
    (z : X) :
    ∃ (β : ℕ → ℝ) (g₁ : ℝ) (h₁ : X → ℝ) (γ₁ : X → U) (g₂ : ℝ) (h₂ : X → ℝ) (γ₂ : X → U),
      StrictMono β ∧
      (∀ k, 0 < β k ∧ β k < 1) ∧
      Tendsto β atTop (𝓝 1) ∧
      IsCanonicalTriplet c T g₁ h₁ γ₁ ∧
      Continuous h₁ ∧ LipschitzWith L₁ h₁ ∧ h₁ z = 0 ∧
      (∀ x : X,
        Tendsto (fun k ↦ (1 - β k) * optDiscountedValue c T (β k) x) atTop (𝓝 g₁)) ∧
      TendstoUniformly (fun k ↦ shiftedDiscountedValue c T (β k) z) h₁ atTop ∧
      IsCanonicalTriplet cHat S g₂ h₂ γ₂ ∧
      Continuous h₂ ∧ LipschitzWith L₂ h₂ ∧ h₂ z = 0 ∧
      (∀ x : X,
        Tendsto (fun k ↦ (1 - β k) * optDiscountedValue cHat S (β k) x) atTop (𝓝 g₂)) ∧
      TendstoUniformly (fun k ↦ shiftedDiscountedValue cHat S (β k) z) h₂ atTop := by
  obtain ⟨β₁, g₁, h₁, γ₁, hβ₁_mono, hβ₁_mem, hβ₁_lim, htrip₁, hcont₁, hlip₁, hz₁,
    hg₁_lim, hh₁_unif⟩ := thrm_vanish_main hreg₁ heq₁ z
  obtain ⟨φ, g₂, h₂, γ₂, hφ_mono, htrip₂, hcont₂, hlip₂, hz₂, hg₂_lim, hh₂_unif⟩ :=
    vanishing_discount_subseq hreg₂ heq₂ z hβ₁_mem hβ₁_lim
  exact ⟨fun k ↦ β₁ (φ k), g₁, h₁, γ₁, g₂, h₂, γ₂,
    hβ₁_mono.comp hφ_mono, fun k ↦ hβ₁_mem (φ k), hβ₁_lim.comp hφ_mono.tendsto_atTop,
    htrip₁, hcont₁, hlip₁, hz₁, fun x ↦ (hg₁_lim x).comp hφ_mono.tendsto_atTop,
    fun u hu ↦ hφ_mono.tendsto_atTop.eventually (hh₁_unif u hu),
    htrip₂, hcont₂, hlip₂, hz₂, hg₂_lim, hh₂_unif⟩

end VanishingDiscountMain

end Papers.arxiv_2410_14116
