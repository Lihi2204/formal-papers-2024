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
public import Papers.arxiv_2403_01540.QHetFedProbability
public import Papers.arxiv_2403_01540.SystemAndAlgorithms

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2403_01540.ProbabilityTools

/-!
# Trajectory `L^2` Measurability and Integrability for `QHetFed`

Establishes strong measurability and `L^2` integrability (`MemLp 2`) for the `QHetFed` intra-set
trajectory `qhetFedIntraTraj`, local `γ`-step SGD trajectory `qhetFedLocalTraj`, and one-round
update `qhetFedRoundAt` on their canonical product probability spaces.

## Main Results

* `Papers.arxiv_2403_01540.memLp_qhetFedIntraTraj`:
  intra-set trajectory `qhetFedIntraTraj` is strongly measurable and `MemLp 2` on the canonical
  intra-set product space.
* `Papers.arxiv_2403_01540.memLp_qhetFedLocalTraj`:
  local `γ`-step trajectory `qhetFedLocalTraj` is strongly measurable and `MemLp 2` on
  `Fin γ → Ωξ`.
* `Papers.arxiv_2403_01540.memLp_qhetFedLocalTraj_comp`:
  joint measurability and quadratic second-moment bound for `qhetFedLocalTraj` composed with an
  `L^2` starting state `WStart`.
* `Papers.arxiv_2403_01540.memLp_qhetFedRoundAt`:
  one-round `QHetFed` update `qhetFedRoundAt` is strongly measurable and `MemLp 2` on
  `qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_01540

section TrajectoryL2

private lemma pi_norm_sq_le_sum {C : ℕ} {E : Type*} [NormedAddCommGroup E]
    (v : Fin C → E) :
    ‖v‖ ^ 2 ≤ ∑ l : Fin C, ‖v l‖ ^ 2 := by
  rcases eq_or_ne C 0 with rfl | hC_ne
  · simp [Subsingleton.elim v 0]
  · have hC_pos : 0 < C := Nat.pos_of_ne_zero hC_ne
    have hnorm_eq : ‖v‖ =
        ((Finset.univ.sup (fun l : Fin C ↦ ‖v l‖₊) : ℝ≥0) : ℝ) :=
      Pi.norm_def v
    obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
      ⟨⟨0, hC_pos⟩, Finset.mem_univ _⟩ (fun l : Fin C ↦ ‖v l‖₊)
    have hsup_eq : Finset.univ.sup (fun l : Fin C ↦ ‖v l‖₊) = ‖v l₀‖₊ := by
      rw [← Finset.sup'_eq_sup ⟨⟨0, hC_pos⟩, Finset.mem_univ _⟩]
      exact hl₀
    rw [hnorm_eq, hsup_eq, coe_nnNorm]
    exact Finset.single_le_sum (fun l _ ↦ sq_nonneg (‖v l‖)) (Finset.mem_univ l₀)

private lemma norm_lip_sq_le {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {L : ℝ} (hg : ∀ w₁ w₂, ‖g w₁ - g w₂‖ ≤ L * ‖w₁ - w₂‖) (w : E) :
    ‖g w‖ ^ 2 ≤ 2 * ‖g 0‖ ^ 2 + 2 * L ^ 2 * ‖w‖ ^ 2 := by
  have h1 : ‖g w‖ ≤ ‖g 0‖ + ‖g w - g 0‖ := by simpa using norm_add_le (g 0) (g w - g 0)
  have h2 : ‖g w - g 0‖ ≤ L * ‖w‖ := by simpa using hg w 0
  have h3 : ‖g w‖ ≤ ‖g 0‖ + L * ‖w‖ := h1.trans (add_le_add le_rfl h2)
  have h4 : ‖g w‖ ^ 2 ≤ (‖g 0‖ + L * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  nlinarith [sq_nonneg (‖g 0‖ - L * ‖w‖)]

private lemma measurePreserving_dirac_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : Ω ↦ ((), z)) μ ((Measure.dirac ()).prod μ) := by
  have hm : Measurable (fun z : Ω ↦ ((), z)) := measurable_const.prodMk measurable_id
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply hs, lintegral_dirac]

/-- Coordinate evaluation `(l, n)` on `(∀ l' : Fin C, Fin (N l') → Ω)` is measure-preserving. -/
theorem measurePreserving_clusterDevEval {C : ℕ} (N : Fin C → ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (P : ∀ l : Fin C, Fin (N l) → Measure Ω)
    [∀ l n, IsProbabilityMeasure (P l n)] (l : Fin C) (n : Fin (N l)) :
    MeasurePreserving (fun u : ∀ l' : Fin C, Fin (N l') → Ω ↦ u l n)
      (Measure.pi fun l' ↦ Measure.pi fun n' ↦ P l' n') (P l n) :=
  (measurePreserving_eval (fun n' ↦ P l n') n).comp
    (measurePreserving_eval (fun l' ↦ Measure.pi fun n' ↦ P l' n') l)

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

private lemma memLp_prod_pi {Ω₀ Ω ι E : Type*} [Fintype ι]
    {mΩ₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
    {P₀ : Measure Ω₀} {P : ι → Measure Ω}
    [IsProbabilityMeasure P₀] [∀ i, IsProbabilityMeasure (P i)]
    [NormedAddCommGroup E]
    (i : ι) {f : Ω₀ × Ω → E}
    (hf_meas : StronglyMeasurable f) (hf_L2 : MemLp f 2 (P₀.prod (P i))) :
    StronglyMeasurable (fun z : Ω₀ × (ι → Ω) ↦ f (z.1, z.2 i)) ∧
    MemLp (fun z : Ω₀ × (ι → Ω) ↦ f (z.1, z.2 i)) 2 (P₀.prod (Measure.pi P)) := by
  have hmp := (MeasurePreserving.id P₀).prod (measurePreserving_eval P i)
  exact ⟨hf_meas.comp_measurable hmp.measurable, hf_L2.comp_measurePreserving hmp⟩

/-- Intra-set trajectory `qhetFedIntraTraj` depends only on steps strictly prior to `k`. -/
theorem qhetFedIntraTraj_indep {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    (sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k ≤ τ) (ω₁ ω₂ : Fin τ → IntraStepSpace C N Ωξ ΩQ₁)
    (hprev : ∀ i : Fin τ, i.1 < k → ω₁ i = ω₂ i) :
    (fun l : Fin C ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
      (fun l n i ↦ (ω₁ i).1 l n) (fun l n i ↦ (ω₁ i).2 l n) l k hk) =
    fun l : Fin C ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
      (fun l n i ↦ (ω₂ i).1 l n) (fun l n i ↦ (ω₂ i).2 l n) l k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext l
    have h1 := ih (Nat.le_of_succ_le hk) fun i hi ↦ hprev i (Nat.lt_succ_of_lt hi)
    have hl := congrFun h1 l
    have hωk : ω₁ ⟨k, hk⟩ = ω₂ ⟨k, hk⟩ := hprev ⟨k, hk⟩ (Nat.lt_succ_self k)
    rw [qhetFedIntraTraj_succ, qhetFedIntraTraj_succ, hl, hωk]

private lemma integral_intraStep_dev_sq {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (wVec : Fin C → EuclideanSpace ℝ (Fin d)) (l : Fin C) (n : Fin (N l)) :
    ∫ step : IntraStepSpace C N Ωξ ΩQ₁,
      ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2 ∂(intraStepMeasure N Pξ PQ₁) ≤
    (1 + q₁) * (2 * ‖g l n 0‖ ^ 2 + varBound) +
      ((1 + q₁) * (2 * L ^ 2)) * ‖wVec‖ ^ 2 := by
  have hmp : MeasurePreserving
      (fun step : IntraStepSpace C N Ωξ ΩQ₁ ↦ (step.1 l n, step.2 l n))
      (intraStepMeasure N Pξ PQ₁) ((Pξ l n).prod PQ₁) :=
    (measurePreserving_clusterDevEval N Pξ l n).prod
      (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n)
  have h1 := (memLp_quantized_stochGrad_comp (P₀ := Measure.dirac ()) hQ₁ (hsg l n)
    (hg_lip l n) stronglyMeasurable_const (memLp_const (wVec l))).2
  have h2 : MemLp (fun z : Ωξ × ΩQ₁ ↦ Q₁ (sg l n (wVec l) z.1) z.2) 2 ((Pξ l n).prod PQ₁) :=
    h1.comp_measurePreserving (measurePreserving_dirac_prod ((Pξ l n).prod PQ₁))
  have hsq_int : Integrable
      (fun z : Ωξ × ΩQ₁ ↦ ‖Q₁ (sg l n (wVec l) z.1) z.2‖ ^ 2) ((Pξ l n).prod PQ₁) :=
    h2.integrable_norm_pow (by norm_num)
  have heq_map :
      ∫ step : IntraStepSpace C N Ωξ ΩQ₁,
        ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2 ∂(intraStepMeasure N Pξ PQ₁) =
      ∫ z : Ωξ × ΩQ₁, ‖Q₁ (sg l n (wVec l) z.1) z.2‖ ^ 2 ∂((Pξ l n).prod PQ₁) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (hmp.map_eq ▸ hsq_int.aestronglyMeasurable)]
  rw [heq_map, integral_prod _ hsq_int]
  have hint_R : Integrable (fun ξ : Ωξ ↦ (1 + q₁) * ‖sg l n (wVec l) ξ‖ ^ 2) (Pξ l n) :=
    ((memLp_and_sq_norm_stochGrad (hsg l n) (wVec l)).1.integrable_norm_pow
      (by norm_num)).const_mul _
  have hbound_wVec : ‖wVec l‖ ^ 2 ≤ ‖wVec‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm wVec l) 2
  have h1q : 0 ≤ 1 + q₁ := by positivity [hQ₁.1]
  have hgw := norm_lip_sq_le (hg_lip l n) (wVec l)
  calc ∫ ξ : Ωξ, ∫ u : ΩQ₁, ‖Q₁ (sg l n (wVec l) ξ) u‖ ^ 2 ∂PQ₁ ∂(Pξ l n)
      ≤ ∫ ξ : Ωξ, (1 + q₁) * ‖sg l n (wVec l) ξ‖ ^ 2 ∂(Pξ l n) :=
        integral_mono hsq_int.integral_prod_left hint_R
          fun ξ ↦ (memLp_and_sq_norm_quantizer hQ₁ (sg l n (wVec l) ξ)).2
    _ = (1 + q₁) * ∫ ξ : Ωξ, ‖sg l n (wVec l) ξ‖ ^ 2 ∂(Pξ l n) := integral_const_mul _ _
    _ ≤ (1 + q₁) * (‖g l n (wVec l)‖ ^ 2 + varBound) :=
        mul_le_mul_of_nonneg_left
          (memLp_and_sq_norm_stochGrad (hsg l n) (wVec l)).2 h1q
    _ ≤ (1 + q₁) * (2 * ‖g l n 0‖ ^ 2 + 2 * L ^ 2 * ‖wVec l‖ ^ 2 + varBound) := by
        gcongr
    _ ≤ (1 + q₁) * (2 * ‖g l n 0‖ ^ 2 + 2 * L ^ 2 * ‖wVec‖ ^ 2 + varBound) := by
        gcongr
    _ = (1 + q₁) * (2 * ‖g l n 0‖ ^ 2 + varBound) +
          ((1 + q₁) * (2 * L ^ 2)) * ‖wVec‖ ^ 2 := by ring

/-- Intra-set trajectory `qhetFedIntraTraj` is strongly measurable and `MemLp 2` on
`Fin τ → IntraStepSpace C N Ωξ ΩQ₁` for every step `k ≤ τ`. -/
theorem memLp_qhetFedIntraTraj {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (τ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ k (hk : k ≤ τ),
      StronglyMeasurable (fun ω : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
        fun l : Fin C ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
          (fun l n i ↦ (ω i).1 l n) (fun l n i ↦ (ω i).2 l n) l k hk) ∧
      MemLp (fun ω : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
        fun l : Fin C ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
          (fun l n i ↦ (ω i).1 l n) (fun l n i ↦ (ω i).2 l n) l k hk) 2
        (Measure.pi fun _ ↦ intraStepMeasure N Pξ PQ₁) := by
  cases τ with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    exact ⟨stronglyMeasurable_const (b := fun _ : Fin C ↦ w₀),
      memLp_const (fun _ : Fin C ↦ w₀)⟩
  | succ m =>
    intro k hk
    induction k with
    | zero =>
      have hconst : (fun (_ω : Fin (m + 1) → IntraStepSpace C N Ωξ ΩQ₁) (l : Fin C) ↦
          qhetFedIntraTraj sg Q₁ μ (m + 1) w₀
            (fun l n i ↦ (_ω i).1 l n) (fun l n i ↦ (_ω i).2 l n) l 0 hk) =
          fun _ _ ↦ w₀ := rfl
      rw [hconst]
      exact ⟨stronglyMeasurable_const, memLp_const (fun _ : Fin C ↦ w₀)⟩
    | succ k ih =>
      obtain ⟨ih_meas, ih_L2⟩ := ih (Nat.le_of_succ_le hk)
      let kFin : Fin (m + 1) := ⟨k, hk⟩
      let K : (Fin C → EuclideanSpace ℝ (Fin d)) → IntraStepSpace C N Ωξ ΩQ₁ →
          (Fin C → EuclideanSpace ℝ (Fin d)) :=
        fun wVec step l ↦
          wVec l - μ • (N l : ℝ)⁻¹ •
            ∑ n : Fin (N l), Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)
      have hK_meas : StronglyMeasurable (Function.uncurry K) := by
        rw [stronglyMeasurable_iff_measurable]
        refine Measurable.of_eval fun l ↦ ?_
        have hsub1 : Measurable (fun p : (Fin C → EuclideanSpace ℝ (Fin d)) ×
            IntraStepSpace C N Ωξ ΩQ₁ ↦ p.1 l) :=
          (measurable_pi_apply l).comp measurable_fst
        have hsum : StronglyMeasurable (fun p : (Fin C → EuclideanSpace ℝ (Fin d)) ×
            IntraStepSpace C N Ωξ ΩQ₁ ↦
            ∑ n : Fin (N l), Q₁ (sg l n (p.1 l) (p.2.1 l n)) (p.2.2 l n)) := by
          refine Finset.stronglyMeasurable_fun_sum Finset.univ fun n _ ↦ ?_
          have hsg_eval : StronglyMeasurable (fun p : (Fin C → EuclideanSpace ℝ (Fin d)) ×
              IntraStepSpace C N Ωξ ΩQ₁ ↦ sg l n (p.1 l) (p.2.1 l n)) :=
            (hsg l n).2.1.comp_measurable
              (hsub1.prodMk
                ((measurable_pi_apply n).comp
                  ((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd))))
          have hu_eval : Measurable (fun p : (Fin C → EuclideanSpace ℝ (Fin d)) ×
              IntraStepSpace C N Ωξ ΩQ₁ ↦ p.2.2 l n) :=
            (measurable_pi_apply n).comp
              ((measurable_pi_apply l).comp (measurable_snd.comp measurable_snd))
          exact hQ₁.2.1.comp_measurable (hsg_eval.measurable.prodMk hu_eval)
        exact (hsub1.stronglyMeasurable.sub
          ((hsum.const_smul (N l : ℝ)⁻¹).const_smul μ)).measurable
      have hproj_step : ∀ l n, MeasurePreserving
          (fun step : IntraStepSpace C N Ωξ ΩQ₁ ↦ (step.1 l n, step.2 l n))
          (intraStepMeasure N Pξ PQ₁) ((Pξ l n).prod PQ₁) := fun l n ↦
        (measurePreserving_clusterDevEval N Pξ l n).prod
          (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n)
      have hK_dev_L2 : ∀ (wVec : Fin C → EuclideanSpace ℝ (Fin d)) (l : Fin C) (n : Fin (N l)),
          MemLp (fun step : IntraStepSpace C N Ωξ ΩQ₁ ↦
            Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)) 2 (intraStepMeasure N Pξ PQ₁) := by
        intro wVec l n
        have hcomp := (memLp_quantized_stochGrad_comp (P₀ := Measure.dirac ()) hQ₁ (hsg l n)
          (hg_lip l n) stronglyMeasurable_const (memLp_const (wVec l))).2
        have h1 : MemLp (fun z : Ωξ × ΩQ₁ ↦ Q₁ (sg l n (wVec l) z.1) z.2) 2
            ((Pξ l n).prod PQ₁) :=
          hcomp.comp_measurePreserving (measurePreserving_dirac_prod ((Pξ l n).prod PQ₁))
        exact h1.comp_measurePreserving (hproj_step l n)
      have hK_L2 : ∀ wVec : Fin C → EuclideanSpace ℝ (Fin d),
          MemLp (K wVec) 2 (intraStepMeasure N Pξ PQ₁) := by
        intro wVec
        have hmeas_wVec : StronglyMeasurable (K wVec) :=
          hK_meas.comp_measurable (measurable_const.prodMk measurable_id)
        refine (memLp_two_iff_integrable_sq_norm hmeas_wVec.aestronglyMeasurable).mpr ?_
        have hL2_each : ∀ l : Fin C, MemLp (fun step ↦ K wVec step l) 2
            (intraStepMeasure N Pξ PQ₁) := fun l ↦
          (memLp_const (wVec l)).sub
            (((memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦ hK_dev_L2 wVec l n).const_smul
              (N l : ℝ)⁻¹).const_smul μ)
        have hdom : Integrable (fun step ↦ ∑ l : Fin C, ‖K wVec step l‖ ^ 2)
            (intraStepMeasure N Pξ PQ₁) :=
          integrable_finsetSum Finset.univ fun l _ ↦ (hL2_each l).integrable_norm_pow (by norm_num)
        refine hdom.mono' ((continuous_norm.pow 2).comp_aestronglyMeasurable
          hmeas_wVec.aestronglyMeasurable) (Eventually.of_forall fun step ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pi_norm_sq_le_sum (K wVec step)
      let A0 : ℝ := ∑ l : Fin C, ∑ n : Fin (N l),
        (1 + q₁) * (2 * ‖g l n 0‖ ^ 2 + varBound)
      let B0 : ℝ := ∑ l : Fin C, ∑ _n : Fin (N l), (1 + q₁) * (2 * L ^ 2)
      have hK_bound : ∀ wVec : Fin C → EuclideanSpace ℝ (Fin d),
          ∫ step, ‖K wVec step‖ ^ 2 ∂(intraStepMeasure N Pξ PQ₁) ≤
            2 * μ ^ 2 * A0 + (2 * (C : ℝ) + 2 * μ ^ 2 * B0) * ‖wVec‖ ^ 2 := by
        intro wVec
        have hint_lhs : Integrable (fun step ↦ ‖K wVec step‖ ^ 2) (intraStepMeasure N Pξ PQ₁) :=
          (hK_L2 wVec).integrable_norm_pow (by norm_num)
        have hint_dev : ∀ l n, Integrable (fun step : IntraStepSpace C N Ωξ ΩQ₁ ↦
            ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2)
            (intraStepMeasure N Pξ PQ₁) :=
          fun l n ↦ (hK_dev_L2 wVec l n).integrable_norm_pow (by norm_num)
        have hint_rhs : Integrable (fun step : IntraStepSpace C N Ωξ ΩQ₁ ↦
            2 * (C : ℝ) * ‖wVec‖ ^ 2 + 2 * μ ^ 2 * ∑ l : Fin C, ∑ n : Fin (N l),
              ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2)
            (intraStepMeasure N Pξ PQ₁) :=
          (integrable_const _).add ((integrable_finsetSum Finset.univ fun l _ ↦
            integrable_finsetSum Finset.univ fun n _ ↦ hint_dev l n).const_mul _)
        have hpt_le : ∀ step : IntraStepSpace C N Ωξ ΩQ₁,
            ‖K wVec step‖ ^ 2 ≤
            2 * (C : ℝ) * ‖wVec‖ ^ 2 + 2 * μ ^ 2 * ∑ l : Fin C, ∑ n : Fin (N l),
              ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2 := by
          intro step
          have heach_l : ∀ l : Fin C, ‖K wVec step l‖ ^ 2 ≤
              2 * ‖wVec l‖ ^ 2 + 2 * μ ^ 2 * ∑ n : Fin (N l),
                ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2 := by
            intro l
            have hsub : K wVec step l =
                wVec l + (-(μ • (N l : ℝ)⁻¹ •
                  ∑ n : Fin (N l), Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n))) := by
              simp [K, sub_eq_add_neg]
            rw [hsub]
            refine (sq_norm_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              mul_pow, mul_pow, sq_abs, sq_abs]
            have hcs := sq_norm_fintype_sum_le
              (fun n : Fin (N l) ↦ Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n))
            simp only [Fintype.card_fin] at hcs
            rcases eq_or_ne (N l) 0 with hNl0 | hNl_ne
            · simp [hNl0]
            · have hNl_pos : (0 : ℝ) < N l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNl_ne)
              have h1_le : (1 : ℝ) ≤ N l := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hNl_ne)
              have hinv_le : ((N l : ℝ)⁻¹) ^ 2 * (N l : ℝ) ≤ 1 := by
                rw [inv_pow, sq, mul_inv, mul_assoc, inv_mul_cancel₀ hNl_pos.ne', mul_one,
                  inv_le_one_iff₀]
                exact Or.inr h1_le
              calc 2 * (μ ^ 2 * (((N l : ℝ)⁻¹) ^ 2 *
                    ‖∑ n : Fin (N l), Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2))
                  ≤ 2 * (μ ^ 2 * (((N l : ℝ)⁻¹) ^ 2 * ((N l : ℝ) * ∑ n : Fin (N l),
                      ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2))) := by
                    gcongr
                _ = 2 * μ ^ 2 * ((((N l : ℝ)⁻¹) ^ 2 * (N l : ℝ)) * ∑ n : Fin (N l),
                      ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2) := by ring
                _ ≤ 2 * μ ^ 2 * (1 * ∑ n : Fin (N l),
                      ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2) := by
                    gcongr
                _ = 2 * μ ^ 2 * ∑ n : Fin (N l),
                      ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2 := by rw [one_mul]
          calc ‖K wVec step‖ ^ 2
              ≤ ∑ l : Fin C, ‖K wVec step l‖ ^ 2 := pi_norm_sq_le_sum (K wVec step)
            _ ≤ ∑ l : Fin C, (2 * ‖wVec l‖ ^ 2 + 2 * μ ^ 2 * ∑ n : Fin (N l),
                  ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2) :=
                Finset.sum_le_sum fun l _ ↦ heach_l l
            _ = 2 * (∑ l : Fin C, ‖wVec l‖ ^ 2) + 2 * μ ^ 2 * ∑ l : Fin C, ∑ n : Fin (N l),
                  ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ 2 * ((C : ℝ) * ‖wVec‖ ^ 2) + 2 * μ ^ 2 * ∑ l : Fin C, ∑ n : Fin (N l),
                  ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2 := by
                gcongr
                calc ∑ l : Fin C, ‖wVec l‖ ^ 2
                    ≤ ∑ _l : Fin C, ‖wVec‖ ^ 2 :=
                      Finset.sum_le_sum fun l _ ↦
                        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm wVec l) 2
                  _ = (C : ℝ) * ‖wVec‖ ^ 2 := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = 2 * (C : ℝ) * ‖wVec‖ ^ 2 + 2 * μ ^ 2 * ∑ l : Fin C, ∑ n : Fin (N l),
                  ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2 := by ring
        have hint_mono := integral_mono hint_lhs hint_rhs hpt_le
        rw [integral_add (integrable_const _) ((integrable_finsetSum Finset.univ fun l _ ↦
            integrable_finsetSum Finset.univ fun n _ ↦ hint_dev l n).const_mul _),
          integral_const, integral_const_mul,
          integral_finsetSum Finset.univ fun l _ ↦
            integrable_finsetSum Finset.univ fun n _ ↦ hint_dev l n] at hint_mono
        simp_rw [integral_finsetSum Finset.univ fun n _ ↦ hint_dev _ n] at hint_mono
        simp only [probReal_univ, smul_eq_mul, one_mul] at hint_mono
        have hsum_bound :
            ∑ l : Fin C, ∑ n : Fin (N l),
              ∫ step : IntraStepSpace C N Ωξ ΩQ₁,
                ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2
                ∂(intraStepMeasure N Pξ PQ₁) ≤
            A0 + B0 * ‖wVec‖ ^ 2 := by
          calc ∑ l : Fin C, ∑ n : Fin (N l),
                ∫ step : IntraStepSpace C N Ωξ ΩQ₁,
                  ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2
                  ∂(intraStepMeasure N Pξ PQ₁)
              ≤ ∑ l : Fin C, ∑ n : Fin (N l),
                  ((1 + q₁) * (2 * ‖g l n 0‖ ^ 2 + varBound) +
                    ((1 + q₁) * (2 * L ^ 2)) * ‖wVec‖ ^ 2) :=
                Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun n _ ↦
                  integral_intraStep_dev_sq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip wVec l n
            _ = A0 + B0 * ‖wVec‖ ^ 2 := by
                simp only [A0, B0, Finset.sum_add_distrib, ← Finset.sum_mul]
        exact hint_mono.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hsum_bound (by positivity))) |>.trans
          (le_of_eq (by ring))
      have hX_indep : ∀ (ω : Fin (m + 1) → IntraStepSpace C N Ωξ ΩQ₁)
          (u : IntraStepSpace C N Ωξ ΩQ₁),
          (fun l : Fin C ↦ qhetFedIntraTraj sg Q₁ μ (m + 1) w₀
            (fun l n i ↦ ((Function.update ω kFin u) i).1 l n)
            (fun l n i ↦ ((Function.update ω kFin u) i).2 l n) l k (Nat.le_of_succ_le hk)) =
          fun l : Fin C ↦ qhetFedIntraTraj sg Q₁ μ (m + 1) w₀
            (fun l n i ↦ (ω i).1 l n) (fun l n i ↦ (ω i).2 l n) l k (Nat.le_of_succ_le hk) := by
        intro ω u
        refine qhetFedIntraTraj_indep sg Q₁ μ (m + 1) w₀ k (Nat.le_of_succ_le hk) _ _ fun i hi ↦ ?_
        have hne : (⟨i.1, Nat.lt_of_lt_of_le hi (Nat.le_of_succ_le hk)⟩ : Fin (m + 1)) ≠ kFin :=
          Fin.ne_of_lt hi
        exact Function.update_of_ne hne u ω
      have hA0 : 0 ≤ A0 := Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun n _ ↦ by
        have := hQ₁.1; have := (hsg l n).1; positivity
      have hB0 : 0 ≤ B0 := Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun _n _ ↦ by
        have := hQ₁.1; positivity
      exact memLp_comp_fin_step kFin ih_meas ih_L2 hX_indep hK_meas
        (fun wVec ↦ (hK_L2 wVec).integrable_norm_pow (by norm_num))
        (by positivity) (by positivity) hK_bound

/-- Local `γ`-step trajectory `qhetFedLocalTraj` depends only on coordinates strictly
prior to `k`. -/
theorem qhetFedLocalTraj_indep {d : ℕ} {Ωξ : Type*}
    (sg : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (γ : ℕ) (wStart : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k ≤ γ) (ξ₁ ξ₂ : Fin γ → Ωξ)
    (hprev : ∀ p : Fin γ, p.1 < k → ξ₁ p = ξ₂ p) :
    qhetFedLocalTraj sg μ γ wStart ξ₁ k hk = qhetFedLocalTraj sg μ γ wStart ξ₂ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := ih (Nat.le_of_succ_le hk) fun p hp ↦ hprev p (Nat.lt_succ_of_lt hp)
    have hξk : ξ₁ ⟨k, hk⟩ = ξ₂ ⟨k, hk⟩ := hprev ⟨k, hk⟩ (Nat.lt_succ_self k)
    rw [qhetFedLocalTraj_succ, qhetFedLocalTraj_succ, h1, hξk]

private def localStepBoundA (a₀ b₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => a₀ + b₀ * localStepBoundA a₀ b₀ k

private def localStepBoundB (b₀ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => b₀ * localStepBoundB b₀ k

private lemma localStepBoundA_nonneg {a₀ b₀ : ℝ} (ha : 0 ≤ a₀) (hb : 0 ≤ b₀) (k : ℕ) :
    0 ≤ localStepBoundA a₀ b₀ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact add_nonneg ha (mul_nonneg hb ih)

private lemma localStepBoundB_nonneg {b₀ : ℝ} (hb : 0 ≤ b₀) (k : ℕ) :
    0 ≤ localStepBoundB b₀ k := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg hb ih

/-- Strong measurability and `MemLp 2` of `qhetFedLocalTraj` on `Fin γ → Ωξ`. -/
theorem memLp_qhetFedLocalTraj {d : ℕ} {Ωξ : Type*} [MeasurableSpace Ωξ]
    (Pξ : Measure Ωξ) [IsProbabilityMeasure Pξ]
    {sg : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {varBound L : ℝ}
    (hsg : IsUnbiasedStochGrad Pξ sg g varBound)
    (hg_lip : ∀ w₁ w₂, ‖g w₁ - g w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (γ : ℕ) (wStart : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : k ≤ γ) :
    StronglyMeasurable (fun ξLoc : Fin γ → Ωξ ↦
      qhetFedLocalTraj sg μ γ wStart ξLoc k hk) ∧
    MemLp (fun ξLoc : Fin γ → Ωξ ↦
      qhetFedLocalTraj sg μ γ wStart ξLoc k hk) 2 (Measure.pi fun _ ↦ Pξ) := by
  cases γ with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact ⟨stronglyMeasurable_const, memLp_const wStart⟩
  | succ m =>
    induction k with
    | zero => exact ⟨stronglyMeasurable_const, memLp_const wStart⟩
    | succ k ih =>
      obtain ⟨ih_meas, ih_L2⟩ := ih (Nat.le_of_succ_le hk)
      let kFin : Fin (m + 1) := ⟨k, hk⟩
      let K : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d) :=
        fun w ξ ↦ w - μ • sg w ξ
      have hK_meas : StronglyMeasurable (Function.uncurry K) :=
        measurable_fst.stronglyMeasurable.sub (hsg.2.1.const_smul μ)
      have hK_L2 : ∀ w, MemLp (K w) 2 Pξ := fun w ↦
        (memLp_const w).sub ((memLp_and_sq_norm_stochGrad hsg w).1.const_smul μ)
      let a₀ : ℝ := 2 * μ ^ 2 * (2 * ‖g 0‖ ^ 2 + varBound)
      let b₀ : ℝ := 2 + 2 * μ ^ 2 * (2 * L ^ 2)
      have ha₀ : 0 ≤ a₀ := by have := hsg.1; positivity
      have hb₀ : 0 ≤ b₀ := by positivity
      have hK_bound : ∀ w, ∫ ξ, ‖K w ξ‖ ^ 2 ∂Pξ ≤ a₀ + b₀ * ‖w‖ ^ 2 := by
        intro w
        have hint1 : Integrable (fun ξ ↦ ‖K w ξ‖ ^ 2) Pξ :=
          (hK_L2 w).integrable_norm_pow (by norm_num)
        have hint2 : Integrable (fun ξ ↦ 2 * ‖w‖ ^ 2 + 2 * μ ^ 2 * ‖sg w ξ‖ ^ 2) Pξ :=
          (integrable_const _).add (((memLp_and_sq_norm_stochGrad hsg w).1.integrable_norm_pow
            (by norm_num)).const_mul _)
        have hpt : ∀ ξ, ‖K w ξ‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * μ ^ 2 * ‖sg w ξ‖ ^ 2 := by
          intro ξ
          have hsub : K w ξ = w + (-(μ • sg w ξ)) := by simp [K, sub_eq_add_neg]
          rw [hsub]
          refine (sq_norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          exact le_of_eq (by ring)
        have hm := integral_mono hint1 hint2 hpt
        have hint_sg : Integrable (fun ξ ↦ 2 * μ ^ 2 * ‖sg w ξ‖ ^ 2) Pξ :=
          ((memLp_and_sq_norm_stochGrad hsg w).1.integrable_norm_pow (by norm_num)).const_mul _
        rw [integral_add (integrable_const _) hint_sg, integral_const, integral_const_mul] at hm
        simp only [probReal_univ, smul_eq_mul, one_mul] at hm
        have hgw := norm_lip_sq_le hg_lip w
        have hsg_b := (memLp_and_sq_norm_stochGrad hsg w).2
        nlinarith
      have hindep : ∀ (ξLoc : Fin (m + 1) → Ωξ) (u : Ωξ),
          qhetFedLocalTraj sg μ (m + 1) wStart (Function.update ξLoc kFin u) k
            (Nat.le_of_succ_le hk) =
          qhetFedLocalTraj sg μ (m + 1) wStart ξLoc k (Nat.le_of_succ_le hk) := fun ξLoc u ↦
        qhetFedLocalTraj_indep sg μ (m + 1) wStart k (Nat.le_of_succ_le hk) _ _ fun p hp ↦
          Function.update_of_ne (Fin.ne_of_lt hp) u ξLoc
      exact memLp_comp_fin_step kFin ih_meas ih_L2 hindep hK_meas
        (fun w ↦ (hK_L2 w).integrable_norm_pow (by norm_num)) ha₀ hb₀ hK_bound

/-- Joint measurability and quadratic second-moment bound for `qhetFedLocalTraj` across `wStart`. -/
theorem memLp_qhetFedLocalTraj_comp {Ω₀ Ωξ : Type*}
    {mΩ₀ : MeasurableSpace Ω₀} {mΩξ : MeasurableSpace Ωξ}
    {P₀ : Measure Ω₀} (Pξ : Measure Ωξ)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Pξ]
    {d : ℕ} {sg : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {varBound L : ℝ}
    (hsg : IsUnbiasedStochGrad Pξ sg g varBound)
    (hg_lip : ∀ w₁ w₂, ‖g w₁ - g w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (γ : ℕ) (k : ℕ) (hk : k ≤ γ)
    {WStart : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hW_meas : StronglyMeasurable WStart) (hW_L2 : MemLp WStart 2 P₀) :
    StronglyMeasurable (fun z : Ω₀ × (Fin γ → Ωξ) ↦
      qhetFedLocalTraj sg μ γ (WStart z.1) z.2 k hk) ∧
    MemLp (fun z : Ω₀ × (Fin γ → Ωξ) ↦
      qhetFedLocalTraj sg μ γ (WStart z.1) z.2 k hk) 2
      (P₀.prod (Measure.pi fun _ ↦ Pξ)) := by
  let a₀ : ℝ := 2 * μ ^ 2 * (2 * ‖g 0‖ ^ 2 + varBound)
  let b₀ : ℝ := 2 + 2 * μ ^ 2 * (2 * L ^ 2)
  have ha₀ : 0 ≤ a₀ := by have := hsg.1; positivity
  have hb₀ : 0 ≤ b₀ := by positivity
  have hK_joint : ∀ j (hj : j ≤ γ), StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × (Fin γ → Ωξ) ↦
        qhetFedLocalTraj sg μ γ p.1 p.2 j hj) := by
    intro j hj
    induction j with
    | zero => exact measurable_fst.stronglyMeasurable
    | succ j ihj =>
      let jFin : Fin γ := ⟨j, hj⟩
      have hK_meas : StronglyMeasurable
          (Function.uncurry fun w ξ ↦ w - μ • sg w ξ) :=
        measurable_fst.stronglyMeasurable.sub (hsg.2.1.const_smul μ)
      exact hK_meas.comp_measurable
        ((ihj (Nat.le_of_succ_le hj)).measurable.prodMk
          ((measurable_pi_apply jFin).comp measurable_snd))
  have hsq_bound : ∀ j (hj : j ≤ γ) (wStart : EuclideanSpace ℝ (Fin d)),
      ∫ ξLoc : Fin γ → Ωξ, ‖qhetFedLocalTraj sg μ γ wStart ξLoc j hj‖ ^ 2
        ∂(Measure.pi fun _ ↦ Pξ) ≤
        localStepBoundA a₀ b₀ j + localStepBoundB b₀ j * ‖wStart‖ ^ 2 := by
    cases γ with
    | zero =>
      intro j hj wStart
      obtain rfl : j = 0 := by omega
      simp_rw [qhetFedLocalTraj_zero]
      simp [localStepBoundA, localStepBoundB]
    | succ m =>
      intro j hj wStart
      induction j with
      | zero =>
        simp_rw [qhetFedLocalTraj_zero]
        simp [localStepBoundA, localStepBoundB]
      | succ j ihj =>
        let jFin : Fin (m + 1) := ⟨j, hj⟩
        let X : (Fin (m + 1) → Ωξ) → EuclideanSpace ℝ (Fin d) := fun ξLoc ↦
          qhetFedLocalTraj sg μ (m + 1) wStart ξLoc j (Nat.le_of_succ_le hj)
        have hX_indep : ∀ ξLoc u, X (Function.update ξLoc jFin u) = X ξLoc := fun ξLoc u ↦
          qhetFedLocalTraj_indep sg μ (m + 1) wStart j (Nat.le_of_succ_le hj) _ _ fun p hp ↦
            Function.update_of_ne (Fin.ne_of_lt hp) u ξLoc
        obtain ⟨hX_meas, hX_L2⟩ := memLp_qhetFedLocalTraj Pξ hsg hg_lip μ (m + 1) wStart j
          (Nat.le_of_succ_le hj)
        have hsucc_L2 := (memLp_qhetFedLocalTraj Pξ hsg hg_lip μ (m + 1) wStart (j + 1) hj).2
        have hint_succ : Integrable (fun ξLoc : Fin (m + 1) → Ωξ ↦
            ‖X ξLoc - μ • sg (X ξLoc) (ξLoc jFin)‖ ^ 2) (Measure.pi fun _ ↦ Pξ) :=
          hsucc_L2.integrable_norm_pow (by norm_num)
        have hstep := integral_comp_fin_step jFin hX_indep
          (K := fun w ξ ↦ ‖w - μ • sg w ξ‖ ^ 2)
          (ψ := fun w ↦ ∫ ξ, ‖w - μ • sg w ξ‖ ^ 2 ∂Pξ) hint_succ (fun _ ↦ rfl)
        have hK_le : ∀ w, ∫ ξ, ‖w - μ • sg w ξ‖ ^ 2 ∂Pξ ≤ a₀ + b₀ * ‖w‖ ^ 2 := by
          intro w
          have hL2w : MemLp (fun ξ ↦ w - μ • sg w ξ) 2 Pξ :=
            (memLp_const w).sub ((memLp_and_sq_norm_stochGrad hsg w).1.const_smul μ)
          have hint1 : Integrable (fun ξ ↦ ‖w - μ • sg w ξ‖ ^ 2) Pξ :=
            hL2w.integrable_norm_pow (by norm_num)
          have hint2 : Integrable (fun ξ ↦ 2 * ‖w‖ ^ 2 + 2 * μ ^ 2 * ‖sg w ξ‖ ^ 2) Pξ :=
            (integrable_const _).add (((memLp_and_sq_norm_stochGrad hsg w).1.integrable_norm_pow
              (by norm_num)).const_mul _)
          have hm := integral_mono hint1 hint2 fun ξ ↦ by
            have hsub : w - μ • sg w ξ = w + (-(μ • sg w ξ)) := sub_eq_add_neg w (μ • sg w ξ)
            rw [hsub]
            refine (sq_norm_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
            exact le_of_eq (by ring)
          rw [integral_add (integrable_const _)
            (((memLp_and_sq_norm_stochGrad hsg w).1.integrable_norm_pow
              (by norm_num)).const_mul _), integral_const, integral_const_mul] at hm
          simp only [probReal_univ, smul_eq_mul, one_mul] at hm
          have hgw := norm_lip_sq_le hg_lip w
          have hsg_b := (memLp_and_sq_norm_stochGrad hsg w).2
          nlinarith
        have hpsi_meas : StronglyMeasurable
            (fun w : EuclideanSpace ℝ (Fin d) ↦ ∫ ξ, ‖w - μ • sg w ξ‖ ^ 2 ∂Pξ) :=
          ((continuous_norm.pow 2).comp_stronglyMeasurable
            (measurable_fst.stronglyMeasurable.sub (hsg.2.1.const_smul μ))).integral_prod_right'
        have hint_dom : Integrable (fun ξLoc : Fin (m + 1) → Ωξ ↦ a₀ + b₀ * ‖X ξLoc‖ ^ 2)
            (Measure.pi fun _ ↦ Pξ) :=
          (integrable_const a₀).add ((hX_L2.integrable_norm_pow (by norm_num)).const_mul b₀)
        have hint_psi : Integrable (fun ξLoc : Fin (m + 1) → Ωξ ↦
            ∫ ξ, ‖X ξLoc - μ • sg (X ξLoc) ξ‖ ^ 2 ∂Pξ) (Measure.pi fun _ ↦ Pξ) := by
          refine hint_dom.mono' (hpsi_meas.comp_measurable hX_meas.measurable).aestronglyMeasurable
            (Eventually.of_forall fun ξLoc ↦ ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact hK_le (X ξLoc)
        have hih_eq : (∫ ξLoc : Fin (m + 1) → Ωξ, ‖X ξLoc‖ ^ 2 ∂(Measure.pi fun _ ↦ Pξ)) ≤
            localStepBoundA a₀ b₀ j + localStepBoundB b₀ j * ‖wStart‖ ^ 2 :=
          ihj (Nat.le_of_succ_le hj)
        calc ∫ ξLoc : Fin (m + 1) → Ωξ,
              ‖qhetFedLocalTraj sg μ (m + 1) wStart ξLoc (j + 1) hj‖ ^ 2 ∂(Measure.pi fun _ ↦ Pξ)
            = ∫ ξLoc : Fin (m + 1) → Ωξ,
                ∫ ξ, ‖X ξLoc - μ • sg (X ξLoc) ξ‖ ^ 2 ∂Pξ ∂(Measure.pi fun _ ↦ Pξ) := hstep
          _ ≤ ∫ ξLoc : Fin (m + 1) → Ωξ, (a₀ + b₀ * ‖X ξLoc‖ ^ 2) ∂(Measure.pi fun _ ↦ Pξ) :=
              integral_mono hint_psi hint_dom fun ξLoc ↦ hK_le (X ξLoc)
          _ = a₀ + b₀ * ∫ ξLoc : Fin (m + 1) → Ωξ, ‖X ξLoc‖ ^ 2 ∂(Measure.pi fun _ ↦ Pξ) := by
              rw [integral_add (integrable_const a₀)
                ((hX_L2.integrable_norm_pow (by norm_num)).const_mul b₀),
                integral_const, integral_const_mul]
              simp only [probReal_univ, one_smul]
              rfl
          _ ≤ a₀ + b₀ * (localStepBoundA a₀ b₀ j + localStepBoundB b₀ j * ‖wStart‖ ^ 2) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hih_eq hb₀)
          _ = localStepBoundA a₀ b₀ (j + 1) + localStepBoundB b₀ (j + 1) * ‖wStart‖ ^ 2 := by
              simp only [localStepBoundA, localStepBoundB]
              ring
  have hmeas_out : StronglyMeasurable (fun z : Ω₀ × (Fin γ → Ωξ) ↦
      qhetFedLocalTraj sg μ γ (WStart z.1) z.2 k hk) :=
    (hK_joint k hk).comp_measurable (hW_meas.measurable.prodMap measurable_id)
  refine ⟨hmeas_out, memLp_two_comp_kernel hW_meas hW_L2 (hK_joint k hk) ?_
    (localStepBoundA_nonneg ha₀ hb₀ k) (localStepBoundB_nonneg hb₀ k) (hsq_bound k hk)⟩
  intro wStart
  exact (memLp_qhetFedLocalTraj Pξ hsg hg_lip μ γ wStart k hk).2.integrable_norm_pow (by norm_num)

private def roundClusterModel {Ω₁ Ωξ ΩQ₁ : Type*} {d C : ℕ} {N : Fin C → ℕ}
    (sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (γ : ℕ)
    (wTau : Ω₁ → Fin C → EuclideanSpace ℝ (Fin d))
    (l : Fin C)
    (y : (Ω₁ × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) ×
      (∀ l' : Fin C, Fin (N l') → ΩQ₁)) :
    EuclideanSpace ℝ (Fin d) :=
  wTau y.1.1 l + (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
    Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau y.1.1 l) (fun p ↦ y.1.2 p l n) γ le_rfl -
      wTau y.1.1 l) (y.2 l n)

private lemma memLp_roundClusterModel_aux {Ω₁ Ωξ ΩQ₁ : Type*} {d C : ℕ} {N : Fin C → ℕ}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩξ : MeasurableSpace Ωξ} {mΩQ₁ : MeasurableSpace ΩQ₁}
    {P₁ : Measure Ω₁} (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [IsProbabilityMeasure P₁] [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (γ : ℕ)
    {wTau : Ω₁ → Fin C → EuclideanSpace ℝ (Fin d)}
    (hwTau_meas : StronglyMeasurable wTau) (hwTau_L2 : MemLp wTau 2 P₁)
    (l : Fin C) :
    StronglyMeasurable (roundClusterModel sg Q₁ μ γ wTau l) ∧
    MemLp (roundClusterModel sg Q₁ μ γ wTau l) 2
      ((P₁.prod (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')).prod
        (Measure.pi fun l' ↦ Measure.pi fun _ : Fin (N l') ↦ PQ₁)) := by
  let PBatch : Measure (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) :=
    Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
  let PUInter : Measure (∀ l' : Fin C, Fin (N l') → ΩQ₁) :=
    Measure.pi fun l' ↦ Measure.pi fun _ : Fin (N l') ↦ PQ₁
  have hw_meas : StronglyMeasurable (fun ω₁ ↦ wTau ω₁ l) :=
    (continuous_apply l).comp_stronglyMeasurable hwTau_meas
  have hw_L2 : MemLp (fun ω₁ ↦ wTau ω₁ l) 2 P₁ :=
    hwTau_L2.mono hw_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω₁ ↦ norm_le_pi_norm (wTau ω₁) l)
  have hwBase_meas : StronglyMeasurable
      (fun z : Ω₁ × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦ wTau z.1 l) :=
    hw_meas.comp_measurable measurable_fst
  have hwBase_L2 : MemLp
      (fun z : Ω₁ × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦ wTau z.1 l) 2
      (P₁.prod PBatch) :=
    hw_L2.comp_fst PBatch
  have hterm : ∀ n : Fin (N l),
      StronglyMeasurable (fun y : (Ω₁ × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) ×
        (∀ l' : Fin C, Fin (N l') → ΩQ₁) ↦
        Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau y.1.1 l) (fun p ↦ y.1.2 p l n) γ le_rfl -
          wTau y.1.1 l) (y.2 l n)) ∧
      MemLp (fun y : (Ω₁ × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) ×
        (∀ l' : Fin C, Fin (N l') → ΩQ₁) ↦
        Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau y.1.1 l) (fun p ↦ y.1.2 p l n) γ le_rfl -
          wTau y.1.1 l) (y.2 l n)) 2 ((P₁.prod PBatch).prod PUInter) := by
    intro n
    obtain ⟨hloc_meas, hloc_L2⟩ := memLp_qhetFedLocalTraj_comp (Pξ l n) (hsg l n) (hg_lip l n)
      μ γ γ le_rfl hw_meas hw_L2
    have hmp_batch : MeasurePreserving
        (fun (b : Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) (p : Fin γ) ↦ b p l n)
        PBatch (Measure.pi fun _ : Fin γ ↦ Pξ l n) :=
      measurePreserving_pi
        (μ := fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')
        (ν := fun _ : Fin γ ↦ Pξ l n)
        (f := fun _ b ↦ b l n)
        (hf := fun _ ↦ measurePreserving_clusterDevEval N Pξ l n)
    have hmp_base : MeasurePreserving
        (fun z : Ω₁ × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
          (z.1, fun p : Fin γ ↦ z.2 p l n))
        (P₁.prod PBatch) (P₁.prod (Measure.pi fun _ : Fin γ ↦ Pξ l n)) :=
      (MeasurePreserving.id P₁).prod hmp_batch
    have hdiff_meas := (hloc_meas.comp_measurable hmp_base.measurable).sub hwBase_meas
    have hdiff_L2 := (hloc_L2.comp_measurePreserving hmp_base).sub hwBase_L2
    obtain ⟨hq_meas, hq_L2⟩ := memLp_quantizer_comp hQ₁ hdiff_meas hdiff_L2
    exact memLp_prod_clusterDev l n hq_meas hq_L2
  have hsum_meas := Finset.stronglyMeasurable_fun_sum Finset.univ fun n _ ↦ (hterm n).1
  have hsum_L2 := memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦ (hterm n).2
  exact ⟨(hwBase_meas.comp_measurable measurable_fst).add (hsum_meas.const_smul (N l : ℝ)⁻¹),
    (hwBase_L2.comp_fst PUInter).add (hsum_L2.const_smul (N l : ℝ)⁻¹)⟩

private def roundFlatUpdate {ΩBase ΩQ₂ : Type*} {d C : ℕ} (N : Fin C → ℕ)
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (w₀ : EuclideanSpace ℝ (Fin d))
    (cMod : Fin C → ΩBase → EuclideanSpace ℝ (Fin d))
    (z : ΩBase × (Fin C → ΩQ₂)) :
    EuclideanSpace ℝ (Fin d) :=
  w₀ + (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, (N l : ℝ) • Q₂ (cMod l z.1 - w₀) (z.2 l)

private lemma memLp_roundFlatUpdate_aux {ΩBase ΩQ₂ : Type*} {d C : ℕ} (N : Fin C → ℕ)
    {mΩBase : MeasurableSpace ΩBase} {mΩQ₂ : MeasurableSpace ΩQ₂}
    {PBase : Measure ΩBase} (PQ₂ : Measure ΩQ₂)
    [IsProbabilityMeasure PBase] [IsProbabilityMeasure PQ₂]
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d)) {q₂ : ℝ}
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (w₀ : EuclideanSpace ℝ (Fin d))
    {cMod : Fin C → ΩBase → EuclideanSpace ℝ (Fin d)}
    (hc_meas : ∀ l, StronglyMeasurable (cMod l))
    (hc_L2 : ∀ l, MemLp (cMod l) 2 PBase) :
    StronglyMeasurable (roundFlatUpdate N Q₂ w₀ cMod) ∧
    MemLp (roundFlatUpdate N Q₂ w₀ cMod) 2 (PBase.prod (Measure.pi fun _ : Fin C ↦ PQ₂)) := by
  have hterm : ∀ l : Fin C,
      StronglyMeasurable (fun z : ΩBase × (Fin C → ΩQ₂) ↦ Q₂ (cMod l z.1 - w₀) (z.2 l)) ∧
      MemLp (fun z : ΩBase × (Fin C → ΩQ₂) ↦ Q₂ (cMod l z.1 - w₀) (z.2 l)) 2
        (PBase.prod (Measure.pi fun _ : Fin C ↦ PQ₂)) := by
    intro l
    obtain ⟨hq2_meas, hq2_L2⟩ := memLp_quantizer_comp hQ₂
      ((hc_meas l).sub stronglyMeasurable_const) ((hc_L2 l).sub (memLp_const w₀))
    exact memLp_prod_pi (P₀ := PBase) (P := fun _ : Fin C ↦ PQ₂) l hq2_meas hq2_L2
  have hsum_meas := Finset.stronglyMeasurable_fun_sum Finset.univ
    fun l _ ↦ (hterm l).1.const_smul (N l : ℝ)
  have hsum_L2 := memLp_sum_fun (by norm_num) Finset.univ
    fun l _ ↦ (hterm l).2.const_smul (N l : ℝ)
  exact ⟨stronglyMeasurable_const.add (hsum_meas.const_smul (totalDevices N : ℝ)⁻¹),
    (memLp_const w₀).add (hsum_L2.const_smul (totalDevices N : ℝ)⁻¹)⟩

/-- One-round `QHetFed` update `qhetFedRoundAt` is strongly measurable and `MemLp 2` on the
canonical round product measure `qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂`. -/
theorem memLp_qhetFedRoundAt {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ q₂ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀) ∧
    MemLp (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀) 2
      (qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) := by
  obtain ⟨hwTau_meas, hwTau_L2⟩ :=
    memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀ τ le_rfl
  let wTau : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) → Fin C → EuclideanSpace ℝ (Fin d) :=
    fun ωIntra l ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
      (fun l' n i ↦ (ωIntra i).1 l' n) (fun l' n i ↦ (ωIntra i).2 l' n) l τ le_rfl
  let PIntra := Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁
  let PBatch := Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
  let PUInter := Measure.pi fun l' ↦ Measure.pi fun _ : Fin (N l') ↦ PQ₁
  let PUCloud := Measure.pi fun _ : Fin C ↦ PQ₂
  have hcMod : ∀ l : Fin C,
      StronglyMeasurable (roundClusterModel sg Q₁ μ γ wTau l) ∧
      MemLp (roundClusterModel sg Q₁ μ γ wTau l) 2 ((PIntra.prod PBatch).prod PUInter) := fun l ↦
    memLp_roundClusterModel_aux Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ γ hwTau_meas hwTau_L2 l
  obtain ⟨hfFlat_meas, hfFlat_L2⟩ := memLp_roundFlatUpdate_aux N PQ₂ Q₂ hQ₂ w₀
    (fun l ↦ (hcMod l).1) (fun l ↦ (hcMod l).2)
  let eAll :=
    (@MeasurableEquiv.prodAssoc
      (Fin τ → IntraStepSpace C N Ωξ ΩQ₁)
      (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)
      ((∀ l' : Fin C, Fin (N l') → ΩQ₁) × (Fin C → ΩQ₂))
      _ _ _).symm.trans
    (@MeasurableEquiv.prodAssoc
      ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ))
      (∀ l' : Fin C, Fin (N l') → ΩQ₁)
      (Fin C → ΩQ₂)
      _ _ _).symm
  have hmpAll : MeasurePreserving eAll
      (qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂)
      (((PIntra.prod PBatch).prod PUInter).prod PUCloud) :=
    (measurePreserving_prodAssoc PIntra PBatch (PUInter.prod PUCloud)).symm.trans
      (measurePreserving_prodAssoc (PIntra.prod PBatch) PUInter PUCloud).symm
  have hrew : qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ =
      (roundFlatUpdate N Q₂ w₀ (roundClusterModel sg Q₁ μ γ wTau)) ∘ eAll := by
    ext ⟨ωIntra, ωBatch, uInter, uCloud⟩
    rfl
  rw [hrew]
  exact ⟨hfFlat_meas.comp_measurable hmpAll.measurable, hfFlat_L2.comp_measurePreserving hmpAll⟩

end TrajectoryL2

end Papers.arxiv_2403_01540
