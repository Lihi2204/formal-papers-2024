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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2403_01540.HierLocalExpectation
public import Papers.arxiv_2403_01540.HierLocalProbability
public import Papers.arxiv_2403_01540.QHetFedProbability
public import Papers.arxiv_2403_01540.SystemAndAlgorithms

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2403_01540.ConvergenceQHetFedOneRound
import Papers.arxiv_2403_01540.ProbabilityTools
import Papers.arxiv_2403_01540.QHetFedMartingale
import Papers.arxiv_2403_01540.QHetFedRoundExpectation
import Papers.arxiv_2403_01540.QHetFedStageMartingale

/-!
# Stage Martingale and Weighted Update `L^2` Bounds for `Hier-Local-QSGD`

Establishes stage-level residual martingale `L^2` bounds, cross-stage-plus-local martingale
orthogonality bounds, and weighted stage update second-moment bounds for `Hier-Local-QSGD`.

From `IEEEIoTJournal_QHetFed.tex` (`arXiv:2403.01540v1`),
Section III (`Algorithm 2`, `Lemma 1`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2403_01540

section PrivateHelpers

section
variable {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
  (sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
  (g : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)) (μ : ℝ)

private abbrev hlPBatch [MeasurableSpace Ωξ] (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (γ : ℕ) :=
  Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'

private abbrev hlPStage [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁) (τ γ : ℕ) :=
  Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁

private abbrev hlWCl (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) (l : Fin C) (i : Fin τ) :=
  hierLocalClusterTraj sg Q₁ μ τ γ w₀ (fun l' n' r p ↦ (ωStage r).1 p l' n')
    (fun l' n' r ↦ (ωStage r).2 l' n') l i.1 i.isLt.le

private abbrev hlVLoc (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (l : Fin C) (n : Fin (N l))
    (i : Fin τ) (ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) (j : Fin γ) :=
  qhetFedLocalTraj (sg l n) μ γ (hlWCl sg Q₁ μ τ γ w₀ ωStage l i)
    (fun p ↦ (ωStage i).1 p l n) j.1 j.isLt.le

private abbrev hlRes (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (l : Fin C) (n : Fin (N l))
    (i : Fin τ) (ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) :=
  Q₁ (qhetFedLocalTraj (sg l n) μ γ (hlWCl sg Q₁ μ τ γ w₀ ωStage l i)
      (fun p ↦ (ωStage i).1 p l n) γ le_rfl - hlWCl sg Q₁ μ τ γ w₀ ωStage l i)
    ((ωStage i).2 l n) + μ • ∑ j : Fin γ, g l n (hlVLoc sg Q₁ μ τ γ w₀ l n i ωStage j)

private lemma hierCluster_update_indep {τ γ : ℕ} (w₀ : EuclideanSpace ℝ (Fin d)) (l : Fin C)
    (i : Fin τ) (ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁)
    (step : HierStageSpace C N γ Ωξ ΩQ₁) :
    hierLocalClusterTraj sg Q₁ μ τ γ w₀
      (fun l' n' r p ↦ ((Function.update ωStage i step) r).1 p l' n')
      (fun l' n' r ↦ ((Function.update ωStage i step) r).2 l' n') l i.1 (Nat.le_of_lt i.isLt) =
    hierLocalClusterTraj sg Q₁ μ τ γ w₀ (fun l' n' r p ↦ (ωStage r).1 p l' n')
      (fun l' n' r ↦ (ωStage r).2 l' n') l i.1 (Nat.le_of_lt i.isLt) :=
  congrFun (hierLocalClusterTraj_indep sg Q₁ μ τ γ w₀ i.1 i.isLt.le _ _
    fun _ hr ↦ Function.update_of_ne (Fin.ne_of_lt hr) step ωStage) l

private lemma hlRes_indep_stage (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (l : Fin C)
    (n : Fin (N l)) (i : Fin τ) {ω₁ ω₂ : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁}
    (hle : ∀ r : Fin τ, r.1 ≤ i.1 → ω₁ r = ω₂ r) :
    hlRes sg g Q₁ μ τ γ w₀ l n i ω₁ = hlRes sg g Q₁ μ τ γ w₀ l n i ω₂ := by
  have hw := congrFun (hierLocalClusterTraj_indep sg Q₁ μ τ γ w₀ i.1 i.isLt.le
    ω₁ ω₂ fun r hr ↦ hle r hr.le) l
  dsimp only [hlRes, hlVLoc, hlWCl]; rw [hw, hle i le_rfl]
end

private lemma mp_integral_eq {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → E} (hg : Integrable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  have h := integral_map hf.measurable.aemeasurable (hf.map_eq ▸ hg.aestronglyMeasurable)
  rw [hf.map_eq] at h; exact h.symm

private lemma memLp_fst_of_indep {Ω Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P : Measure Ω} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [NormedAddCommGroup E]
    (e : Ω ≃ᵐ Ω₁ × Ω₂) (he : MeasurePreserving e P (P₁.prod P₂)) {f : Ω → E}
    (hf : MemLp f 2 P) {h : Ω₁ → E} (hc : ∀ x u, f (e.symm (x, u)) = h x) : MemLp h 2 P₁ := by
  have hp := hf.comp_measurePreserving he.symm; have hsq := hp.integrable_norm_pow (by norm_num)
  rw [show (fun q : Ω₁ × Ω₂ ↦ ‖(f ∘ ⇑e.symm) q‖ ^ 2) = fun q ↦ ‖h q.1‖ ^ 2 from
    funext fun ⟨x, u⟩ ↦ by dsimp only [Function.comp_apply]; rw [hc x u]] at hsq
  exact (memLp_two_iff_integrable_sq_norm (((show (fun q : Ω₁ × Ω₂ ↦ h q.1) = f ∘ ⇑e.symm
    from funext fun ⟨x, u⟩ ↦ (hc x u).symm) ▸ hp.aestronglyMeasurable).of_comp_fst
    (IsProbabilityMeasure.ne_zero P₂))).2 (hsq.of_comp_fst (IsProbabilityMeasure.ne_zero P₂))

private lemma insertNth_eq_update {m : ℕ} {Ω : Type*} (kFin : Fin (m + 1)) (u₀ u : Ω)
    (ωRest : Fin m → Ω) : @Fin.insertNth m (fun _ ↦ Ω) kFin u ωRest =
      Function.update (@Fin.insertNth m (fun _ ↦ Ω) kFin u₀ ωRest) kFin u := by
  ext r; rcases eq_or_ne r kFin with rfl | hr <;> [simp;
    (obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr; simp [Fin.succAbove_ne kFin j])]

private lemma localTraj_step_diff_zero {d : ℕ} {Ωξ : Type*} [MeasurableSpace Ωξ]
    (Pξ : Measure Ωξ) [IsProbabilityMeasure Pξ]
    {sg : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {varBound L : ℝ}
    (hsg : IsUnbiasedStochGrad Pξ sg g varBound)
    (hg_lip : ∀ w₁ w₂, ‖g w₁ - g w₂‖ ≤ L * ‖w₁ - w₂‖) (μ : ℝ) (γ : ℕ)
    (wStart : EuclideanSpace ℝ (Fin d)) (j : Fin γ) :
    Integrable (fun ξLoc : Fin γ → Ωξ ↦
      sg (qhetFedLocalTraj sg μ γ wStart ξLoc j.1 j.isLt.le) (ξLoc j) -
      g (qhetFedLocalTraj sg μ γ wStart ξLoc j.1 j.isLt.le)) (Measure.pi fun _ : Fin γ ↦ Pξ) ∧
    ∫ ξLoc : Fin γ → Ωξ,
      (sg (qhetFedLocalTraj sg μ γ wStart ξLoc j.1 j.isLt.le) (ξLoc j) -
       g (qhetFedLocalTraj sg μ γ wStart ξLoc j.1 j.isLt.le))
      ∂(Measure.pi fun _ : Fin γ ↦ Pξ) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
  obtain ⟨hm, hL2⟩ := memLp_qhetFedLocalTraj Pξ hsg hg_lip μ (m + 1) wStart j.1 j.isLt.le
  have hind : ∀ ξLoc u, qhetFedLocalTraj sg μ (m + 1) wStart (Function.update ξLoc j u) j.1
      j.isLt.le = qhetFedLocalTraj sg μ (m + 1) wStart ξLoc j.1 j.isLt.le := fun ξLoc u ↦
    qhetFedLocalTraj_indep sg μ (m + 1) wStart j.1 j.isLt.le _ _
      fun _ hp ↦ Function.update_of_ne (Fin.ne_of_lt hp) u ξLoc
  have hsg_int := (memLp_comp_fin_step (a := 2 * ‖g 0‖ ^ 2 + varBound) (b := 2 * L ^ 2) j hm hL2
    hind hsg.2.1 (fun w ↦ (memLp_and_sq_norm_stochGrad hsg w).1.integrable_norm_pow (by norm_num))
    (add_nonneg (by positivity) hsg.1) (by positivity) fun w ↦ by
      have h1 : ‖g w‖ ≤ ‖g 0‖ + ‖g w - g 0‖ := by simpa using norm_add_le (g 0) (g w - g 0)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _)
        (h1.trans (add_le_add le_rfl (by simpa using hg_lip w 0))) 2,
        sq_nonneg (‖g 0‖ - L * ‖w‖), (memLp_and_sq_norm_stochGrad hsg w).2]
    ).2.integrable one_le_two
  have hg_int := (memLp_grad_comp hg_lip hm hL2).2.integrable one_le_two
  exact ⟨hsg_int.sub hg_int, (integral_sub hsg_int hg_int).trans (by
    rw [integral_comp_fin_step j hind hsg_int hsg.2.2.2.2.1, sub_self])⟩

private lemma sum_ite_sigma_eq {C : ℕ} {N : Fin C → ℕ} {E : Type*} [AddCommMonoid E]
    (l₀ : Fin C) (n₀ : Fin (N l₀)) (f : ∀ l : Fin C, Fin (N l) → E) :
    (∑ l, ∑ n, if (⟨l, n⟩ : Σ l', Fin (N l')) = ⟨l₀, n₀⟩ then f l n else 0) = f l₀ n₀ := by
  rw [Finset.sum_eq_single_of_mem l₀ (Finset.mem_univ _) fun l' _ hl' ↦
    Finset.sum_eq_zero fun n' _ ↦ by simp [hl'],
    Finset.sum_eq_single_of_mem n₀ (Finset.mem_univ _) fun n' _ hn' ↦ by simp [hn']]; simp

private lemma integral_batch_single_device_sq {d C : ℕ} {N : Fin C → ℕ} {Ωξ : Type*}
    [MeasurableSpace Ωξ] (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    {sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {varBound L : ℝ} (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖) (μ : ℝ) (γ : ℕ)
    (wStart : EuclideanSpace ℝ (Fin d)) (l₀ : Fin C) (n₀ : Fin (N l₀)) (kLoc : ℕ)
    (hkLoc : kLoc ≤ γ) :
    ∫ b : Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ, ‖∑ p : Fin γ, if p.1 < kLoc then
      (sg l₀ n₀ (qhetFedLocalTraj (sg l₀ n₀) μ γ wStart (fun p' ↦ b p' l₀ n₀) p.1 p.isLt.le)
        (b p l₀ n₀) - g l₀ n₀ (qhetFedLocalTraj (sg l₀ n₀) μ γ wStart (fun p' ↦ b p' l₀ n₀)
        p.1 p.isLt.le)) else 0‖ ^ 2 ∂hlPBatch Pξ γ ≤ (kLoc : ℝ) * varBound := by
  let ind : ∀ l : Fin C, Fin (N l) → ℝ :=
    fun l n ↦ if (⟨l, n⟩ : Σ l', Fin (N l')) = ⟨l₀, n₀⟩ then 1 else 0
  let D : (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) → Fin γ → ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) := fun b p l n ↦
    sg l n (qhetFedLocalTraj (sg l n) μ γ wStart (fun p' ↦ b p' l n) p.1 p.isLt.le) (b p l n) -
    g l n (qhetFedLocalTraj (sg l n) μ γ wStart (fun p' ↦ b p' l n) p.1 p.isLt.le)
  have h1 : ∀ b p, (∑ l, ∑ n, ind l n • D b p l n) = D b p l₀ n₀ := fun b p ↦ by
    simpa [ind, ite_smul] using sum_ite_sigma_eq l₀ n₀ (D b p)
  dsimp only [D] at h1; simp_rw [← h1]
  exact (integral_batch_martingale_sq Pξ hsg hg_lip μ γ (fun _ ↦ wStart) kLoc hkLoc ind).trans_eq
    (by simpa [ind, apply_ite] using sum_ite_sigma_eq l₀ n₀ fun _ _ ↦ (kLoc : ℝ) * varBound)
end PrivateHelpers

section
variable {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
  [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
  (PQ₁ : Measure ΩQ₁) [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
  {sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
  {g : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)) {varBound L q₁ : ℝ}
  (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
  (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
  (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖) (μ : ℝ)
include hsg hQ₁ hg_lip

private lemma integrable_hlRes_update (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (l : Fin C)
    (n : Fin (N l)) (i : Fin τ) (ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) :
    Integrable (fun x : HierStageSpace C N γ Ωξ ΩQ₁ ↦
      hlRes sg g Q₁ μ τ γ w₀ l n i (Function.update ωStage i x))
      (hierStageMeasure N γ Pξ PQ₁) := by
  let w := hlWCl sg Q₁ μ τ γ w₀ ωStage l i
  rw [show (fun x ↦ hlRes sg g Q₁ μ τ γ w₀ l n i (Function.update ωStage i x)) = fun x ↦
      Q₁ (qhetFedLocalTraj (sg l n) μ γ w (fun p ↦ x.1 p l n) γ le_rfl - w) (x.2 l n) +
      μ • ∑ j : Fin γ, g l n (qhetFedLocalTraj (sg l n) μ γ w (fun p ↦ x.1 p l n)
        j.1 j.isLt.le) from funext fun x ↦ by
      dsimp only [hlRes, hlVLoc, hlWCl, w]; rw [hierCluster_update_indep, Function.update_self]]
  have hmp : MeasurePreserving (fun b : Fin γ → ∀ l', Fin (N l') → Ωξ ↦ fun p : Fin γ ↦ b p l n)
      (hlPBatch Pξ γ) (Measure.pi fun _ : Fin γ ↦ Pξ l n) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_clusterDevEval N Pξ l n
  obtain ⟨hm, hL2⟩ := memLp_qhetFedLocalTraj (Pξ l n) (hsg l n) (hg_lip l n) μ γ w γ le_rfl
  obtain ⟨_, hq_L2⟩ := memLp_quantizer_comp hQ₁ ((hm.comp_measurable hmp.measurable).sub
    stronglyMeasurable_const) ((hL2.comp_measurePreserving hmp).sub (memLp_const w))
  rw [hierStageMeasure_def]
  refine ((hq_L2.comp_measurePreserving ((MeasurePreserving.id _).prod
    (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n))).integrable one_le_two).add
    ((integrable_finsetSum Finset.univ fun j _ ↦ by
      obtain ⟨hmj, hL2j⟩ := memLp_qhetFedLocalTraj (Pξ l n) (hsg l n) (hg_lip l n)
        μ γ w j.1 j.isLt.le
      exact ((memLp_grad_comp (hg_lip l n) hmj hL2j).2.comp_measurePreserving
        (hmp.comp measurePreserving_fst)).integrable one_le_two).smul μ)

private lemma integral_hierLocal_single_stage_sq (m γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (i : Fin (m + 1)) (a : ∀ l : Fin C, Fin (N l) → ℝ) :
    ∫ ωStage : Fin (m + 1) → HierStageSpace C N γ Ωξ ΩQ₁,
      ‖∑ l : Fin C, ∑ n : Fin (N l), a l n • hlRes sg g Q₁ μ (m + 1) γ w₀ l n i ωStage‖ ^ 2
      ∂(hlPStage Pξ PQ₁ (m + 1) γ) ≤
    ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 *
      (2 * μ ^ 2 * q₁ * (γ : ℝ) * (∑ j : Fin γ,
        ∫ ωStage : Fin (m + 1) → HierStageSpace C N γ Ωξ ΩQ₁,
          ‖g l n (hlVLoc sg Q₁ μ (m + 1) γ w₀ l n i ωStage j)‖ ^ 2
          ∂(hlPStage Pξ PQ₁ (m + 1) γ)) +
       μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound) := by
  let ΩStep := HierStageSpace C N γ Ωξ ΩQ₁; let PBatch := hlPBatch Pξ γ
  let ΩBatch := Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ; let ΩU₁ := ∀ l' : Fin C, Fin (N l') → ΩQ₁
  let PU₁ : Measure ΩU₁ := Measure.pi fun _ ↦ Measure.pi fun _ ↦ PQ₁
  let PStep := hierStageMeasure N γ Pξ PQ₁; let PRest := hlPStage Pξ PQ₁ m γ
  let PStage := hlPStage Pξ PQ₁ (m + 1) γ
  let eSplit := ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ΩStep) i).trans
    MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm
  have hmpSplit : MeasurePreserving eSplit PStage ((PRest.prod PBatch).prod PU₁) := by
    have hmp2 := (measurePreserving_prodAssoc PRest PBatch PU₁).symm
    rw [← show PStep = PBatch.prod PU₁ from hierStageMeasure_def N γ Pξ PQ₁] at hmp2
    exact ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ PStep) i).trans
      Measure.measurePreserving_swap).trans hmp2
  have he_symm (ωRest : Fin m → ΩStep) (b : ΩBatch) (u : ΩU₁) :
      eSplit.symm ((ωRest, b), u) = @Fin.insertNth m (fun _ ↦ ΩStep) i (b, u) ωRest := rfl
  obtain ⟨b₀⟩ := nonempty_of_prob PBatch; obtain ⟨u₀⟩ := nonempty_of_prob PU₁
  let WCl := fun ωRest l ↦ hlWCl sg Q₁ μ (m + 1) γ w₀ (eSplit.symm ((ωRest, b₀), u₀)) l i
  have hwCl_eq : ∀ (z : (Fin m → ΩStep) × ΩBatch) (u : ΩU₁) l,
      hlWCl sg Q₁ μ (m + 1) γ w₀ (eSplit.symm (z, u)) l i = WCl z.1 l := fun ⟨ωRest, b⟩ u l ↦ by
    dsimp only [hlWCl, WCl]
    rw [he_symm, he_symm, insertNth_eq_update i (b₀, u₀) (b, u) ωRest, hierCluster_update_indep]
  have hvLoc_eq : ∀ l n z u j hj, qhetFedLocalTraj (sg l n) μ γ
      (hlWCl sg Q₁ μ (m + 1) γ w₀ (eSplit.symm (z, u)) l i)
      (fun p ↦ (eSplit.symm (z, u) i).1 p l n) j hj =
      qhetFedLocalTraj (sg l n) μ γ (WCl z.1 l) (fun p ↦ z.2 p l n) j hj := fun l n ⟨_, _⟩ _ _ _ ↦
    by rw [hwCl_eq, he_symm, Fin.insertNth_apply_same (α := fun _ ↦ ΩStep)]
  let VLoc : (l : Fin C) → Fin (N l) → (Fin m → ΩStep) × ΩBatch → (j : ℕ) → j ≤ γ →
      EuclideanSpace ℝ (Fin d) := fun l n z j hj ↦
    qhetFedLocalTraj (sg l n) μ γ (WCl z.1 l) (fun p ↦ z.2 p l n) j hj
  let Delta := fun l n z ↦ VLoc l n z γ le_rfl - WCl z.1 l
  have hDelta_L2 : ∀ l n,
      StronglyMeasurable (Delta l n) ∧ MemLp (Delta l n) 2 (PRest.prod PBatch) := fun l n ↦ by
    obtain ⟨hv_m, hv_L2⟩ :=
      memLp_hierLocalLocalTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ (m + 1) γ w₀ l n i γ le_rfl
    obtain ⟨hwm, hwL2⟩ :=
      memLp_hierLocalClusterTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ (m + 1) γ w₀ i.1 i.isLt.le
    have hwc := (continuous_apply l).comp_stronglyMeasurable hwm
    have hconst : ∀ (z : (Fin m → ΩStep) × ΩBatch) (u : ΩU₁),
        (fun ωStage ↦ qhetFedLocalTraj (sg l n) μ γ (hlWCl sg Q₁ μ (m + 1) γ w₀ ωStage l i)
          (fun p ↦ (ωStage i).1 p l n) γ le_rfl - hlWCl sg Q₁ μ (m + 1) γ w₀ ωStage l i)
          (eSplit.symm (z, u)) = Delta l n z := fun z u ↦ by
      dsimp only [Pi.sub_apply, Delta, VLoc]; rw [hvLoc_eq, hwCl_eq]
    exact ⟨(show _ = Delta l n from funext fun z ↦ hconst z u₀) ▸
      (hv_m.sub hwc).comp_measurable (eSplit.symm.measurable.comp (measurable_id.prodMk
        measurable_const)), memLp_fst_of_indep eSplit hmpSplit (hv_L2.sub (hwL2.mono
      hwc.aestronglyMeasurable (Eventually.of_forall fun ωStage ↦
        norm_le_pi_norm (fun l' ↦ hlWCl sg Q₁ μ (m + 1) γ w₀ ωStage l' i) l))) hconst⟩
  have hG_L2 : ∀ l n (j : Fin γ), MemLp (fun z ↦ g l n (VLoc l n z j.1 j.isLt.le)) 2
      (PRest.prod PBatch) := fun l n j ↦ memLp_fst_of_indep eSplit hmpSplit
    (memLp_hierLocal_stage_grad Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ (m + 1) γ w₀ l n i j).2
    fun z u ↦ by dsimp only [VLoc]; rw [hvLoc_eq]
  have hSG_L2 : ∀ l n (j : Fin γ), MemLp (fun z ↦ sg l n (VLoc l n z j.1 j.isLt.le)
      (z.2 j l n)) 2 (PRest.prod PBatch) := fun l n j ↦ memLp_fst_of_indep eSplit hmpSplit
    (memLp_hierLocal_stage_stochGrad Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ (m + 1) γ w₀ l n i j).2
    fun ⟨_, _⟩ _ ↦ by
      dsimp only [VLoc]; rw [hvLoc_eq, he_symm, Fin.insertNth_apply_same (α := fun _ ↦ ΩStep)]
  let X := fun z ↦ ∑ j : Fin γ, ∑ l : Fin C, ∑ n : Fin (N l), (-(μ * a l n)) •
    (sg l n (VLoc l n z j.1 j.isLt.le) (z.2 j l n) - g l n (VLoc l n z j.1 j.isLt.le))
  have hX_L2 : MemLp X 2 (PRest.prod PBatch) := memLp_sum_fun (by norm_num) Finset.univ fun j _ ↦
    memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦ memLp_sum_fun (by norm_num) Finset.univ
      fun n _ ↦ ((hSG_L2 l n j).sub (hG_L2 l n j)).const_smul (-(μ * a l n))
  let YQ := fun l n z y ↦ a l n • (Q₁ (Delta l n z) y - Delta l n z)
  have hYQ_L2 : ∀ l n, MemLp (fun q : ((Fin m → ΩStep) × ΩBatch) × ΩQ₁ ↦ YQ l n q.1 q.2) 2
      ((PRest.prod PBatch).prod PQ₁) := fun l n ↦
    ((memLp_quantizer_comp hQ₁ (hDelta_L2 l n).1 (hDelta_L2 l n).2).2.sub
      ((hDelta_L2 l n).2.comp_fst PQ₁)).const_smul (a l n)
  have hYQ_int : ∀ l n z, Integrable (YQ l n z) PQ₁ := fun l n z ↦
    ((hQ₁.2.2.1 (Delta l n z)).sub (integrable_const _)).smul (a l n)
  have hYQ_zero : ∀ l n z, ∫ y : ΩQ₁, YQ l n z y ∂PQ₁ = 0 := fun l n z ↦ by
    dsimp only [YQ]; rw [integral_smul, integral_sub (hQ₁.2.2.1 _) (integrable_const _),
      hQ₁.2.2.2.2.1 _, integral_const, probReal_univ, one_smul, sub_self, smul_zero]
  let Y : ((Fin m → ΩStep) × ΩBatch) × ΩU₁ → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ ∑ l : Fin C, ∑ n : Fin (N l), YQ l n q.1 (q.2 l n)
  have hY_L2 : MemLp Y 2 ((PRest.prod PBatch).prod PU₁) :=
    memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦ memLp_sum_fun (by norm_num) Finset.univ
      fun n _ ↦ by
        have hmp : MeasurePreserving (fun q : ((Fin m → ΩStep) × ΩBatch) × ΩU₁ ↦ (q.1, q.2 l n))
            ((PRest.prod PBatch).prod PU₁) ((PRest.prod PBatch).prod PQ₁) :=
          (MeasurePreserving.id (PRest.prod PBatch)).prod
            (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n)
        have h := (hYQ_L2 l n).comp_measurePreserving hmp; exact h
  have hY_zero : ∀ z, ∫ u : ΩU₁, Y (z, u) ∂PU₁ = 0 := fun z ↦ by
    have hint : ∀ l n, Integrable (fun u : ΩU₁ ↦ YQ l n z (u l n)) PU₁ := fun l n ↦
      (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n).integrable_comp_of_integrable
        (hYQ_int l n z)
    dsimp only [Y]; rw [integral_finsetSum Finset.univ fun l _ ↦
      integrable_finsetSum Finset.univ fun n _ ↦ hint l n, Finset.sum_eq_zero fun l _ ↦
      (integral_finsetSum Finset.univ fun n _ ↦ hint l n).trans (Finset.sum_eq_zero fun n _ ↦
        (mp_integral_eq (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n)
          (hYQ_int l n z)).trans (hYQ_zero l n z))]
  have hX_bound : ∫ z, ‖X z‖ ^ 2 ∂(PRest.prod PBatch) ≤
      ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 * (μ ^ 2 * (γ : ℝ) * varBound) := by
    have hint_sq := hX_L2.integrable_norm_pow (by norm_num); rw [integral_prod _ hint_sq]
    refine (integral_mono hint_sq.integral_prod_left (integrable_const _) fun ωRest ↦ ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    simpa only [X, VLoc, Fin.isLt, ↓reduceIte] using
      (integral_batch_martingale_sq Pξ hsg hg_lip μ γ (WCl ωRest) γ le_rfl
        (fun l n ↦ -(μ * a l n))).trans_eq
        (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring)
  have hDelta_sq : ∀ l n, ∫ z, ‖Delta l n z‖ ^ 2 ∂(PRest.prod PBatch) ≤ 2 * μ ^ 2 * (γ : ℝ) *
      (∑ j : Fin γ, ∫ z, ‖g l n (VLoc l n z j.1 j.isLt.le)‖ ^ 2 ∂(PRest.prod PBatch)) +
      2 * μ ^ 2 * (γ : ℝ) * varBound := fun l n ↦ by
    let D₁ := fun z ↦ -(μ • ∑ j : Fin γ, g l n (VLoc l n z j.1 j.isLt.le))
    let D₂ := fun z ↦ -(μ • ∑ j : Fin γ, (sg l n (VLoc l n z j.1 j.isLt.le) (z.2 j l n) -
      g l n (VLoc l n z j.1 j.isLt.le)))
    have hD₁_L2 : MemLp D₁ 2 (PRest.prod PBatch) :=
      ((memLp_sum_fun (by norm_num) Finset.univ fun j _ ↦ hG_L2 l n j).const_smul μ).neg
    have hD₂_L2 : MemLp D₂ 2 (PRest.prod PBatch) := ((memLp_sum_fun (by norm_num) Finset.univ
      fun j _ ↦ (hSG_L2 l n j).sub (hG_L2 l n j)).const_smul μ).neg
    have h1 := (hD₁_L2.integrable_norm_pow (by norm_num)).const_mul 2
    have h2 := (hD₂_L2.integrable_norm_pow (by norm_num)).const_mul 2
    have hm_add := (integral_mono ((hDelta_L2 l n).2.integrable_norm_pow (by norm_num))
      (h1.add h2) fun z ↦ by
        rw [show Delta l n z = D₁ z + D₂ z by
          dsimp only [Delta, VLoc, D₁, D₂]
          rw [qhetFedLocalTraj_gamma_sub (sg l n) μ γ (WCl z.1 l) (fun p ↦ z.2 p l n)]
          simp only [Finset.sum_sub_distrib, smul_sub, neg_sub]; abel]
        exact sq_norm_add_le _ _).trans_eq
      ((integral_add h1 h2).trans (by rw [integral_const_mul, integral_const_mul]))
    have hint_j : ∀ j : Fin γ, Integrable (fun z ↦ ‖g l n (VLoc l n z j.1 j.isLt.le)‖ ^ 2)
        (PRest.prod PBatch) := fun j ↦ (hG_L2 l n j).integrable_norm_pow (by norm_num)
    have hD₁_int := (integral_mono (hD₁_L2.integrable_norm_pow (by norm_num))
      ((integrable_finsetSum Finset.univ fun j _ ↦ hint_j j).const_mul (μ ^ 2 * (γ : ℝ)))
      fun z ↦ by
        dsimp only [D₁]; rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (sq_norm_fin_sum_le γ _) (sq_nonneg _)).trans_eq (by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_j j])
    have hD₂_int : ∫ z, ‖D₂ z‖ ^ 2 ∂(PRest.prod PBatch) ≤ μ ^ 2 * (γ : ℝ) * varBound := by
      have hint_sq := hD₂_L2.integrable_norm_pow (by norm_num); rw [integral_prod _ hint_sq]
      refine (integral_mono hint_sq.integral_prod_left (integrable_const _)
        fun ωRest ↦ ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
      simp only [D₂, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      simpa only [VLoc, Fin.isLt, ↓reduceIte] using
        integral_batch_single_device_sq Pξ hsg hg_lip μ γ (WCl ωRest l) l n γ le_rfl
    exact (hm_add.trans (add_le_add (mul_le_mul_of_nonneg_left hD₁_int (by norm_num))
      (mul_le_mul_of_nonneg_left hD₂_int (by norm_num)))).trans_eq (by ring)
  have hY_bound : ∫ q, ‖Y q‖ ^ 2 ∂((PRest.prod PBatch).prod PU₁) ≤
      ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 * (2 * μ ^ 2 * q₁ * (γ : ℝ) * (∑ j : Fin γ,
        ∫ z, ‖g l n (VLoc l n z j.1 j.isLt.le)‖ ^ 2 ∂(PRest.prod PBatch)) +
       2 * μ ^ 2 * (γ : ℝ) * q₁ * varBound) := by
    dsimp only [Y]; rw [integral_nested_pi_zero_mean_sum_norm_sq YQ hYQ_L2 (fun l n _ ↦
      ((hQ₁.2.1.comp_measurable (measurable_const.prodMk measurable_id)).sub
        stronglyMeasurable_const).const_smul (a l n)) hYQ_int hYQ_zero]
    refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
    have hint_sq := (hYQ_L2 l n).integrable_norm_pow (by norm_num); rw [integral_prod _ hint_sq]
    refine (integral_mono hint_sq.integral_prod_left ((((hDelta_L2 l n).2.integrable_norm_pow
      (by norm_num)).const_mul q₁).const_mul ((a l n) ^ 2)) fun z ↦ ?_).trans ?_
    · simp only [YQ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hQ₁.2.2.2.2.2 (Delta l n z)) (sq_nonneg _)
    · rw [integral_const_mul, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hDelta_sq l n) hQ₁.1)
        (sq_nonneg _)).trans_eq (by ring)
  have hrew : ∀ q : ((Fin m → ΩStep) × ΩBatch) × ΩU₁,
      (∑ l : Fin C, ∑ n : Fin (N l), a l n • hlRes sg g Q₁ μ (m + 1) γ w₀ l n i
        (eSplit.symm q)) = X q.1 + Y q := fun ⟨⟨ωRest, b⟩, u⟩ ↦ by
    have hX_swap : X (ωRest, b) = ∑ l : Fin C, ∑ n : Fin (N l), a l n •
        (Delta l n (ωRest, b) + μ • ∑ j : Fin γ, g l n (VLoc l n (ωRest, b) j.1 j.isLt.le)) := by
      dsimp only [X, Delta, VLoc]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun n _ ↦ ?_)
      rw [qhetFedLocalTraj_gamma_sub (sg l n) μ γ (WCl ωRest l) (fun p ↦ b p l n), smul_add,
        smul_neg, smul_smul, smul_smul, mul_comm (a l n) μ, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_smul, smul_sub, neg_sub, sub_eq_neg_add]
    rw [hX_swap]; dsimp only [Y, YQ, Delta, hlRes, hlVLoc]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦
      (Finset.sum_congr rfl fun n _ ↦ ?_).trans Finset.sum_add_distrib
    rw [hvLoc_eq, hwCl_eq, he_symm, Fin.insertNth_apply_same (α := fun _ ↦ ΩStep)]
    dsimp only [VLoc]; rw [← smul_add]; congr 1; abel
  rw [← hmpSplit.symm.integral_comp eSplit.symm.measurableEmbedding]; simp_rw [hrew]
  rw [integral_prod_add_norm_sq hX_L2 hY_L2 hY_zero]
  refine (add_le_add hX_bound hY_bound).trans_eq ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hg_eq : ∀ j : Fin γ, ∫ z, ‖g l n (VLoc l n z j.1 j.isLt.le)‖ ^ 2 ∂(PRest.prod PBatch) =
      ∫ ωStage, ‖g l n (hlVLoc sg Q₁ μ (m + 1) γ w₀ l n i ωStage j)‖ ^ 2 ∂PStage := fun j ↦ by
    rw [← hmpSplit.symm.integral_comp eSplit.symm.measurableEmbedding]
    simp_rw [show ∀ q : ((Fin m → ΩStep) × ΩBatch) × ΩU₁,
      hlVLoc sg Q₁ μ (m + 1) γ w₀ l n i (eSplit.symm q) j = VLoc l n q.1 j.1 j.isLt.le from
      fun ⟨_, _⟩ ↦ by dsimp only [hlVLoc, VLoc]; rw [hvLoc_eq]]
    rw [integral_fun_fst (fun z ↦ ‖g l n (VLoc l n z j.1 j.isLt.le)‖ ^ 2), probReal_univ,
      one_smul]
  rw [Finset.sum_congr rfl fun j _ ↦ hg_eq j]; ring

/-- Stage-level residual martingale second-moment and `L^2` bound for `Hier-Local-QSGD`. -/
theorem integral_hierLocal_stage_martingale_sq (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (kStage : ℕ) (hkStage : kStage ≤ τ) (a : ∀ l : Fin C, Fin (N l) → ℝ) :
    MemLp (fun ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦ ∑ i : Fin τ, if i.1 < kStage then
      ∑ l : Fin C, ∑ n : Fin (N l), a l n • (Q₁ (qhetFedLocalTraj (sg l n) μ γ
          (hierLocalClusterTraj sg Q₁ μ τ γ w₀ (fun l' n' r p ↦ (ωStage r).1 p l' n')
            (fun l' n' r ↦ (ωStage r).2 l' n') l i.1 (Nat.le_of_lt i.isLt))
          (fun p ↦ (ωStage i).1 p l n) γ le_rfl - hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l i.1
          (Nat.le_of_lt i.isLt)) ((ωStage i).2 l n) + μ • ∑ j : Fin γ, g l n (qhetFedLocalTraj
          (sg l n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀ (fun l' n' r p ↦ (ωStage r).1 p l' n')
            (fun l' n' r ↦ (ωStage r).2 l' n') l i.1 (Nat.le_of_lt i.isLt))
          (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))) else 0) 2
      (Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) ∧
    ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁, ‖∑ i : Fin τ, if i.1 < kStage then
      ∑ l : Fin C, ∑ n : Fin (N l), a l n • (Q₁ (qhetFedLocalTraj (sg l n) μ γ
          (hierLocalClusterTraj sg Q₁ μ τ γ w₀ (fun l' n' r p ↦ (ωStage r).1 p l' n')
            (fun l' n' r ↦ (ωStage r).2 l' n') l i.1 (Nat.le_of_lt i.isLt))
          (fun p ↦ (ωStage i).1 p l n) γ le_rfl - hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l i.1
          (Nat.le_of_lt i.isLt)) ((ωStage i).2 l n) + μ • ∑ j : Fin γ, g l n (qhetFedLocalTraj
          (sg l n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀ (fun l' n' r p ↦ (ωStage r).1 p l' n')
            (fun l' n' r ↦ (ωStage r).2 l' n') l i.1 (Nat.le_of_lt i.isLt))
          (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))) else 0‖ ^ 2
      ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) ≤
    ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 * (2 * μ ^ 2 * q₁ * (γ : ℝ) * (∑ i : Fin τ,
      if i.1 < kStage then ∑ j : Fin γ, ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
        ‖g l n (qhetFedLocalTraj (sg l n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
            (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l i.1
            (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
        ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) else 0) +
      (kStage : ℝ) * μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound) := by
  cases τ with
  | zero => obtain rfl := Nat.le_zero.mp hkStage; exact ⟨by simp, by simp⟩
  | succ m =>
    let ΩStep := HierStageSpace C N γ Ωξ ΩQ₁; let PStep := hierStageMeasure N γ Pξ PQ₁
    let PStage := hlPStage Pξ PQ₁ (m + 1) γ
    let stepS : Fin (m + 1) → (Fin (m + 1) → ΩStep) → EuclideanSpace ℝ (Fin d) :=
      fun i ωStage ↦ if i.1 < kStage then
        ∑ l : Fin C, ∑ n : Fin (N l), a l n • hlRes sg g Q₁ μ (m + 1) γ w₀ l n i ωStage else 0
    have hStep_L2 : ∀ i, MemLp (stepS i) 2 PStage := fun i ↦ by
      by_cases hi : i.1 < kStage <;> simp only [stepS, hi, ↓reduceIte]
      · exact memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦ memLp_sum_fun (by norm_num)
          Finset.univ fun n _ ↦ (memLp_hierLocal_stage_residual Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ
          (m + 1) γ w₀ l n i).const_smul (a l n)
      · exact memLp_const 0
    refine ⟨memLp_sum_fun (by norm_num) Finset.univ fun i _ ↦ hStep_L2 i, ?_⟩
    have hStep_zero : ∀ i ωStage, ∫ x : ΩStep, stepS i (Function.update ωStage i x) ∂PStep = 0 :=
      fun i ωStage ↦ by
        by_cases hi : i.1 < kStage <;> simp only [stepS, hi, ↓reduceIte]
        · have hint : ∀ l n, Integrable (fun x : ΩStep ↦ a l n •
              hlRes sg g Q₁ μ (m + 1) γ w₀ l n i (Function.update ωStage i x)) PStep := fun l n ↦
            (integrable_hlRes_update Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ
              (m + 1) γ w₀ l n i ωStage).smul (a l n)
          rw [integral_finsetSum Finset.univ fun l _ ↦
            integrable_finsetSum Finset.univ fun n _ ↦ hint l n, Finset.sum_eq_zero fun l _ ↦
            (integral_finsetSum Finset.univ fun n _ ↦ hint l n).trans
              (Finset.sum_eq_zero fun n _ ↦ by
                rw [integral_smul, integral_hierLocal_stage_residual_cond_zero Pξ PQ₁ Q₁ hsg hQ₁
                  hg_lip μ (m + 1) γ w₀ l n i ωStage, smul_zero])]
        · exact integral_zero _ _
    let G := fun l n i ↦ ∑ j : Fin γ,
      ∫ ωStage, ‖g l n (hlVLoc sg Q₁ μ (m + 1) γ w₀ l n i ωStage j)‖ ^ 2 ∂PStage
    refine ((integral_fin_adapted_zero_mean_sum_norm_sq (fun _ : Fin (m + 1) ↦ PStep) stepS
      hStep_L2 (fun i ω₁ ω₂ hle ↦ by
        dsimp only [stepS]; split_ifs
        · exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦
            congrArg (a l n • ·) (hlRes_indep_stage sg g Q₁ μ (m + 1) γ w₀ l n i hle)
        · rfl)
      hStep_zero).le.trans (Finset.sum_le_sum (g := fun i : Fin (m + 1) ↦ if i.1 < kStage then
        ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 * (2 * μ ^ 2 * q₁ * (γ : ℝ) * G l n i +
          μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound) else 0) fun i _ ↦ by
          by_cases hi : i.1 < kStage <;> simp only [stepS, hi, ↓reduceIte] <;>
            [exact integral_hierLocal_single_stage_sq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ m γ w₀ i a;
             simp])).trans_eq ?_
    rw [show (∑ i : Fin (m + 1), if i.1 < kStage then ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 *
          (2 * μ ^ 2 * q₁ * (γ : ℝ) * G l n i + μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound)
          else 0) = ∑ i : Fin (m + 1), ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 *
          ((if i.1 < kStage then 2 * μ ^ 2 * q₁ * (γ : ℝ) * G l n i else 0) +
           (if i.1 < kStage then μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound else 0)) from
      Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [mul_add], Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun n _ ↦ ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    dsimp only [PStage, hlPStage, PStep, G, hlVLoc, hlWCl]; congr 2
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    · rw [← sum_fin_ite_lt (m + 1) kStage hkStage]; simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring

/-- Cross-stage-plus-local martingale orthogonality and `L^2` bound for `Hier-Local-QSGD`. -/
theorem integral_hierLocal_stage_plus_local_martingale_sq (τ γ : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (l₀ : Fin C) (n₀ : Fin (N l₀)) (i₀ : Fin τ) (kLoc : ℕ)
    (hkLoc : kLoc ≤ γ) :
    MemLp (fun ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦ ∑ i : Fin τ, if i.1 < i₀.1 then
      ∑ n : Fin (N l₀), (N l₀ : ℝ)⁻¹ • (Q₁ (qhetFedLocalTraj (sg l₀ n) μ γ (hierLocalClusterTraj
          sg Q₁ μ τ γ w₀ (fun l' n' r p ↦ (ωStage r).1 p l' n')
          (fun l' n' r ↦ (ωStage r).2 l' n') l₀ i.1 (Nat.le_of_lt i.isLt))
        (fun p ↦ (ωStage i).1 p l₀ n) γ le_rfl - hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l₀ i.1
          (Nat.le_of_lt i.isLt)) ((ωStage i).2 l₀ n) + μ • ∑ j : Fin γ, g l₀ n (qhetFedLocalTraj
        (sg l₀ n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀ (fun l' n' r p ↦ (ωStage r).1 p l' n')
          (fun l' n' r ↦ (ωStage r).2 l' n') l₀ i.1 (Nat.le_of_lt i.isLt))
        (fun p ↦ (ωStage i).1 p l₀ n) j.1 (Nat.le_of_lt j.isLt))) else 0) 2
      (Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) ∧
    MemLp (fun ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦ -(μ • ∑ p : Fin γ,
      if p.1 < kLoc then (sg l₀ n₀ (qhetFedLocalTraj (sg l₀ n₀) μ γ (hierLocalClusterTraj sg Q₁ μ
          τ γ w₀ (fun l' n' r p' ↦ (ωStage r).1 p' l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l₀ i₀.1 (Nat.le_of_lt i₀.isLt)) (fun p' ↦ (ωStage i₀).1 p' l₀ n₀) p.1
          (Nat.le_of_lt p.isLt)) ((ωStage i₀).1 p l₀ n₀) - g l₀ n₀ (qhetFedLocalTraj (sg l₀ n₀) μ
          γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀ (fun l' n' r p' ↦ (ωStage r).1 p' l' n')
            (fun l' n' r ↦ (ωStage r).2 l' n') l₀ i₀.1 (Nat.le_of_lt i₀.isLt))
          (fun p' ↦ (ωStage i₀).1 p' l₀ n₀) p.1 (Nat.le_of_lt p.isLt))) else 0)) 2
      (Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) ∧
    ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
      ‖(∑ i : Fin τ, if i.1 < i₀.1 then ∑ n : Fin (N l₀), (N l₀ : ℝ)⁻¹ • (Q₁ (qhetFedLocalTraj
          (sg l₀ n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
            (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l₀ i.1
            (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l₀ n) γ le_rfl -
          hierLocalClusterTraj sg Q₁ μ τ γ w₀ (fun l' n' r p ↦ (ωStage r).1 p l' n')
            (fun l' n' r ↦ (ωStage r).2 l' n') l₀ i.1 (Nat.le_of_lt i.isLt)) ((ωStage i).2 l₀ n) +
        μ • ∑ j : Fin γ, g l₀ n (qhetFedLocalTraj (sg l₀ n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ
            w₀ (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l₀ i.1
            (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l₀ n) j.1 (Nat.le_of_lt j.isLt)))
        else 0) + (-(μ • ∑ p : Fin γ, if p.1 < kLoc then (sg l₀ n₀ (qhetFedLocalTraj (sg l₀ n₀)
          μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀ (fun l' n' r p' ↦ (ωStage r).1 p' l' n')
            (fun l' n' r ↦ (ωStage r).2 l' n') l₀ i₀.1 (Nat.le_of_lt i₀.isLt))
          (fun p' ↦ (ωStage i₀).1 p' l₀ n₀) p.1 (Nat.le_of_lt p.isLt)) ((ωStage i₀).1 p l₀ n₀) -
        g l₀ n₀ (qhetFedLocalTraj (sg l₀ n₀) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
            (fun l' n' r p' ↦ (ωStage r).1 p' l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l₀ i₀.1
            (Nat.le_of_lt i₀.isLt)) (fun p' ↦ (ωStage i₀).1 p' l₀ n₀) p.1 (Nat.le_of_lt p.isLt)))
        else 0))‖ ^ 2 ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) ≤
    2 * μ ^ 2 * q₁ * (γ : ℝ) * (N l₀ : ℝ)⁻¹ ^ 2 *
      (∑ n : Fin (N l₀), ∑ i : Fin τ, if i.1 < i₀.1 then ∑ j : Fin γ,
        ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁, ‖g l₀ n (qhetFedLocalTraj (sg l₀ n) μ γ
          (hierLocalClusterTraj sg Q₁ μ τ γ w₀ (fun l' n' r p ↦ (ωStage r).1 p l' n')
            (fun l' n' r ↦ (ωStage r).2 l' n') l₀ i.1 (Nat.le_of_lt i.isLt))
          (fun p ↦ (ωStage i).1 p l₀ n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
        ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) else 0) +
    (i₀ : ℝ) * (N l₀ : ℝ)⁻¹ * μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound +
    μ ^ 2 * (kLoc : ℝ) * varBound := by
  cases τ with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    let ΩStep := HierStageSpace C N γ Ωξ ΩQ₁; let PStep := hierStageMeasure N γ Pξ PQ₁
    let PRest := hlPStage Pξ PQ₁ m γ; let PStage := hlPStage Pξ PQ₁ (m + 1) γ
    let a₁ : ∀ l : Fin C, Fin (N l) → ℝ := fun l _ ↦ if l = l₀ then (N l₀ : ℝ)⁻¹ else 0
    obtain ⟨hM₁_L2, hM₁_le⟩ := integral_hierLocal_stage_martingale_sq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip
      μ (m + 1) γ w₀ i₀.1 i₀.isLt.le a₁
    have ha₁_rew : ∀ i ωStage, (∑ l, ∑ n, a₁ l n • hlRes sg g Q₁ μ (m + 1) γ w₀ l n i ωStage) =
        ∑ n : Fin (N l₀), (N l₀ : ℝ)⁻¹ •
          hlRes sg g Q₁ μ (m + 1) γ w₀ l₀ n i ωStage := fun i ω ↦ by
      rw [Finset.sum_eq_single_of_mem l₀ (Finset.mem_univ _) fun l _ hl ↦ by simp [a₁, hl]]
      simp only [a₁, ↓reduceIte]
    simp_rw [ha₁_rew] at hM₁_L2 hM₁_le
    let M₁ := fun ωStage ↦ ∑ i : Fin (m + 1), if i.1 < i₀.1 then
      ∑ n : Fin (N l₀), (N l₀ : ℝ)⁻¹ • hlRes sg g Q₁ μ (m + 1) γ w₀ l₀ n i ωStage else 0
    let M₂ := fun ωStage ↦ -(μ • ∑ p : Fin γ, if p.1 < kLoc then
      (sg l₀ n₀ (hlVLoc sg Q₁ μ (m + 1) γ w₀ l₀ n₀ i₀ ωStage p) ((ωStage i₀).1 p l₀ n₀) -
       g l₀ n₀ (hlVLoc sg Q₁ μ (m + 1) γ w₀ l₀ n₀ i₀ ωStage p)) else 0)
    have hM₂_L2 : MemLp M₂ 2 PStage := ((memLp_sum_fun (by norm_num) Finset.univ fun p _ ↦ by
      by_cases hp : p.1 < kLoc <;> simp only [hp, ↓reduceIte]
      · exact (memLp_hierLocal_stage_stochGrad Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ (m + 1)
          γ w₀ l₀ n₀ i₀ p).2.sub (memLp_hierLocal_stage_grad Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ (m + 1)
          γ w₀ l₀ n₀ i₀ p).2
      · exact memLp_const 0).const_smul μ).neg
    refine ⟨hM₁_L2, hM₂_L2, ?_⟩
    let eStage := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ΩStep) i₀).trans
      MeasurableEquiv.prodComm
    have hmpStage : MeasurePreserving eStage PStage (PRest.prod PStep) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ PStep) i₀).trans
        Measure.measurePreserving_swap
    obtain ⟨step₀⟩ := nonempty_of_prob PStep
    have hM₁_indep : ∀ (ωRest : Fin m → ΩStep) (step : ΩStep),
        M₁ (eStage.symm (ωRest, step)) = M₁ (eStage.symm (ωRest, step₀)) := fun ωRest step ↦
      Finset.sum_congr rfl fun i _ ↦ by
        split_ifs with hi <;> [exact Finset.sum_congr rfl fun n _ ↦ congrArg ((N l₀ : ℝ)⁻¹ • ·)
          (hlRes_indep_stage sg g Q₁ μ (m + 1) γ w₀ l₀ n i fun r hr ↦ by
            change (@Fin.insertNth m (fun _ ↦ ΩStep) i₀ step ωRest) r =
              (@Fin.insertNth m (fun _ ↦ ΩStep) i₀ step₀ ωRest) r
            rw [insertNth_eq_update i₀ step₀ step ωRest,
              Function.update_of_ne (Fin.ne_of_lt (lt_of_le_of_lt hr hi))]); rfl]
    let M₁Base := fun ωRest ↦ M₁ (eStage.symm (ωRest, step₀))
    let W₀ := fun ωRest ↦ hlWCl sg Q₁ μ (m + 1) γ w₀ (eStage.symm (ωRest, step₀)) l₀ i₀
    let stepDiff := fun w (ξLoc : Fin γ → Ωξ) (p : Fin γ) ↦
      sg l₀ n₀ (qhetFedLocalTraj (sg l₀ n₀) μ γ w ξLoc p.1 p.isLt.le) (ξLoc p) -
      g l₀ n₀ (qhetFedLocalTraj (sg l₀ n₀) μ γ w ξLoc p.1 p.isLt.le)
    have hM₂_rew : ∀ ωRest step, M₂ (eStage.symm (ωRest, step)) = -(μ • ∑ p : Fin γ,
        if p.1 < kLoc then stepDiff (W₀ ωRest) (fun p' ↦ step.1 p' l₀ n₀) p else 0) :=
      fun ωRest step ↦ by
        dsimp only [M₂, stepDiff, hlVLoc, hlWCl, W₀]
        rw [show eStage.symm (ωRest, step) = Function.update (eStage.symm (ωRest, step₀)) i₀ step
            from insertNth_eq_update i₀ step₀ step ωRest,
          hierCluster_update_indep, Function.update_self]
    have hM₂_zero : ∀ ωRest, ∫ step : ΩStep, M₂ (eStage.symm (ωRest, step)) ∂PStep = 0 :=
      fun ωRest ↦ by
        simp_rw [hM₂_rew]
        have hmp_loc : MeasurePreserving (fun step : ΩStep ↦ fun p' : Fin γ ↦ step.1 p' l₀ n₀)
            PStep (Measure.pi fun _ : Fin γ ↦ Pξ l₀ n₀) :=
          (measurePreserving_pi _ _ fun _ ↦ measurePreserving_clusterDevEval N Pξ l₀ n₀).comp
            (by dsimp only [PStep]; rw [hierStageMeasure_def]; exact measurePreserving_fst)
        have hstep_int := fun p : Fin γ ↦ localTraj_step_diff_zero (Pξ l₀ n₀) (hsg l₀ n₀)
          (hg_lip l₀ n₀) μ γ (W₀ ωRest) p
        have hite_int : ∀ p : Fin γ, Integrable (fun ξLoc : Fin γ → Ωξ ↦
            if p.1 < kLoc then stepDiff (W₀ ωRest) ξLoc p else 0)
            (Measure.pi fun _ ↦ Pξ l₀ n₀) := fun p ↦ by
          by_cases hp : p.1 < kLoc <;> simp only [hp, ↓reduceIte] <;>
            [exact (hstep_int p).1; exact integrable_zero _ _ _]
        rw [mp_integral_eq hmp_loc (g := fun ξLoc ↦ -(μ • ∑ p : Fin γ,
              if p.1 < kLoc then stepDiff (W₀ ωRest) ξLoc p else 0))
            ((integrable_finsetSum Finset.univ fun p _ ↦ hite_int p).smul μ |>.neg),
          integral_neg, integral_smul, integral_finsetSum Finset.univ fun p _ ↦ hite_int p,
          Finset.sum_eq_zero fun p _ ↦ by
            by_cases hp : p.1 < kLoc <;> simp only [hp, ↓reduceIte] <;>
              [exact (hstep_int p).2; exact integral_zero _ _], smul_zero, neg_zero]
    rw [← hmpStage.symm.integral_comp eStage.symm.measurableEmbedding,
      show (fun q : (Fin m → ΩStep) × ΩStep ↦ ‖M₁ (eStage.symm q) + M₂ (eStage.symm q)‖ ^ 2) =
        fun q ↦ ‖M₁Base q.1 + (M₂ ∘ ⇑eStage.symm) q‖ ^ 2 from funext fun ⟨ωRest, step⟩ ↦
        congrArg (‖· + M₂ (eStage.symm (ωRest, step))‖ ^ 2) (hM₁_indep ωRest step),
      integral_prod_add_norm_sq (memLp_fst_of_indep eStage hmpStage hM₁_L2 hM₁_indep)
        (hM₂_L2.comp_measurePreserving hmpStage.symm) hM₂_zero,
      show ∫ ωRest : Fin m → ΩStep, ‖M₁Base ωRest‖ ^ 2 ∂PRest = ∫ ωStage, ‖M₁ ωStage‖ ^ 2 ∂PStage
        from by
        rw [← hmpStage.symm.integral_comp eStage.symm.measurableEmbedding,
          show (fun q : (Fin m → ΩStep) × ΩStep ↦ ‖M₁ (eStage.symm q)‖ ^ 2) = fun q ↦
            ‖M₁Base q.1‖ ^ 2 from funext fun ⟨ωRest, step⟩ ↦
            congrArg (‖·‖ ^ 2) (hM₁_indep ωRest step),
          integral_fun_fst (fun ωRest ↦ ‖M₁Base ωRest‖ ^ 2), probReal_univ, one_smul]]
    refine add_le_add (hM₁_le.trans_eq ?_) ?_
    · rw [Finset.sum_eq_single_of_mem l₀ (Finset.mem_univ _) fun l _ hl ↦ by simp [a₁, hl]]
      simp only [a₁, ↓reduceIte]; rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
      have hinv : (N l₀ : ℝ) * (N l₀ : ℝ)⁻¹ ^ 2 = (N l₀ : ℝ)⁻¹ := by
        rw [sq, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n₀.pos.ne'), one_mul]
      rw [show ((i₀.1 : ℕ) : ℝ) = (i₀ : ℝ) from rfl]; congr 1
      · rw [← Finset.mul_sum]; ring
      · rw [← mul_assoc ((N l₀ : ℝ)⁻¹ ^ 2), mul_comm ((N l₀ : ℝ)⁻¹ ^ 2), hinv]; ring
    · have hint_sq :=
        (hM₂_L2.comp_measurePreserving hmpStage.symm).integrable_norm_pow (by norm_num)
      rw [integral_prod _ hint_sq]
      refine (integral_mono hint_sq.integral_prod_left (integrable_const _)
        fun ωRest ↦ ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
      simp only [Function.comp_apply, hM₂_rew, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, PStep, hierStageMeasure_def]
      rw [integral_fun_fst (fun b : Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ ↦ μ ^ 2 *
          ‖∑ p : Fin γ, if p.1 < kLoc then stepDiff (W₀ ωRest) (fun p' ↦ b p' l₀ n₀) p
            else 0‖ ^ 2), probReal_univ, one_smul, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (integral_batch_single_device_sq Pξ hsg hg_lip μ γ
        (W₀ ωRest) l₀ n₀ kLoc hkLoc) (sq_nonneg _)).trans_eq (by ring)

/-- Unified weighted stage update `L^2` and second-moment bound for `Hier-Local-QSGD`. -/
theorem integral_hierLocal_weighted_stage_update_sq (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (a : ∀ l : Fin C, Fin (N l) → ℝ) (ha_nonneg : ∀ l n, 0 ≤ a l n)
    (ha_sum : (∑ l : Fin C, ∑ n : Fin (N l), a l n) = 1) :
    MemLp (fun ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦ ∑ l : Fin C, ∑ n : Fin (N l),
      a l n • ∑ i : Fin τ, Q₁ (qhetFedLocalTraj (sg l n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l i.1
          (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l n) γ le_rfl - hierLocalClusterTraj
          sg Q₁ μ τ γ w₀ (fun l' n' r p ↦ (ωStage r).1 p l' n')
          (fun l' n' r ↦ (ωStage r).2 l' n') l i.1 (Nat.le_of_lt i.isLt)) ((ωStage i).2 l n)) 2
      (Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) ∧
    ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁, ‖∑ l : Fin C, ∑ n : Fin (N l), a l n •
      ∑ i : Fin τ, Q₁ (qhetFedLocalTraj (sg l n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l i.1
          (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l n) γ le_rfl - hierLocalClusterTraj
          sg Q₁ μ τ γ w₀ (fun l' n' r p ↦ (ωStage r).1 p l' n')
          (fun l' n' r ↦ (ωStage r).2 l' n') l i.1 (Nat.le_of_lt i.isLt))
        ((ωStage i).2 l n)‖ ^ 2 ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) ≤
    2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * (∑ l : Fin C, ∑ n : Fin (N l), a l n * ∑ i : Fin τ,
      ∑ j : Fin γ, ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
        ‖g l n (qhetFedLocalTraj (sg l n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
            (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l i.1
            (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
        ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁)) +
    4 * μ ^ 2 * q₁ * (γ : ℝ) * (∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 * ∑ i : Fin τ,
      ∑ j : Fin γ, ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
        ‖g l n (qhetFedLocalTraj (sg l n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
            (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l i.1
            (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
        ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁)) +
    2 * (τ : ℝ) * μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound *
      (∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2) := by
  let PStage := hlPStage Pξ PQ₁ τ γ
  let U := fun ωStage ↦ ∑ l : Fin C, ∑ n : Fin (N l), a l n • ∑ i : Fin τ,
    Q₁ (qhetFedLocalTraj (sg l n) μ γ (hlWCl sg Q₁ μ τ γ w₀ ωStage l i)
        (fun p ↦ (ωStage i).1 p l n) γ le_rfl - hlWCl sg Q₁ μ τ γ w₀ ωStage l i)
      ((ωStage i).2 l n)
  let D := fun ωStage ↦ -(μ • ∑ l : Fin C, ∑ n : Fin (N l), a l n • ∑ i : Fin τ, ∑ j : Fin γ,
    g l n (hlVLoc sg Q₁ μ τ γ w₀ l n i ωStage j))
  let M := fun ωStage ↦
    ∑ i : Fin τ, ∑ l : Fin C, ∑ n : Fin (N l), a l n • hlRes sg g Q₁ μ τ γ w₀ l n i ωStage
  have hU_L2 : MemLp U 2 PStage := memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦
    memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦ (memLp_sum_fun (by norm_num) Finset.univ
      fun i _ ↦ (memLp_hierLocal_stage_quantized Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀
        l n i).2).const_smul (a l n)
  have hD_L2 : MemLp D 2 PStage := ((memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦
    memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦ (memLp_sum_fun (by norm_num) Finset.univ
      fun i _ ↦ memLp_sum_fun (by norm_num) Finset.univ fun j _ ↦ (memLp_hierLocal_stage_grad
        Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀ l n i j).2).const_smul (a l n)).const_smul μ).neg
  obtain ⟨hM_L2_ite, hM_le⟩ :=
    integral_hierLocal_stage_martingale_sq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀ τ le_rfl a
  have hM_L2 : MemLp M 2 PStage := by simpa only [M, Fin.isLt, ↓reduceIte] using hM_L2_ite
  have hU_eq : ∀ ωStage, U ωStage = D ωStage + M ωStage := fun ωStage ↦ by
    have hM : M ωStage = U ωStage + μ • ∑ l, ∑ n, a l n • ∑ i, ∑ j,
        g l n (hlVLoc sg Q₁ μ τ γ w₀ l n i ωStage j) := by
      dsimp only [M, U, hlRes]; simp_rw [smul_add, Finset.sum_add_distrib]; congr 1
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦
          Finset.sum_comm.trans (Finset.sum_congr rfl fun n _ ↦ Finset.smul_sum.symm)
      · rw [Finset.sum_comm, Finset.smul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm, Finset.smul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.smul_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
    dsimp only [D]; rw [hM]; abel
  refine ⟨hU_L2, ?_⟩
  have h2D := (hD_L2.integrable_norm_pow (by norm_num)).const_mul 2
  have h2M := (hM_L2.integrable_norm_pow (by norm_num)).const_mul 2
  have hmono := (integral_mono (hU_L2.integrable_norm_pow (by norm_num)) (h2D.add h2M) fun ω ↦
    hU_eq ω ▸ sq_norm_add_le (D ω) (M ω)).trans_eq
    ((integral_add h2D h2M).trans (by rw [integral_const_mul, integral_const_mul]))
  have hint_g : ∀ l n i j, Integrable (fun ωStage ↦
      ‖g l n (hlVLoc sg Q₁ μ τ γ w₀ l n i ωStage j)‖ ^ 2) PStage := fun l n i j ↦
    (memLp_hierLocal_stage_grad Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀
      l n i j).2.integrable_norm_pow (by norm_num)
  have hint_n : ∀ l n, Integrable (fun ωStage ↦ a l n * ∑ i : Fin τ, ∑ j : Fin γ,
      ‖g l n (hlVLoc sg Q₁ μ τ γ w₀ l n i ωStage j)‖ ^ 2) PStage := fun l n ↦
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_g l n i j).const_mul (a l n)
  have hD_bound : ∫ ωStage, ‖D ωStage‖ ^ 2 ∂PStage ≤ μ ^ 2 * (τ : ℝ) * (γ : ℝ) *
      ∑ l : Fin C, ∑ n : Fin (N l), a l n * ∑ i : Fin τ, ∑ j : Fin γ,
        ∫ ωStage, ‖g l n (hlVLoc sg Q₁ μ τ γ w₀ l n i ωStage j)‖ ^ 2 ∂PStage :=
    (integral_mono (hD_L2.integrable_norm_pow (by norm_num)) ((integrable_finsetSum Finset.univ
      fun l _ ↦ integrable_finsetSum Finset.univ fun n _ ↦ hint_n l n).const_mul
      (μ ^ 2 * ((τ : ℝ) * (γ : ℝ)))) fun ωStage ↦ by
        dsimp only [D]
        rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc (μ ^ 2)]
        refine mul_le_mul_of_nonneg_left
          ((sq_norm_weighted_nested_sum_le a ha_nonneg ha_sum _).trans ?_) (sq_nonneg _)
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [← mul_assoc, mul_comm ((τ : ℝ) * (γ : ℝ)) (a l n), mul_assoc]
        refine mul_le_mul_of_nonneg_left ((sq_norm_fin_sum_le τ _).trans ?_) (ha_nonneg l n)
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) τ)
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ sq_norm_fin_sum_le γ _).trans_eq (by
      rw [integral_const_mul, ← mul_assoc (μ ^ 2), integral_finsetSum Finset.univ fun l _ ↦
        integrable_finsetSum Finset.univ fun n _ ↦ hint_n l n]
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ (integral_finsetSum Finset.univ fun n _ ↦
        hint_n l n).trans (Finset.sum_congr rfl fun n _ ↦ by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hint_g l n i j]
          exact congrArg (a l n * ·) (Finset.sum_congr rfl fun i _ ↦
            integral_finsetSum Finset.univ fun j _ ↦ hint_g l n i j)))
  have hM_bound : ∫ ωStage, ‖M ωStage‖ ^ 2 ∂PStage ≤ 2 * μ ^ 2 * q₁ * (γ : ℝ) *
      (∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 * ∑ i : Fin τ, ∑ j : Fin γ,
        ∫ ωStage, ‖g l n (hlVLoc sg Q₁ μ τ γ w₀ l n i ωStage j)‖ ^ 2 ∂PStage) +
      (τ : ℝ) * μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound *
        ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 := by
    simp only [Fin.isLt, ↓reduceIte] at hM_le; refine hM_le.trans_eq ?_
    dsimp only [PStage, hlPStage, hlVLoc, hlWCl]; simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1 <;>
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  exact (hmono.trans (add_le_add (mul_le_mul_of_nonneg_left hD_bound (by norm_num))
    (mul_le_mul_of_nonneg_left hM_bound (by norm_num)))).trans_eq (by ring)

end

end Papers.arxiv_2403_01540
