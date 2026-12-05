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
import Papers.arxiv_2403_01540.QHetFedRoundExpectation

/-!
# Stage Expectation, Residual Martingale, and One-Round Update for `Hier-Local-QSGD`

Establishes prefix independence, joint strong measurability, and `MemLp 2` regularity for
stage-local trajectories, gradients, stochastic gradients, and quantized updates of
`Hier-Local-QSGD`, together with stage-level unbiasedness, conditional zero-mean residuals,
and the exact one-round expected update `integral_hierLocalRoundAt_sub`.

From `IEEEIoTJournal_QHetFed.tex` (`arXiv:2403.01540v1`),
Section III (`Algorithm 2`, `Lemma 1`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2403_01540

/-! ### Prefix independence for stage-local trajectories -/

section StageLocalIndep

variable {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
  (sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
  (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)) (μ : ℝ) (τ γ : ℕ)
  (w₀ : EuclideanSpace ℝ (Fin d)) (l : Fin C) (n : Fin (N l)) (i : Fin τ) (k : ℕ) (hk : k ≤ γ)
  (ω₁ ω₂ : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁)

/-- Stage-`i`, step-`k` local iterate of `Hier-Local-QSGD` depends only on stages `r ≤ i`. -/
theorem hierLocalLocalTraj_indep_stage (hprev : ∀ r : Fin τ, r.1 ≤ i.1 → ω₁ r = ω₂ r) :
    qhetFedLocalTraj (sg l n) μ γ
      (hierLocalClusterTraj sg Q₁ μ τ γ w₀
        (fun l' n' r p ↦ (ω₁ r).1 p l' n') (fun l' n' r ↦ (ω₁ r).2 l' n')
        l i.1 (Nat.le_of_lt i.isLt))
      (fun p ↦ (ω₁ i).1 p l n) k hk =
    qhetFedLocalTraj (sg l n) μ γ
      (hierLocalClusterTraj sg Q₁ μ τ γ w₀
        (fun l' n' r p ↦ (ω₂ r).1 p l' n') (fun l' n' r ↦ (ω₂ r).2 l' n')
        l i.1 (Nat.le_of_lt i.isLt))
      (fun p ↦ (ω₂ i).1 p l n) k hk := by
  have hw := congrFun (hierLocalClusterTraj_indep sg Q₁ μ τ γ w₀ i.1 (Nat.le_of_lt i.isLt) ω₁ ω₂
    fun r hr ↦ hprev r hr.le) l
  rw [hw, hprev i le_rfl]

/-- Stage-`i`, step-`k` local iterate of `Hier-Local-QSGD` depends only on stages `r < i` and
stage-`i` local steps `p < k`. -/
theorem hierLocalLocalTraj_indep_step (hprev : ∀ r : Fin τ, r.1 < i.1 → ω₁ r = ω₂ r)
    (hloc : ∀ p : Fin γ, p.1 < k → (ω₁ i).1 p l n = (ω₂ i).1 p l n) :
    qhetFedLocalTraj (sg l n) μ γ
      (hierLocalClusterTraj sg Q₁ μ τ γ w₀
        (fun l' n' r p ↦ (ω₁ r).1 p l' n') (fun l' n' r ↦ (ω₁ r).2 l' n')
        l i.1 (Nat.le_of_lt i.isLt))
      (fun p ↦ (ω₁ i).1 p l n) k hk =
    qhetFedLocalTraj (sg l n) μ γ
      (hierLocalClusterTraj sg Q₁ μ τ γ w₀
        (fun l' n' r p ↦ (ω₂ r).1 p l' n') (fun l' n' r ↦ (ω₂ r).2 l' n')
        l i.1 (Nat.le_of_lt i.isLt))
      (fun p ↦ (ω₂ i).1 p l n) k hk := by
  have hw := congrFun (hierLocalClusterTraj_indep sg Q₁ μ τ γ w₀ i.1 (Nat.le_of_lt i.isLt) ω₁ ω₂
    hprev) l
  rw [hw]; exact qhetFedLocalTraj_indep (sg l n) μ γ _ k hk _ _ hloc

end StageLocalIndep

/-! ### Private measurability, `MemLp 2`, and Fubini helpers -/

section PrivateHelpers

private lemma mp_integral_eq {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → E} (hg : Integrable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  have h := integral_map hf.measurable.aemeasurable (hf.map_eq ▸ hg.aestronglyMeasurable)
  rw [hf.map_eq] at h; exact h.symm

private lemma memLp_prod_clusterDev {Ω₀ Ω E : Type*} {C : ℕ} {N : Fin C → ℕ}
    {mΩ₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω} {P₀ : Measure Ω₀}
    {P : ∀ l : Fin C, Fin (N l) → Measure Ω} [IsProbabilityMeasure P₀]
    [∀ l n, IsProbabilityMeasure (P l n)] [NormedAddCommGroup E] (l : Fin C) (n : Fin (N l))
    {f : Ω₀ × Ω → E} (hf_meas : StronglyMeasurable f) (hf_L2 : MemLp f 2 (P₀.prod (P l n))) :
    StronglyMeasurable (fun z : Ω₀ × (∀ l' : Fin C, Fin (N l') → Ω) ↦ f (z.1, z.2 l n)) ∧
    MemLp (fun z : Ω₀ × (∀ l' : Fin C, Fin (N l') → Ω) ↦ f (z.1, z.2 l n)) 2
      (P₀.prod (Measure.pi fun l' ↦ Measure.pi fun n' ↦ P l' n')) := by
  have hmp := (MeasurePreserving.id P₀).prod (measurePreserving_clusterDevEval N P l n)
  exact ⟨hf_meas.comp_measurable hmp.measurable, hf_L2.comp_measurePreserving hmp⟩

private lemma memLp_fst_of_indep {Ω Ω₁ Ω₂ E : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂} {P : Measure Ω} {P₁ : Measure Ω₁}
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [NormedAddCommGroup E]
    (e : Ω ≃ᵐ Ω₁ × Ω₂) (he : MeasurePreserving e P (P₁.prod P₂)) {f : Ω → E}
    (hf_meas : StronglyMeasurable f) (hf_L2 : MemLp f 2 P) (u₀ : Ω₂)
    (hconst : ∀ x u, f (e.symm (x, u)) = f (e.symm (x, u₀))) :
    StronglyMeasurable (fun x : Ω₁ ↦ f (e.symm (x, u₀))) ∧
      MemLp (fun x : Ω₁ ↦ f (e.symm (x, u₀))) 2 P₁ := by
  have hg_meas : StronglyMeasurable (fun x : Ω₁ ↦ f (e.symm (x, u₀))) :=
    hf_meas.comp_measurable (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  refine ⟨hg_meas, (memLp_two_iff_integrable_sq_norm hg_meas.aestronglyMeasurable).2 ?_⟩
  have hsq := (hf_L2.comp_measurePreserving he.symm).integrable_norm_pow (by norm_num)
  rw [show (fun q : Ω₁ × Ω₂ ↦ ‖(f ∘ ⇑e.symm) q‖ ^ 2) =
      fun q : Ω₁ × Ω₂ ↦ ‖f (e.symm (q.1, u₀))‖ ^ 2 from
    funext fun ⟨x, u⟩ ↦ by dsimp only [Function.comp_apply]; rw [hconst x u]] at hsq
  exact hsq.of_comp_fst (IsProbabilityMeasure.ne_zero P₂)

private lemma memLp_grad_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hg_lip : ∀ w₁ w₂, ‖g w₁ - g w₂‖ ≤ L * ‖w₁ - w₂‖)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : StronglyMeasurable X) (hX_L2 : MemLp X 2 P) :
    StronglyMeasurable (fun ω ↦ g (X ω)) ∧ MemLp (fun ω ↦ g (X ω)) 2 P := by
  have hmeas : StronglyMeasurable (fun ω ↦ g (X ω)) :=
    (LipschitzWith.of_dist_le' fun w₁ w₂ ↦ by
      simpa only [dist_eq_norm] using hg_lip w₁ w₂).continuous.comp_stronglyMeasurable hX_meas
  refine ⟨hmeas, (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr ?_⟩
  refine ((integrable_const (2 * ‖g 0‖ ^ 2)).add
      ((hX_L2.integrable_norm_pow (by norm_num)).const_mul (2 * L ^ 2))).mono'
    ((continuous_norm.pow 2).comp_aestronglyMeasurable hmeas.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply]
  have h1 : ‖g (X ω)‖ ≤ ‖g 0‖ + ‖g (X ω) - g 0‖ := by
    simpa using norm_add_le (g 0) (g (X ω) - g 0)
  have h2 := pow_le_pow_left₀ (norm_nonneg _)
    (h1.trans (add_le_add le_rfl (by simpa using hg_lip (X ω) 0))) 2
  nlinarith [sq_nonneg (‖g 0‖ - L * ‖X ω‖)]

private lemma localTraj_step_memLp_and_integral {d : ℕ} {Ωξ : Type*} [MeasurableSpace Ωξ]
    (Pξ : Measure Ωξ) [IsProbabilityMeasure Pξ]
    {sg : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {varBound L : ℝ}
    (hsg : IsUnbiasedStochGrad Pξ sg g varBound)
    (hg_lip : ∀ w₁ w₂, ‖g w₁ - g w₂‖ ≤ L * ‖w₁ - w₂‖) (μ : ℝ) (m : ℕ)
    (wStart : EuclideanSpace ℝ (Fin d)) (j : Fin (m + 1)) :
    MemLp (fun ξLoc : Fin (m + 1) → Ωξ ↦
      sg (qhetFedLocalTraj sg μ (m + 1) wStart ξLoc j.1 (Nat.le_of_lt j.isLt)) (ξLoc j)) 2
      (Measure.pi fun _ : Fin (m + 1) ↦ Pξ) ∧
    ∫ ξLoc : Fin (m + 1) → Ωξ,
      sg (qhetFedLocalTraj sg μ (m + 1) wStart ξLoc j.1 (Nat.le_of_lt j.isLt)) (ξLoc j)
      ∂(Measure.pi fun _ : Fin (m + 1) ↦ Pξ) =
    ∫ ξLoc : Fin (m + 1) → Ωξ,
      g (qhetFedLocalTraj sg μ (m + 1) wStart ξLoc j.1 (Nat.le_of_lt j.isLt))
      ∂(Measure.pi fun _ : Fin (m + 1) ↦ Pξ) := by
  obtain ⟨hX_meas, hX_L2⟩ :=
    memLp_qhetFedLocalTraj Pξ hsg hg_lip μ (m + 1) wStart j.1 (Nat.le_of_lt j.isLt)
  have hX_indep : ∀ ξLoc u, qhetFedLocalTraj sg μ (m + 1) wStart (Function.update ξLoc j u)
      j.1 (Nat.le_of_lt j.isLt) = qhetFedLocalTraj sg μ (m + 1) wStart ξLoc j.1
      (Nat.le_of_lt j.isLt) := fun ξLoc u ↦ qhetFedLocalTraj_indep sg μ (m + 1) wStart j.1
    (Nat.le_of_lt j.isLt) _ _ fun _ hp ↦ Function.update_of_ne (Fin.ne_of_lt hp) u ξLoc
  have hcomp := memLp_comp_fin_step (a := 2 * ‖g 0‖ ^ 2 + varBound) (b := 2 * L ^ 2) j
    hX_meas hX_L2 hX_indep hsg.2.1
    (fun w ↦ (memLp_and_sq_norm_stochGrad hsg w).1.integrable_norm_pow (by norm_num))
    (add_nonneg (by positivity) hsg.1) (by positivity) fun w ↦ by
      have h1 : ‖g w‖ ≤ ‖g 0‖ + ‖g w - g 0‖ := by simpa using norm_add_le (g 0) (g w - g 0)
      have h2 := pow_le_pow_left₀ (norm_nonneg _)
        (h1.trans (add_le_add le_rfl (by simpa using hg_lip w 0))) 2
      nlinarith [sq_nonneg (‖g 0‖ - L * ‖w‖), (memLp_and_sq_norm_stochGrad hsg w).2]
  exact ⟨hcomp.2, integral_comp_fin_step j hX_indep (hcomp.2.integrable one_le_two) hsg.2.2.2.2.1⟩

private lemma insertNth_eq_update {m : ℕ} {Ω : Type*} (kFin : Fin (m + 1)) (u₀ u : Ω)
    (ωRest : Fin m → Ω) : @Fin.insertNth m (fun _ ↦ Ω) kFin u ωRest =
      Function.update (@Fin.insertNth m (fun _ ↦ Ω) kFin u₀ ωRest) kFin u := by
  ext r; rcases eq_or_ne r kFin with rfl | hr <;> [simp;
    (obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr; simp [Fin.succAbove_ne kFin j])]

private lemma insertNth_succAbove_eq_update {m : ℕ} {Ω : Type*} (kFin : Fin (m + 1)) (u : Ω)
    (ω : Fin (m + 1) → Ω) : @Fin.insertNth m (fun _ ↦ Ω) kFin u
      (fun j ↦ ω (kFin.succAbove j)) = Function.update ω kFin u := by
  ext r; rcases eq_or_ne r kFin with rfl | hr <;> [simp;
    (obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr; simp [Fin.succAbove_ne kFin j])]

private lemma integrable_condExp_fin_step {m : ℕ} {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (kFin : Fin (m + 1)) {X : (Fin (m + 1) → Ω) → E₁}
    (hX_indep : ∀ ω u, X (Function.update ω kFin u) = X ω) {K : E₁ → Ω → E₂}
    (hint : Integrable (fun ω : Fin (m + 1) → Ω ↦ K (X ω) (ω kFin))
      (Measure.pi fun _ : Fin (m + 1) ↦ P)) :
    Integrable (fun ω : Fin (m + 1) → Ω ↦ ∫ u : Ω, K (X ω) u ∂P)
      (Measure.pi fun _ : Fin (m + 1) ↦ P) := by
  obtain ⟨u₀⟩ := nonempty_of_prob P
  let eSplit :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) kFin).trans MeasurableEquiv.prodComm
  have hmpSplit : MeasurePreserving eSplit (Measure.pi fun _ : Fin (m + 1) ↦ P)
      ((Measure.pi fun _ : Fin m ↦ P).prod P) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ P) kFin).trans
      Measure.measurePreserving_swap
  let baseX : (Fin m → Ω) → E₁ := fun ωRest ↦ X (@Fin.insertNth m (fun _ ↦ Ω) kFin u₀ ωRest)
  have hint_prod : Integrable (fun w : (Fin m → Ω) × Ω ↦ K (baseX w.1) w.2)
      ((Measure.pi fun _ : Fin m ↦ P).prod P) := by
    rw [show (fun w : (Fin m → Ω) × Ω ↦ K (baseX w.1) w.2) =
        fun w ↦ K (X (eSplit.symm w)) (eSplit.symm w kFin) from funext fun ⟨ωRest, u⟩ ↦ by
      change K (X (@Fin.insertNth m (fun _ ↦ Ω) kFin u₀ ωRest)) u =
        K (X (@Fin.insertNth m (fun _ ↦ Ω) kFin u ωRest))
          ((@Fin.insertNth m (fun _ ↦ Ω) kFin u ωRest) kFin)
      rw [insertNth_eq_update kFin u₀ u ωRest, hX_indep, Function.update_self]]
    exact hmpSplit.symm.integrable_comp_of_integrable hint
  rw [show (fun ω : Fin (m + 1) → Ω ↦ ∫ u : Ω, K (X ω) u ∂P) =
      (fun ωRest : Fin m → Ω ↦ ∫ u : Ω, K (baseX ωRest) u ∂P) ∘ (fun ω ↦ (eSplit ω).1) from
    funext fun ω ↦ by
      change ∫ u : Ω, K (X ω) u ∂P = ∫ u : Ω, K (X (@Fin.insertNth m (fun _ ↦ Ω) kFin u₀
        (fun j ↦ ω (kFin.succAbove j)))) u ∂P
      rw [insertNth_succAbove_eq_update kFin u₀ ω, hX_indep]]
  exact (measurePreserving_fst.comp hmpSplit).integrable_comp_of_integrable
    hint_prod.integral_prod_left

private lemma hierCluster_update_indep {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    (sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)) (μ : ℝ) {τ γ : ℕ}
    (w₀ : EuclideanSpace ℝ (Fin d)) (l : Fin C) (i : Fin τ)
    (ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) (step : HierStageSpace C N γ Ωξ ΩQ₁) :
    hierLocalClusterTraj sg Q₁ μ τ γ w₀
      (fun l' n' r p ↦ ((Function.update ωStage i step) r).1 p l' n')
      (fun l' n' r ↦ ((Function.update ωStage i step) r).2 l' n') l i.1 (Nat.le_of_lt i.isLt) =
    hierLocalClusterTraj sg Q₁ μ τ γ w₀ (fun l' n' r p ↦ (ωStage r).1 p l' n')
      (fun l' n' r ↦ (ωStage r).2 l' n') l i.1 (Nat.le_of_lt i.isLt) :=
  congrFun (hierLocalClusterTraj_indep sg Q₁ μ τ γ w₀ i.1 (Nat.le_of_lt i.isLt) _ _
    fun _ hr ↦ Function.update_of_ne (Fin.ne_of_lt hr) step ωStage) l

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

private lemma memLp_hierCluster_coord (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (l : Fin C)
    (k : ℕ) (hk : k ≤ τ) :
    StronglyMeasurable (fun ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦
      hierLocalClusterTraj sg Q₁ μ τ γ w₀
        (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l k hk) ∧
    MemLp (fun ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦
      hierLocalClusterTraj sg Q₁ μ τ γ w₀
        (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l k hk) 2
      (Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) := by
  obtain ⟨hm, hL2⟩ := memLp_hierLocalClusterTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀ k hk
  have hc := (continuous_apply l).comp_stronglyMeasurable hm
  exact ⟨hc, hL2.mono hc.aestronglyMeasurable (Eventually.of_forall fun ωStage ↦
    norm_le_pi_norm (fun l' ↦ hierLocalClusterTraj sg Q₁ μ τ γ w₀
      (fun l'' n' r p ↦ (ωStage r).1 p l'' n') (fun l'' n' r ↦ (ωStage r).2 l'' n') l' k hk) l)⟩

/-! ### Measurability and `MemLp 2` regularity on `PStage` -/

/-- Stage-`i`, step-`k` local iterate of `Hier-Local-QSGD` is strongly measurable and `MemLp 2`
on `Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁`. -/
theorem memLp_hierLocalLocalTraj (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (l : Fin C)
    (n : Fin (N l)) (i : Fin τ) (k : ℕ) (hk : k ≤ γ) :
    StronglyMeasurable (fun ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦
      qhetFedLocalTraj (sg l n) μ γ
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt))
        (fun p ↦ (ωStage i).1 p l n) k hk) ∧
    MemLp (fun ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦
      qhetFedLocalTraj (sg l n) μ γ
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt))
        (fun p ↦ (ωStage i).1 p l n) k hk) 2
      (Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) := by
  cases τ with
  | zero => exact Fin.elim0 i
  | succ m =>
    let ΩStep := HierStageSpace C N γ Ωξ ΩQ₁; let PStep := hierStageMeasure N γ Pξ PQ₁
    let PRest : Measure (Fin m → ΩStep) := Measure.pi fun _ : Fin m ↦ PStep
    let ePi := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ΩStep) i).trans
      MeasurableEquiv.prodComm
    have hmpPi : MeasurePreserving ePi (Measure.pi fun _ : Fin (m + 1) ↦ PStep)
        (PRest.prod PStep) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ PStep) i).trans
        Measure.measurePreserving_swap
    obtain ⟨step₀⟩ := nonempty_of_prob PStep
    obtain ⟨hw_meas, hw_L2⟩ := memLp_hierCluster_coord Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ (m + 1) γ w₀
      l i.1 (Nat.le_of_lt i.isLt)
    let wCl : (Fin (m + 1) → ΩStep) → EuclideanSpace ℝ (Fin d) := fun ωStage ↦
      hierLocalClusterTraj sg Q₁ μ (m + 1) γ w₀ (fun l' n' r p ↦ (ωStage r).1 p l' n')
        (fun l' n' r ↦ (ωStage r).2 l' n') l i.1 (Nat.le_of_lt i.isLt)
    obtain ⟨hW_meas, hW_L2⟩ :=
      memLp_fst_of_indep ePi hmpPi hw_meas hw_L2 step₀ fun ωRest step ↦ by
        change wCl (@Fin.insertNth m (fun _ ↦ ΩStep) i step ωRest) =
          wCl (@Fin.insertNth m (fun _ ↦ ΩStep) i step₀ ωRest)
        dsimp only [wCl]
        rw [insertNth_eq_update i step₀ step ωRest, hierCluster_update_indep sg Q₁ μ w₀ l i]
    obtain ⟨hloc_meas, hloc_L2⟩ := memLp_qhetFedLocalTraj_comp (Pξ l n) (hsg l n) (hg_lip l n)
      μ γ k hk hW_meas hW_L2
    have hmp_step : MeasurePreserving (fun step : ΩStep ↦ fun p : Fin γ ↦ step.1 p l n) PStep
        (Measure.pi fun _ : Fin γ ↦ Pξ l n) :=
      (measurePreserving_pi _ _ fun _ ↦ measurePreserving_clusterDevEval N Pξ l n).comp
        (by dsimp only [PStep]; rw [hierStageMeasure_def]; exact measurePreserving_fst)
    have hmpAll := ((MeasurePreserving.id PRest).prod hmp_step).comp hmpPi
    rw [show (fun ωStage : Fin (m + 1) → ΩStep ↦
          qhetFedLocalTraj (sg l n) μ γ (wCl ωStage) (fun p ↦ (ωStage i).1 p l n) k hk) =
        (fun z : (Fin m → ΩStep) × (Fin γ → Ωξ) ↦
          qhetFedLocalTraj (sg l n) μ γ (wCl (ePi.symm (z.1, step₀))) z.2 k hk) ∘
          (fun ωStage ↦ (fun r ↦ ωStage (i.succAbove r),
            fun p : Fin γ ↦ (ωStage i).1 p l n)) from funext fun ωStage ↦ by
      dsimp only [Function.comp_apply]
      rw [show wCl ωStage = wCl (ePi.symm (fun r ↦ ωStage (i.succAbove r), step₀)) from by
        change wCl ωStage =
          wCl (@Fin.insertNth m (fun _ ↦ ΩStep) i step₀ (fun r ↦ ωStage (i.succAbove r)))
        rw [insertNth_succAbove_eq_update i step₀ ωStage]
        exact (hierCluster_update_indep sg Q₁ μ w₀ l i ωStage step₀).symm]]
    exact ⟨hloc_meas.comp_measurable hmpAll.measurable, hloc_L2.comp_measurePreserving hmpAll⟩

/-- Exact gradient `g l n` evaluated along the stage-`i`, step-`j` local iterate of
`Hier-Local-QSGD` is strongly measurable and `MemLp 2` on `PStage`. -/
theorem memLp_hierLocal_stage_grad (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (l : Fin C)
    (n : Fin (N l)) (i : Fin τ) (j : Fin γ) :
    StronglyMeasurable (fun ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦
      g l n (qhetFedLocalTraj (sg l n) μ γ
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt))
        (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))) ∧
    MemLp (fun ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦
      g l n (qhetFedLocalTraj (sg l n) μ γ
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt))
        (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))) 2
      (Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) := by
  obtain ⟨hv_meas, hv_L2⟩ := memLp_hierLocalLocalTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀ l n i
    j.1 (Nat.le_of_lt j.isLt)
  exact memLp_grad_comp (hg_lip l n) hv_meas hv_L2

/-- Stochastic gradient `sg l n` evaluated at the stage-`i`, step-`j` local iterate and fresh
mini-batch `(ωStage i).1 j l n` is strongly measurable and `MemLp 2` on `PStage`. -/
theorem memLp_hierLocal_stage_stochGrad (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (l : Fin C)
    (n : Fin (N l)) (i : Fin τ) (j : Fin γ) :
    StronglyMeasurable (fun ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦
      sg l n (qhetFedLocalTraj (sg l n) μ γ
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt))
        (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt)) ((ωStage i).1 j l n)) ∧
    MemLp (fun ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦
      sg l n (qhetFedLocalTraj (sg l n) μ γ
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt))
        (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt)) ((ωStage i).1 j l n)) 2
      (Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) := by
  cases τ with
  | zero => exact Fin.elim0 i
  | succ m₁ =>
    cases γ with
    | zero => exact Fin.elim0 j
    | succ m₂ =>
      let ΩStep := HierStageSpace C N (m₂ + 1) Ωξ ΩQ₁
      let PBatchStep := Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
      let PU₁ := Measure.pi fun l' ↦ Measure.pi fun _ : Fin (N l') ↦ PQ₁
      let PStep := hierStageMeasure N (m₂ + 1) Pξ PQ₁
      let PRStage := Measure.pi fun _ : Fin m₁ ↦ PStep
      let PRBatch := Measure.pi fun _ : Fin m₂ ↦ PBatchStep
      let eStage := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m₁ + 1) ↦ ΩStep) i).trans
        MeasurableEquiv.prodComm
      let eBatch := (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (m₂ + 1) ↦ ∀ l' : Fin C, Fin (N l') → Ωξ) j).trans MeasurableEquiv.prodComm
      let eStep := (eBatch.prodCongr
        (MeasurableEquiv.refl (∀ l' : Fin C, Fin (N l') → ΩQ₁))).trans MeasurableEquiv.prodAssoc
      let eFull := (eStage.trans ((MeasurableEquiv.refl _).prodCongr eStep)).trans
        MeasurableEquiv.prodAssoc.symm
      have hmpStep : MeasurePreserving eStep PStep (PRBatch.prod (PBatchStep.prod PU₁)) := by
        dsimp only [PStep]; rw [hierStageMeasure_def]
        exact (((measurePreserving_piFinSuccAbove (fun _ : Fin (m₂ + 1) ↦ PBatchStep) j).trans
          Measure.measurePreserving_swap).prod (MeasurePreserving.id PU₁)).trans
          (measurePreserving_prodAssoc PRBatch PBatchStep PU₁)
      have hmpFull : MeasurePreserving eFull (Measure.pi fun _ : Fin (m₁ + 1) ↦ PStep)
          ((PRStage.prod PRBatch).prod (PBatchStep.prod PU₁)) :=
        (((measurePreserving_piFinSuccAbove (fun _ : Fin (m₁ + 1) ↦ PStep) i).trans
          Measure.measurePreserving_swap).trans
          ((MeasurePreserving.id PRStage).prod hmpStep)).trans
          (measurePreserving_prodAssoc PRStage PRBatch (PBatchStep.prod PU₁)).symm
      obtain ⟨b₀⟩ := nonempty_of_prob PBatchStep; obtain ⟨u₀⟩ := nonempty_of_prob PU₁
      obtain ⟨hv_meas, hv_L2⟩ := memLp_hierLocalLocalTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ (m₁ + 1)
        (m₂ + 1) w₀ l n i j.1 (Nat.le_of_lt j.isLt)
      let V : (Fin (m₁ + 1) → ΩStep) → EuclideanSpace ℝ (Fin d) := fun ωStage ↦
        qhetFedLocalTraj (sg l n) μ (m₂ + 1) (hierLocalClusterTraj sg Q₁ μ (m₁ + 1) (m₂ + 1) w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt)
      have hV_eq : ∀ z y, V (eFull.symm (z, y)) = V (eFull.symm (z, (b₀, u₀))) :=
        fun ⟨ωRest, bRest⟩ ⟨bJ, u⟩ ↦ by
          change V (@Fin.insertNth m₁ (fun _ ↦ ΩStep) i (@Fin.insertNth m₂
              (fun _ ↦ ∀ l' : Fin C, Fin (N l') → Ωξ) j bJ bRest, u) ωRest) =
            V (@Fin.insertNth m₁ (fun _ ↦ ΩStep) i (@Fin.insertNth m₂
              (fun _ ↦ ∀ l' : Fin C, Fin (N l') → Ωξ) j b₀ bRest, u₀) ωRest)
          dsimp only [V]
          rw [insertNth_eq_update i _ _ ωRest, hierCluster_update_indep sg Q₁ μ w₀ l i]
          refine qhetFedLocalTraj_indep (sg l n) μ (m₂ + 1) _ j.1 (Nat.le_of_lt j.isLt) _ _
            fun p hp ↦ ?_
          rw [Function.update_self, Fin.insertNth_apply_same (α := fun _ ↦ ΩStep)]; dsimp only
          rw [insertNth_eq_update j b₀ bJ bRest, Function.update_of_ne (Fin.ne_of_lt hp)]
      obtain ⟨hXBase_meas, hXBase_L2⟩ :=
        memLp_fst_of_indep eFull hmpFull hv_meas hv_L2 (b₀, u₀) hV_eq
      obtain ⟨hsg_meas, hsg_L2⟩ := memLp_stochGrad_comp (P₀ := PRStage.prod PRBatch)
        (hsg l n) (hg_lip l n) hXBase_meas hXBase_L2
      have hmpAll := ((MeasurePreserving.id (PRStage.prod PRBatch)).prod
        ((measurePreserving_clusterDevEval N Pξ l n).comp measurePreserving_fst)).comp hmpFull
      rw [show (fun ωStage : Fin (m₁ + 1) → ΩStep ↦ sg l n (V ωStage) ((ωStage i).1 j l n)) =
          (fun q : ((Fin m₁ → ΩStep) × (Fin m₂ → _)) × Ωξ ↦
            sg l n (V (eFull.symm (q.1, (b₀, u₀)))) q.2) ∘
            ((fun w ↦ (w.1, w.2.1 l n)) ∘ eFull) from funext fun ωStage ↦ by
        dsimp only [Function.comp_apply]
        rw [show V (eFull.symm ((eFull ωStage).1, (b₀, u₀))) = V ωStage from by
          rw [← hV_eq (eFull ωStage).1 (eFull ωStage).2, eFull.symm_apply_apply]]; rfl]
      exact ⟨hsg_meas.comp_measurable hmpAll.measurable, hsg_L2.comp_measurePreserving hmpAll⟩

/-- Stage-`i` quantized edge update `Q₁ (vLoc - wCl) ((ωStage i).2 l n)` is strongly measurable
and `MemLp 2` on `PStage`. -/
theorem memLp_hierLocal_stage_quantized (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (l : Fin C)
    (n : Fin (N l)) (i : Fin τ) :
    StronglyMeasurable (fun ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦
      Q₁ (qhetFedLocalTraj (sg l n) μ γ
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt))
        (fun p ↦ (ωStage i).1 p l n) γ le_rfl -
        hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt)) ((ωStage i).2 l n)) ∧
    MemLp (fun ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦
      Q₁ (qhetFedLocalTraj (sg l n) μ γ
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt))
        (fun p ↦ (ωStage i).1 p l n) γ le_rfl -
        hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt)) ((ωStage i).2 l n)) 2
      (Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) := by
  cases τ with
  | zero => exact Fin.elim0 i
  | succ m =>
    let ΩStep := HierStageSpace C N γ Ωξ ΩQ₁
    let PBatch := Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
    let PU₁ := Measure.pi fun l' ↦ Measure.pi fun _ : Fin (N l') ↦ PQ₁
    let PStep := hierStageMeasure N γ Pξ PQ₁; let PRest := Measure.pi fun _ : Fin m ↦ PStep
    let eQuant := ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ΩStep) i).trans
      MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm
    have hmpQuant : MeasurePreserving eQuant (Measure.pi fun _ : Fin (m + 1) ↦ PStep)
        ((PRest.prod PBatch).prod PU₁) := by
      have hmp2 := (measurePreserving_prodAssoc PRest PBatch PU₁).symm
      rw [← show PStep = PBatch.prod PU₁ from hierStageMeasure_def N γ Pξ PQ₁] at hmp2
      exact ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ PStep) i).trans
        Measure.measurePreserving_swap).trans hmp2
    obtain ⟨u₀⟩ := nonempty_of_prob PU₁
    obtain ⟨hv_meas, hv_L2⟩ := memLp_hierLocalLocalTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ (m + 1) γ w₀
      l n i γ le_rfl
    obtain ⟨hw_meas, hw_L2⟩ := memLp_hierCluster_coord Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ (m + 1) γ w₀
      l i.1 (Nat.le_of_lt i.isLt)
    let Diff : (Fin (m + 1) → ΩStep) → EuclideanSpace ℝ (Fin d) := fun ωStage ↦
      qhetFedLocalTraj (sg l n) μ γ (hierLocalClusterTraj sg Q₁ μ (m + 1) γ w₀
        (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
        l i.1 (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l n) γ le_rfl -
      hierLocalClusterTraj sg Q₁ μ (m + 1) γ w₀ (fun l' n' r p ↦ (ωStage r).1 p l' n')
        (fun l' n' r ↦ (ωStage r).2 l' n') l i.1 (Nat.le_of_lt i.isLt)
    have hD_eq : ∀ z u, Diff (eQuant.symm (z, u)) = Diff (eQuant.symm (z, u₀)) :=
      fun ⟨ωRest, b⟩ u ↦ by
        change Diff (@Fin.insertNth m (fun _ ↦ ΩStep) i (b, u) ωRest) =
          Diff (@Fin.insertNth m (fun _ ↦ ΩStep) i (b, u₀) ωRest)
        dsimp only [Diff]; rw [insertNth_eq_update i (b, u₀) (b, u) ωRest,
          hierCluster_update_indep sg Q₁ μ w₀ l i, Function.update_self,
          Fin.insertNth_apply_same (α := fun _ ↦ ΩStep)]
    obtain ⟨hDBase_meas, hDBase_L2⟩ :=
      memLp_fst_of_indep eQuant hmpQuant (hv_meas.sub hw_meas) (hv_L2.sub hw_L2) u₀ hD_eq
    obtain ⟨hq_meas, hq_L2⟩ := memLp_quantizer_comp hQ₁ hDBase_meas hDBase_L2
    have hmpAll := ((MeasurePreserving.id (PRest.prod PBatch)).prod
      (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n)).comp hmpQuant
    rw [show (fun ωStage : Fin (m + 1) → ΩStep ↦ Q₁ (Diff ωStage) ((ωStage i).2 l n)) =
        (fun q : ((Fin m → ΩStep) × _) × ΩQ₁ ↦ Q₁ (Diff (eQuant.symm (q.1, u₀))) q.2) ∘
          ((fun w ↦ (w.1, w.2 l n)) ∘ eQuant) from funext fun ωStage ↦ by
      dsimp only [Function.comp_apply]
      rw [show Diff (eQuant.symm ((eQuant ωStage).1, u₀)) = Diff ωStage from by
        rw [← hD_eq (eQuant ωStage).1 (eQuant ωStage).2, eQuant.symm_apply_apply]]; rfl]
    exact ⟨hq_meas.comp_measurable hmpAll.measurable, hq_L2.comp_measurePreserving hmpAll⟩

/-! ### Unbiased stage expectation and residual martingale difference -/

private lemma integral_hierStage_kernel_eq (γ : ℕ) (l : Fin C) (n : Fin (N l))
    (w : EuclideanSpace ℝ (Fin d)) :
    ∫ step : HierStageSpace C N γ Ωξ ΩQ₁,
      Q₁ (qhetFedLocalTraj (sg l n) μ γ w (fun p ↦ step.1 p l n) γ le_rfl - w) (step.2 l n)
      ∂(hierStageMeasure N γ Pξ PQ₁) =
    -(μ • ∑ j : Fin γ, ∫ step : HierStageSpace C N γ Ωξ ΩQ₁,
      g l n (qhetFedLocalTraj (sg l n) μ γ w (fun p ↦ step.1 p l n) j.1 (Nat.le_of_lt j.isLt))
      ∂(hierStageMeasure N γ Pξ PQ₁)) := by
  let PBatch := Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
  let PU₁ := Measure.pi fun l' ↦ Measure.pi fun _ : Fin (N l') ↦ PQ₁
  have hmp_batch : MeasurePreserving
      (fun (b : Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) (p : Fin γ) ↦ b p l n)
      PBatch (Measure.pi fun _ : Fin γ ↦ Pξ l n) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_clusterDevEval N Pξ l n
  obtain ⟨hloc_m, hloc_L2⟩ :=
    memLp_qhetFedLocalTraj (Pξ l n) (hsg l n) (hg_lip l n) μ γ w γ le_rfl
  let diff : (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) → EuclideanSpace ℝ (Fin d) :=
    fun b ↦ qhetFedLocalTraj (sg l n) μ γ w (fun p ↦ b p l n) γ le_rfl - w
  obtain ⟨hq_m, hq_L2⟩ := memLp_quantizer_comp hQ₁
    ((hloc_m.comp_measurable hmp_batch.measurable).sub stronglyMeasurable_const)
    ((hloc_L2.comp_measurePreserving hmp_batch).sub (memLp_const w))
  have hint_Kw : Integrable (fun step : HierStageSpace C N γ Ωξ ΩQ₁ ↦
      Q₁ (diff step.1) (step.2 l n)) (PBatch.prod PU₁) :=
    (memLp_prod_clusterDev (P₀ := PBatch) l n hq_m hq_L2).2.integrable one_le_two
  rw [hierStageMeasure_def]
  have hLHS : ∫ step : HierStageSpace C N γ Ωξ ΩQ₁,
      Q₁ (diff step.1) (step.2 l n) ∂(PBatch.prod PU₁) = ∫ b, diff b ∂PBatch := by
    rw [integral_prod _ hint_Kw]; refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
    exact (mp_integral_eq (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n)
      (hQ₁.2.2.1 (diff b))).trans (hQ₁.2.2.2.2.1 (diff b))
  change ∫ step : HierStageSpace C N γ Ωξ ΩQ₁,
    Q₁ (diff step.1) (step.2 l n) ∂(PBatch.prod PU₁) = _
  rw [hLHS, show diff = fun b ↦ -(μ • ∑ j : Fin γ, sg l n (qhetFedLocalTraj (sg l n) μ γ w
      (fun p ↦ b p l n) j.1 (Nat.le_of_lt j.isLt)) (b j l n)) from
    funext fun b ↦ qhetFedLocalTraj_gamma_sub (sg l n) μ γ w (fun p ↦ b p l n)]
  cases γ with
  | zero => simp
  | succ m =>
    have h1 := fun j : Fin (m + 1) ↦
      localTraj_step_memLp_and_integral (Pξ l n) (hsg l n) (hg_lip l n) μ m w j
    have hint_sg : ∀ j : Fin (m + 1), Integrable (fun b ↦ sg l n (qhetFedLocalTraj (sg l n) μ
        (m + 1) w (fun p ↦ b p l n) j.1 (Nat.le_of_lt j.isLt)) (b j l n)) PBatch :=
      fun j ↦ hmp_batch.integrable_comp_of_integrable ((h1 j).1.integrable one_le_two)
    rw [integral_neg, integral_smul, integral_finsetSum Finset.univ fun j _ ↦ hint_sg j]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨hgj_m, hgj_L2⟩ := memLp_qhetFedLocalTraj (Pξ l n) (hsg l n) (hg_lip l n)
      μ (m + 1) w j.1 (Nat.le_of_lt j.isLt)
    have hg_L2 := (memLp_grad_comp (hg_lip l n) hgj_m hgj_L2).2
    exact ((mp_integral_eq hmp_batch ((h1 j).1.integrable one_le_two)).trans (h1 j).2).trans
      (mp_integral_eq (hmp_batch.comp measurePreserving_fst)
        (hg_L2.integrable one_le_two)).symm

/-- Expectation of the stage-`i` quantized edge update equals `-μ` times the sum of expected
exact local gradients along the `γ`-step local trajectory. -/
theorem integral_hierLocal_stage_quantized_eq (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (l : Fin C) (n : Fin (N l)) (i : Fin τ) :
    ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
      Q₁ (qhetFedLocalTraj (sg l n) μ γ
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt))
        (fun p ↦ (ωStage i).1 p l n) γ le_rfl -
        hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt)) ((ωStage i).2 l n)
      ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) =
    -(μ • ∑ j : Fin γ, ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
      g l n (qhetFedLocalTraj (sg l n) μ γ
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt))
        (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))
      ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁)) := by
  cases τ with
  | zero => exact Fin.elim0 i
  | succ m =>
    let X : (Fin (m + 1) → HierStageSpace C N γ Ωξ ΩQ₁) → EuclideanSpace ℝ (Fin d) :=
      fun ωStage ↦ hierLocalClusterTraj sg Q₁ μ (m + 1) γ w₀
        (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
        l i.1 (Nat.le_of_lt i.isLt)
    have hX_indep : ∀ ωStage step, X (Function.update ωStage i step) = X ωStage :=
      hierCluster_update_indep sg Q₁ μ w₀ l i
    let K : EuclideanSpace ℝ (Fin d) → HierStageSpace C N γ Ωξ ΩQ₁ → EuclideanSpace ℝ (Fin d) :=
      fun w step ↦ Q₁ (qhetFedLocalTraj (sg l n) μ γ w (fun p ↦ step.1 p l n) γ le_rfl - w)
        (step.2 l n)
    let Kg : Fin γ → EuclideanSpace ℝ (Fin d) → HierStageSpace C N γ Ωξ ΩQ₁ →
        EuclideanSpace ℝ (Fin d) := fun j w step ↦
      g l n (qhetFedLocalTraj (sg l n) μ γ w (fun p ↦ step.1 p l n) j.1 (Nat.le_of_lt j.isLt))
    have hint_kj : ∀ j : Fin γ, Integrable (fun ωStage ↦ Kg j (X ωStage) (ωStage i))
        (Measure.pi fun _ : Fin (m + 1) ↦ hierStageMeasure N γ Pξ PQ₁) := fun j ↦
      (memLp_hierLocal_stage_grad Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ (m + 1) γ w₀
        l n i j).2.integrable one_le_two
    have hstep_K := integral_comp_fin_step i hX_indep (K := K)
      ((memLp_hierLocal_stage_quantized Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ (m + 1) γ w₀
        l n i).2.integrable one_le_two)
      (integral_hierStage_kernel_eq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ γ l n)
    change ∫ ωStage, K (X ωStage) (ωStage i) ∂_ = _
    rw [hstep_K, integral_neg, integral_smul, integral_finsetSum Finset.univ
      fun j _ ↦ integrable_condExp_fin_step i hX_indep (hint_kj j)]
    exact congrArg (fun s ↦ -(μ • s)) (Finset.sum_congr rfl fun j _ ↦
      (integral_comp_fin_step i hX_indep (hint_kj j) (fun _ ↦ rfl)).symm)

/-- Conditional expectation of the stage-`i` residual martingale difference over
`hierStageMeasure` vanishes for every fixed stage sample configuration `ωStage`. -/
theorem integral_hierLocal_stage_residual_cond_zero (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (l : Fin C) (n : Fin (N l)) (i : Fin τ) (ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) :
    ∫ x : HierStageSpace C N γ Ωξ ΩQ₁,
      (Q₁ (qhetFedLocalTraj (sg l n) μ γ
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ ((Function.update ωStage i x) r).1 p l' n')
          (fun l' n' r ↦ ((Function.update ωStage i x) r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt))
        (fun p ↦ (Function.update ωStage i x i).1 p l n) γ le_rfl -
        hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ ((Function.update ωStage i x) r).1 p l' n')
          (fun l' n' r ↦ ((Function.update ωStage i x) r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt)) ((Function.update ωStage i x i).2 l n) +
      μ • ∑ j : Fin γ, g l n (qhetFedLocalTraj (sg l n) μ γ
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ ((Function.update ωStage i x) r).1 p l' n')
          (fun l' n' r ↦ ((Function.update ωStage i x) r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt))
        (fun p ↦ (Function.update ωStage i x i).1 p l n) j.1 (Nat.le_of_lt j.isLt)))
      ∂(hierStageMeasure N γ Pξ PQ₁) = 0 := by
  let PBatch := Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
  let w : EuclideanSpace ℝ (Fin d) := hierLocalClusterTraj sg Q₁ μ τ γ w₀
    (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
    l i.1 (Nat.le_of_lt i.isLt)
  simp_rw [hierCluster_update_indep sg Q₁ μ w₀ l i ωStage, Function.update_self]
  have hmp_batch : MeasurePreserving
      (fun (b : Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) (p : Fin γ) ↦ b p l n)
      PBatch (Measure.pi fun _ : Fin γ ↦ Pξ l n) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_clusterDevEval N Pξ l n
  have hint_Q : Integrable (fun x : HierStageSpace C N γ Ωξ ΩQ₁ ↦
      Q₁ (qhetFedLocalTraj (sg l n) μ γ w (fun p ↦ x.1 p l n) γ le_rfl - w) (x.2 l n))
      (hierStageMeasure N γ Pξ PQ₁) := by
    obtain ⟨hloc_m, hloc_L2⟩ :=
      memLp_qhetFedLocalTraj (Pξ l n) (hsg l n) (hg_lip l n) μ γ w γ le_rfl
    obtain ⟨hq_m, hq_L2⟩ := memLp_quantizer_comp hQ₁
      ((hloc_m.comp_measurable hmp_batch.measurable).sub stronglyMeasurable_const)
      ((hloc_L2.comp_measurePreserving hmp_batch).sub (memLp_const w))
    rw [hierStageMeasure_def]
    exact (memLp_prod_clusterDev (P₀ := PBatch) l n hq_m hq_L2).2.integrable one_le_two
  have hint_g : ∀ j : Fin γ, Integrable (fun x : HierStageSpace C N γ Ωξ ΩQ₁ ↦
      g l n (qhetFedLocalTraj (sg l n) μ γ w (fun p ↦ x.1 p l n) j.1 (Nat.le_of_lt j.isLt)))
      (hierStageMeasure N γ Pξ PQ₁) := fun j ↦ by
    obtain ⟨hm, hL2⟩ := memLp_qhetFedLocalTraj (Pξ l n) (hsg l n) (hg_lip l n)
      μ γ w j.1 (Nat.le_of_lt j.isLt)
    exact ((memLp_grad_comp (hg_lip l n) hm hL2).2.comp_measurePreserving
      (by rw [hierStageMeasure_def]; exact hmp_batch.comp measurePreserving_fst)).integrable
      one_le_two
  have hint_sum : Integrable (fun x : HierStageSpace C N γ Ωξ ΩQ₁ ↦ μ • ∑ j : Fin γ,
      g l n (qhetFedLocalTraj (sg l n) μ γ w (fun p ↦ x.1 p l n) j.1 (Nat.le_of_lt j.isLt)))
      (hierStageMeasure N γ Pξ PQ₁) :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hint_g j).smul μ
  rw [integral_add hint_Q hint_sum, integral_smul,
    integral_finsetSum Finset.univ fun j _ ↦ hint_g j,
    integral_hierStage_kernel_eq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ γ l n w, neg_add_cancel]

/-- Stage-`i` residual martingale difference for `Hier-Local-QSGD` belongs to `MemLp 2 PStage`. -/
theorem memLp_hierLocal_stage_residual (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (l : Fin C)
    (n : Fin (N l)) (i : Fin τ) :
    MemLp (fun ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦
      Q₁ (qhetFedLocalTraj (sg l n) μ γ
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt))
        (fun p ↦ (ωStage i).1 p l n) γ le_rfl -
        hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt)) ((ωStage i).2 l n) +
      μ • ∑ j : Fin γ, g l n (qhetFedLocalTraj (sg l n) μ γ
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt))
        (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))) 2
      (Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) :=
  (memLp_hierLocal_stage_quantized Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀ l n i).2.add
    ((memLp_sum_fun (by norm_num) Finset.univ fun j _ ↦
      (memLp_hierLocal_stage_grad Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀ l n i j).2).const_smul μ)

end

/-! ### One-round expected update for `Hier-Local-QSGD` -/

section RoundExpectation

/-- Exact expected one-round update `E[w_{t+1} - w_t]` for `Hier-Local-QSGD`. -/
theorem integral_hierLocalRoundAt_sub {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    (hN : ∀ l : Fin C, 0 < N l)
    {sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d)) {varBound L q₁ q₂ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁) (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖) (μ : ℝ) (τ γ : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
      (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀)
      ∂(hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂) =
    -(μ • (totalDevices N : ℝ)⁻¹ •
      ∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
        ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
          g l n (qhetFedLocalTraj (sg l n) μ γ
            (hierLocalClusterTraj sg Q₁ μ τ γ w₀
              (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
              l i.1 (Nat.le_of_lt i.isLt))
            (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))
          ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁)) := by
  let PStage := Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁
  let PUCloud := Measure.pi fun _ : Fin C ↦ PQ₂
  let wCl : (Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) → Fin C → EuclideanSpace ℝ (Fin d) :=
    fun ωStage l ↦ hierLocalClusterTraj sg Q₁ μ τ γ w₀
      (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l τ le_rfl
  rw [show ∫ ω : HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
        (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀)
        ∂(hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂) =
      ∫ ωStage, (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, (N l : ℝ) • (wCl ωStage l - w₀)
        ∂PStage from by
    have hq_comp : ∀ l : Fin C, MemLp (fun ω : HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
        (N l : ℝ) • Q₂ (wCl ω.1 l - w₀) (ω.2 l)) 2 (PStage.prod PUCloud) := fun l ↦ by
      obtain ⟨hm, hL2⟩ := memLp_hierCluster_coord Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀ l τ le_rfl
      obtain ⟨_, hq_L2⟩ := memLp_quantizer_comp hQ₂ (hm.sub stronglyMeasurable_const)
        (hL2.sub (memLp_const w₀))
      exact (hq_L2.comp_measurePreserving ((MeasurePreserving.id PStage).prod
        (measurePreserving_eval (fun _ : Fin C ↦ PQ₂) l))).const_smul (N l : ℝ)
    have hf_int : Integrable (fun ω : HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
        (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, (N l : ℝ) • Q₂ (wCl ω.1 l - w₀) (ω.2 l))
        (PStage.prod PUCloud) :=
      ((memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦ hq_comp l).const_smul
        (totalDevices N : ℝ)⁻¹).integrable one_le_two
    rw [hierLocalRoundMeasure_def, show (fun ω : HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
        hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀) = fun ω ↦ (totalDevices N : ℝ)⁻¹ •
        ∑ l : Fin C, (N l : ℝ) • Q₂ (wCl ω.1 l - w₀) (ω.2 l) from funext fun ω ↦ by
      rw [hierLocalRoundAt_def, hierLocalRound_def, add_sub_cancel_left], integral_prod _ hf_int]
    refine integral_congr_ae (Eventually.of_forall fun ωStage ↦ ?_); dsimp only
    have hint_l : ∀ l : Fin C, Integrable (fun u : Fin C → ΩQ₂ ↦
        (N l : ℝ) • Q₂ (wCl ωStage l - w₀) (u l)) PUCloud := fun l ↦
      ((measurePreserving_eval (fun _ : Fin C ↦ PQ₂) l).integrable_comp_of_integrable
        (hQ₂.2.2.1 (wCl ωStage l - w₀))).smul (N l : ℝ)
    rw [integral_smul, integral_finsetSum Finset.univ fun l _ ↦ hint_l l]
    refine congrArg _ (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [integral_smul,
      mp_integral_eq (measurePreserving_eval (fun _ : Fin C ↦ PQ₂) l) (hQ₂.2.2.1 _),
      hQ₂.2.2.2.2.1]]
  let qterm : (l : Fin C) → Fin (N l) → Fin τ → (Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) →
      EuclideanSpace ℝ (Fin d) := fun l n i ωStage ↦
    Q₁ (qhetFedLocalTraj (sg l n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
        (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
        l i.1 (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l n) γ le_rfl -
      hierLocalClusterTraj sg Q₁ μ τ γ w₀ (fun l' n' r p ↦ (ωStage r).1 p l' n')
        (fun l' n' r ↦ (ωStage r).2 l' n') l i.1 (Nat.le_of_lt i.isLt)) ((ωStage i).2 l n)
  have hq_int : ∀ l n i, Integrable (qterm l n i) PStage := fun l n i ↦
    (memLp_hierLocal_stage_quantized Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀ l n i).2.integrable
      one_le_two
  rw [show (fun ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦ (totalDevices N : ℝ)⁻¹ •
        ∑ l : Fin C, (N l : ℝ) • (wCl ωStage l - w₀)) = fun ωStage ↦ (totalDevices N : ℝ)⁻¹ •
        ∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, qterm l n i ωStage from
      funext fun ωStage ↦ congrArg _ (Finset.sum_congr rfl fun l _ ↦ by
        rw [show wCl ωStage l - w₀ = _ from hierLocalClusterTraj_sub_eq sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l τ le_rfl]
        simp only [Fin.isLt, ↓reduceIte]; rw [Finset.smul_sum]
        exact (Finset.sum_congr rfl fun i _ ↦ by
          rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hN l).ne'), one_smul]).trans
          Finset.sum_comm),
    integral_smul, integral_finsetSum Finset.univ fun l _ ↦ integrable_finsetSum Finset.univ
      fun n _ ↦ integrable_finsetSum Finset.univ fun i _ ↦ hq_int l n i]
  rw [show (∑ l : Fin C, ∫ ωStage, ∑ n : Fin (N l), ∑ i : Fin τ, qterm l n i ωStage ∂PStage) =
      ∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∫ ωStage, qterm l n i ωStage ∂PStage from
    Finset.sum_congr rfl fun l _ ↦ (integral_finsetSum Finset.univ fun n _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦ hq_int l n i).trans
      (Finset.sum_congr rfl fun n _ ↦ integral_finsetSum Finset.univ fun i _ ↦ hq_int l n i)]
  dsimp only [PStage, qterm]
  simp_rw [integral_hierLocal_stage_quantized_eq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀,
    Finset.sum_neg_distrib, ← Finset.smul_sum]
  rw [smul_neg, smul_comm (totalDevices N : ℝ)⁻¹ μ]

end RoundExpectation

end Papers.arxiv_2403_01540
