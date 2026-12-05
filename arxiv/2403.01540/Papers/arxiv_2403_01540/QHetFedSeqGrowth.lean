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
public import Papers.arxiv_2403_01540.QHetFedProbability
public import Papers.arxiv_2403_01540.SystemAndAlgorithms

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2403_01540.ConvergenceQHetFedOneRound
import Papers.arxiv_2403_01540.ProbabilityTools
import Papers.arxiv_2403_01540.QHetFedOneRoundDescent

/-!
# Joint Measurability and Inner Trajectory Second-Moment Growth for `QHetFed`

Establishes joint strong measurability of one-round `QHetFed` transitions
(`qhetFedRoundAt_joint_sm`) and affine-in-`‖w₀‖^2` second-moment growth bounds for the intra-set
trajectory `qhetFedIntraTraj` (`qhetFedIntraTraj_sq_norm_growth`) and local SGD trajectory
`qhetFedLocalTraj` (`qhetFedLocalTraj_sq_norm_growth`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_01540

section JointMeasurabilityAndInnerGrowth

private lemma norm_lip_sq_le_conv {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {L : ℝ} (hg : ∀ w₁ w₂, ‖g w₁ - g w₂‖ ≤ L * ‖w₁ - w₂‖) (w : E) :
    ‖g w‖ ^ 2 ≤ 2 * ‖g 0‖ ^ 2 + 2 * L ^ 2 * ‖w‖ ^ 2 := by
  have h1 : ‖g w‖ ≤ ‖g 0‖ + ‖g w - g 0‖ := by simpa using norm_add_le (g 0) (g w - g 0)
  have h2 : ‖g w - g 0‖ ≤ L * ‖w‖ := by simpa using hg w 0
  have h3 : ‖g w‖ ≤ ‖g 0‖ + L * ‖w‖ := h1.trans (add_le_add le_rfl h2)
  have h4 : ‖g w‖ ^ 2 ≤ (‖g 0‖ + L * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  nlinarith [sq_nonneg (‖g 0‖ - L * ‖w‖)]

private lemma pi_norm_sq_le_sum_conv {C : ℕ} {E : Type*} [NormedAddCommGroup E]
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

private lemma qhetFedIntraTraj_joint_sm {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ l n, StronglyMeasurable (Function.uncurry (sg l n)))
    (hQ₁ : StronglyMeasurable (Function.uncurry Q₁))
    (μ : ℝ) (τ : ℕ) :
    ∀ k (hk : k ≤ τ), StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ↦
        fun l : Fin C ↦ qhetFedIntraTraj sg Q₁ μ τ p.1
          (fun l' n i ↦ (p.2 i).1 l' n) (fun l' n i ↦ (p.2 i).2 l' n) l k hk) := by
  intro k hk
  induction k with
  | zero =>
    simp_rw [qhetFedIntraTraj_zero]
    rw [stronglyMeasurable_iff_measurable]
    exact Measurable.of_eval fun _ ↦ measurable_fst
  | succ k ih =>
    let kFin : Fin τ := ⟨k, hk⟩
    have ihk := ih (Nat.le_of_succ_le hk)
    rw [stronglyMeasurable_iff_measurable]
    refine Measurable.of_eval fun l ↦ ?_
    simp_rw [qhetFedIntraTraj_succ]
    have hprev : StronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ↦
          qhetFedIntraTraj sg Q₁ μ τ p.1
            (fun l' n i ↦ (p.2 i).1 l' n) (fun l' n i ↦ (p.2 i).2 l' n) l k
            (Nat.le_of_succ_le hk)) :=
      (continuous_apply l).comp_stronglyMeasurable ihk
    have hsum : StronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ↦
          ∑ n : Fin (N l), Q₁ (sg l n (qhetFedIntraTraj sg Q₁ μ τ p.1
            (fun l' n i ↦ (p.2 i).1 l' n) (fun l' n i ↦ (p.2 i).2 l' n) l k
            (Nat.le_of_succ_le hk)) ((p.2 kFin).1 l n)) ((p.2 kFin).2 l n)) := by
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun n _ ↦ ?_
      have hξ : Measurable
          (fun p : EuclideanSpace ℝ (Fin d) × (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ↦
            (p.2 kFin).1 l n) :=
        (measurable_pi_apply n).comp ((measurable_pi_apply l).comp
          (measurable_fst.comp ((measurable_pi_apply kFin).comp measurable_snd)))
      have hu : Measurable
          (fun p : EuclideanSpace ℝ (Fin d) × (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ↦
            (p.2 kFin).2 l n) :=
        (measurable_pi_apply n).comp ((measurable_pi_apply l).comp
          (measurable_snd.comp ((measurable_pi_apply kFin).comp measurable_snd)))
      exact hQ₁.comp_measurable
        ((hsg l n).comp_measurable (hprev.measurable.prodMk hξ) |>.measurable.prodMk hu)
    exact (hprev.sub ((hsum.const_smul (N l : ℝ)⁻¹).const_smul μ)).measurable

private lemma qhetFedLocalTraj_joint_sm {d : ℕ} {Ωξ : Type*} [MeasurableSpace Ωξ]
    {sg : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    (hsg : StronglyMeasurable (Function.uncurry sg)) (μ : ℝ) (γ : ℕ) :
    ∀ j (hj : j ≤ γ), StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × (Fin γ → Ωξ) ↦
        qhetFedLocalTraj sg μ γ p.1 p.2 j hj) := by
  intro j hj
  induction j with
  | zero =>
    simp_rw [qhetFedLocalTraj_zero]
    exact measurable_fst.stronglyMeasurable
  | succ j ih =>
    let jFin : Fin γ := ⟨j, hj⟩
    have ihj := ih (Nat.le_of_succ_le hj)
    simp_rw [qhetFedLocalTraj_succ]
    exact ihj.sub ((hsg.comp_measurable (ihj.measurable.prodMk
      ((measurable_pi_apply jFin).comp measurable_snd))).const_smul μ)

/-- Joint strong measurability of `qhetFedRoundAt` in `(w₀, ω)`. -/
theorem qhetFedRoundAt_joint_sm {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (hsg : ∀ l n, StronglyMeasurable (Function.uncurry (sg l n)))
    (hQ₁ : StronglyMeasurable (Function.uncurry Q₁))
    (hQ₂ : StronglyMeasurable (Function.uncurry Q₂))
    (μ : ℝ) (τ γ : ℕ) :
    StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
        qhetFedRoundAt sg Q₁ Q₂ μ τ γ p.1 p.2) := by
  simp_rw [qhetFedRoundAt_def, qhetFedRound_def, qhetFedClusterModel_def]
  have hwTau : ∀ l : Fin C, StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
        qhetFedIntraTraj sg Q₁ μ τ p.1
          (fun l' n i ↦ (p.2.1 i).1 l' n) (fun l' n i ↦ (p.2.1 i).2 l' n) l τ le_rfl) := by
    intro l
    have hm := (continuous_apply l).comp_stronglyMeasurable
      (qhetFedIntraTraj_joint_sm hsg hQ₁ μ τ τ le_rfl)
    exact hm.comp_measurable (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hcMod : ∀ l : Fin C, StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
        qhetFedIntraTraj sg Q₁ μ τ p.1
          (fun l' n i ↦ (p.2.1 i).1 l' n) (fun l' n i ↦ (p.2.1 i).2 l' n) l τ le_rfl +
        (N l : ℝ)⁻¹ • ∑ n : Fin (N l), Q₁ (qhetFedLocalTraj (sg l n) μ γ
          (qhetFedIntraTraj sg Q₁ μ τ p.1
            (fun l' n i ↦ (p.2.1 i).1 l' n) (fun l' n i ↦ (p.2.1 i).2 l' n) l τ le_rfl)
          (fun r ↦ p.2.2.1 r l n) γ le_rfl -
          qhetFedIntraTraj sg Q₁ μ τ p.1
            (fun l' n i ↦ (p.2.1 i).1 l' n) (fun l' n i ↦ (p.2.1 i).2 l' n) l τ le_rfl)
          (p.2.2.2.1 l n)) := by
    intro l
    have hsum : StronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
          ∑ n : Fin (N l), Q₁ (qhetFedLocalTraj (sg l n) μ γ
            (qhetFedIntraTraj sg Q₁ μ τ p.1
              (fun l' n i ↦ (p.2.1 i).1 l' n) (fun l' n i ↦ (p.2.1 i).2 l' n) l τ le_rfl)
            (fun r ↦ p.2.2.1 r l n) γ le_rfl -
            qhetFedIntraTraj sg Q₁ μ τ p.1
              (fun l' n i ↦ (p.2.1 i).1 l' n) (fun l' n i ↦ (p.2.1 i).2 l' n) l τ le_rfl)
            (p.2.2.2.1 l n)) := by
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun n _ ↦ ?_
      have hbatch : Measurable
          (fun p : EuclideanSpace ℝ (Fin d) × QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
            fun r : Fin γ ↦ p.2.2.1 r l n) := by
        rw [measurable_pi_iff]
        intro r
        exact (measurable_pi_apply n).comp ((measurable_pi_apply l).comp
          ((measurable_pi_apply r).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
      have hloc := (qhetFedLocalTraj_joint_sm (hsg l n) μ γ γ le_rfl).comp_measurable
        ((hwTau l).measurable.prodMk hbatch)
      have hu : Measurable
          (fun p : EuclideanSpace ℝ (Fin d) × QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
            p.2.2.2.1 l n) :=
        (measurable_pi_apply n).comp ((measurable_pi_apply l).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
      exact hQ₁.comp_measurable ((hloc.sub (hwTau l)).measurable.prodMk hu)
    exact (hwTau l).add (hsum.const_smul (N l : ℝ)⁻¹)
  have hsumCloud : StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
        ∑ l : Fin C, (N l : ℝ) • Q₂
          ((qhetFedIntraTraj sg Q₁ μ τ p.1
            (fun l' n i ↦ (p.2.1 i).1 l' n) (fun l' n i ↦ (p.2.1 i).2 l' n) l τ le_rfl +
          (N l : ℝ)⁻¹ • ∑ n : Fin (N l), Q₁ (qhetFedLocalTraj (sg l n) μ γ
            (qhetFedIntraTraj sg Q₁ μ τ p.1
              (fun l' n i ↦ (p.2.1 i).1 l' n) (fun l' n i ↦ (p.2.1 i).2 l' n) l τ le_rfl)
            (fun r ↦ p.2.2.1 r l n) γ le_rfl -
            qhetFedIntraTraj sg Q₁ μ τ p.1
              (fun l' n i ↦ (p.2.1 i).1 l' n) (fun l' n i ↦ (p.2.1 i).2 l' n) l τ le_rfl)
            (p.2.2.2.1 l n)) - p.1)
          (p.2.2.2.2 l)) := by
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun l _ ↦ ?_
    have hu : Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
          p.2.2.2.2 l) :=
      (measurable_pi_apply l).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    exact (hQ₂.comp_measurable
      (((hcMod l).sub measurable_fst.stronglyMeasurable).measurable.prodMk hu)).const_smul (N l : ℝ)
  exact measurable_fst.stronglyMeasurable.add (hsumCloud.const_smul (totalDevices N : ℝ)⁻¹)

/-- Affine-in-`‖w₀‖^2` second-moment growth bound for `qhetFedIntraTraj`. -/
theorem qhetFedIntraTraj_sq_norm_growth {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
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
    (μ : ℝ) (τ : ℕ) :
    ∀ k (hk : k ≤ τ), ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ w₀ : EuclideanSpace ℝ (Fin d),
        ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖fun l : Fin C ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
            (fun l' n i ↦ (ωIntra i).1 l' n) (fun l' n i ↦ (ωIntra i).2 l' n) l k hk‖ ^ 2
          ∂(Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁) ≤
        A + B * ‖w₀‖ ^ 2 := by
  let PIntra := Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁
  let PStepI := intraStepMeasure N Pξ PQ₁
  intro k hk
  induction k with
  | zero =>
    refine ⟨0, 1, le_rfl, zero_le_one, fun w₀ ↦ ?_⟩
    simp_rw [qhetFedIntraTraj_zero]
    rw [integral_const, probReal_univ, one_smul, zero_add, one_mul]
    have hnorm : ‖fun _ : Fin C ↦ w₀‖ ≤ ‖w₀‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg w₀)).mpr fun _ ↦ le_rfl
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  | succ k ih =>
    obtain ⟨A, B, hA, hB, ih_bound⟩ := ih (Nat.le_of_succ_le hk)
    let A₀ : ℝ := ∑ l : Fin C, ∑ n : Fin (N l),
      (1 + q₁) * (2 * ‖g l n 0‖ ^ 2 + varBound)
    let B₀ : ℝ := ∑ l : Fin C, ∑ _n : Fin (N l), (1 + q₁) * (2 * L ^ 2)
    let aStep : ℝ := 2 * μ ^ 2 * A₀
    let bStep : ℝ := 2 * (C : ℝ) + 2 * μ ^ 2 * B₀
    have haStep : 0 ≤ aStep := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun n _ ↦ by
        have := hQ₁.1; have := (hsg l n).1; positivity)
    have hbStep : 0 ≤ bStep := by
      have hB0 : 0 ≤ B₀ := Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        have := hQ₁.1; positivity
      positivity
    refine ⟨aStep + bStep * A, bStep * B, by positivity, by positivity, fun w₀ ↦ ?_⟩
    cases τ with
    | zero => omega
    | succ m =>
      let kFin : Fin (m + 1) := ⟨k, hk⟩
      let X : (Fin (m + 1) → IntraStepSpace C N Ωξ ΩQ₁) → Fin C → EuclideanSpace ℝ (Fin d) :=
        fun ωIntra l ↦ qhetFedIntraTraj sg Q₁ μ (m + 1) w₀
          (fun l' n i ↦ (ωIntra i).1 l' n) (fun l' n i ↦ (ωIntra i).2 l' n)
          l k (Nat.le_of_succ_le hk)
      let K : (Fin C → EuclideanSpace ℝ (Fin d)) → IntraStepSpace C N Ωξ ΩQ₁ →
          (Fin C → EuclideanSpace ℝ (Fin d)) :=
        fun wVec step l ↦
          wVec l - μ • (N l : ℝ)⁻¹ •
            ∑ n : Fin (N l), Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)
      have hX_indep : ∀ ωIntra step, X (Function.update ωIntra kFin step) = X ωIntra := by
        intro ωIntra step
        exact qhetFedIntraTraj_indep sg Q₁ μ (m + 1) w₀ k (Nat.le_of_succ_le hk) _ _ fun i hi ↦
          Function.update_of_ne (Fin.ne_of_lt hi) step ωIntra
      obtain ⟨hX_meas, hX_L2⟩ := memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ (m + 1) w₀
        k (Nat.le_of_succ_le hk)
      have hsucc_L2 := (memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ (m + 1) w₀
        (k + 1) hk).2
      have hint_succ : Integrable (fun ωIntra ↦ ‖K (X ωIntra) (ωIntra kFin)‖ ^ 2) PIntra := by
        simpa [X, K, kFin, qhetFedIntraTraj_succ] using hsucc_L2.integrable_norm_pow (by norm_num)
      have hstep := integral_comp_fin_step kFin hX_indep
        (K := fun wVec step ↦ ‖K wVec step‖ ^ 2)
        (ψ := fun wVec ↦ ∫ step, ‖K wVec step‖ ^ 2 ∂PStepI) hint_succ (fun _ ↦ rfl)
      have hK_le : ∀ wVec : Fin C → EuclideanSpace ℝ (Fin d),
          ∫ step, ‖K wVec step‖ ^ 2 ∂PStepI ≤ aStep + bStep * ‖wVec‖ ^ 2 := by
        intro wVec
        have hproj : ∀ l n, MeasurePreserving
            (fun step : IntraStepSpace C N Ωξ ΩQ₁ ↦ (step.1 l n, step.2 l n))
            PStepI ((Pξ l n).prod PQ₁) := fun l n ↦
          (measurePreserving_clusterDevEval N Pξ l n).prod
            (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n)
        have hdev_meas : ∀ l n, StronglyMeasurable
            (fun step : IntraStepSpace C N Ωξ ΩQ₁ ↦
              Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)) := by
          intro l n
          have hm1 : Measurable (fun step : IntraStepSpace C N Ωξ ΩQ₁ ↦ step.1 l n) :=
            (measurePreserving_clusterDevEval N Pξ l n).measurable.comp measurable_fst
          have hm2 : Measurable (fun step : IntraStepSpace C N Ωξ ΩQ₁ ↦ step.2 l n) :=
            (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n).measurable.comp
              measurable_snd
          have hsg_sm : StronglyMeasurable (fun step : IntraStepSpace C N Ωξ ΩQ₁ ↦
              sg l n (wVec l) (step.1 l n)) :=
            (hsg l n).2.1.comp_measurable (measurable_const.prodMk hm1)
          exact hQ₁.2.1.comp_measurable (hsg_sm.measurable.prodMk hm2)
        have hdev_L2 : ∀ l n, MemLp (fun step : IntraStepSpace C N Ωξ ΩQ₁ ↦
            Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)) 2 PStepI := by
          intro l n
          have h1 := (memLp_quantized_stochGrad_comp (P₀ := Measure.dirac ()) hQ₁ (hsg l n)
            (hg_lip l n) stronglyMeasurable_const (memLp_const (wVec l))).2
          have hm : Measurable (fun z : Ωξ × ΩQ₁ ↦ ((), z)) :=
            measurable_const.prodMk measurable_id
          have hmp0 : MeasurePreserving (fun z : Ωξ × ΩQ₁ ↦ ((), z))
              ((Pξ l n).prod PQ₁) ((Measure.dirac ()).prod ((Pξ l n).prod PQ₁)) := by
            refine ⟨hm, ?_⟩
            ext s hs
            rw [Measure.map_apply hm hs, Measure.prod_apply hs, lintegral_dirac]
          exact (h1.comp_measurePreserving hmp0).comp_measurePreserving (hproj l n)
        have hint_dev : ∀ l n, Integrable (fun step : IntraStepSpace C N Ωξ ΩQ₁ ↦
            ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2) PStepI :=
          fun l n ↦ (hdev_L2 l n).integrable_norm_pow (by norm_num)
        have hK_L2 : MemLp (K wVec) 2 PStepI := by
          have heach : ∀ l : Fin C, MemLp (fun step ↦ K wVec step l) 2 PStepI := fun l ↦
            (memLp_const (wVec l)).sub
              (((memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦ hdev_L2 l n).const_smul
                (N l : ℝ)⁻¹).const_smul μ)
          have hmeas : StronglyMeasurable (K wVec) := by
            rw [stronglyMeasurable_iff_measurable]
            refine Measurable.of_eval fun l ↦ ?_
            have hsum_m : StronglyMeasurable (fun step : IntraStepSpace C N Ωξ ΩQ₁ ↦
                ∑ n : Fin (N l), Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)) :=
              Finset.stronglyMeasurable_fun_sum Finset.univ fun n _ ↦ hdev_meas l n
            exact (stronglyMeasurable_const.sub
              ((hsum_m.const_smul (N l : ℝ)⁻¹).const_smul μ)).measurable
          refine (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 ?_
          have hdom : Integrable (fun step ↦ ∑ l : Fin C, ‖K wVec step l‖ ^ 2) PStepI :=
            integrable_finsetSum Finset.univ fun l _ ↦ (heach l).integrable_norm_pow (by norm_num)
          refine hdom.mono' ((continuous_norm.pow 2).comp_stronglyMeasurable
            hmeas).aestronglyMeasurable (Eventually.of_forall fun step ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pi_norm_sq_le_sum_conv (K wVec step)
        have hint_rhs : Integrable (fun step : IntraStepSpace C N Ωξ ΩQ₁ ↦
            2 * (C : ℝ) * ‖wVec‖ ^ 2 + 2 * μ ^ 2 * ∑ l : Fin C, ∑ n : Fin (N l),
              ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2) PStepI :=
          (integrable_const _).add ((integrable_finsetSum Finset.univ fun l _ ↦
            integrable_finsetSum Finset.univ fun n _ ↦ hint_dev l n).const_mul _)
        have hpt_le : ∀ step : IntraStepSpace C N Ωξ ΩQ₁,
            ‖K wVec step‖ ^ 2 ≤ 2 * (C : ℝ) * ‖wVec‖ ^ 2 + 2 * μ ^ 2 * ∑ l : Fin C, ∑ n : Fin (N l),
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
                      ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2))) := by gcongr
                _ = 2 * μ ^ 2 * ((((N l : ℝ)⁻¹) ^ 2 * (N l : ℝ)) * ∑ n : Fin (N l),
                      ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2) := by ring
                _ ≤ 2 * μ ^ 2 * (1 * ∑ n : Fin (N l),
                      ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2) := by gcongr
                _ = 2 * μ ^ 2 * ∑ n : Fin (N l),
                      ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2 := by rw [one_mul]
          calc ‖K wVec step‖ ^ 2
              ≤ ∑ l : Fin C, ‖K wVec step l‖ ^ 2 := pi_norm_sq_le_sum_conv (K wVec step)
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
                    ≤ ∑ _l : Fin C, ‖wVec‖ ^ 2 := Finset.sum_le_sum fun l _ ↦
                        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm wVec l) 2
                  _ = (C : ℝ) * ‖wVec‖ ^ 2 := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = 2 * (C : ℝ) * ‖wVec‖ ^ 2 + 2 * μ ^ 2 * ∑ l : Fin C, ∑ n : Fin (N l),
                  ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2 := by ring
        have hm := integral_mono (hK_L2.integrable_norm_pow (by norm_num)) hint_rhs hpt_le
        rw [integral_add (integrable_const _) ((integrable_finsetSum Finset.univ fun l _ ↦
            integrable_finsetSum Finset.univ fun n _ ↦ hint_dev l n).const_mul _),
          integral_const, integral_const_mul,
          integral_finsetSum Finset.univ fun l _ ↦
            integrable_finsetSum Finset.univ fun n _ ↦ hint_dev l n] at hm
        simp_rw [integral_finsetSum Finset.univ fun n _ ↦ hint_dev _ n] at hm
        simp only [probReal_univ, smul_eq_mul, one_mul] at hm
        have hdev_bound : ∀ l n,
            ∫ step, ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2 ∂PStepI ≤
            (1 + q₁) * (2 * ‖g l n 0‖ ^ 2 + varBound) +
              ((1 + q₁) * (2 * L ^ 2)) * ‖wVec‖ ^ 2 := by
          intro l n
          have h1 := (memLp_quantized_stochGrad_comp (P₀ := Measure.dirac ()) hQ₁ (hsg l n)
            (hg_lip l n) stronglyMeasurable_const (memLp_const (wVec l))).2
          have hm0 : Measurable (fun z : Ωξ × ΩQ₁ ↦ ((), z)) :=
            measurable_const.prodMk measurable_id
          have hmp0 : MeasurePreserving (fun z : Ωξ × ΩQ₁ ↦ ((), z))
              ((Pξ l n).prod PQ₁) ((Measure.dirac ()).prod ((Pξ l n).prod PQ₁)) := by
            refine ⟨hm0, ?_⟩
            ext s hs
            rw [Measure.map_apply hm0 hs, Measure.prod_apply hs, lintegral_dirac]
          have hsq0 : Integrable (fun z : Ωξ × ΩQ₁ ↦ ‖Q₁ (sg l n (wVec l) z.1) z.2‖ ^ 2)
              ((Pξ l n).prod PQ₁) :=
            (h1.comp_measurePreserving hmp0).integrable_norm_pow (by norm_num)
          have hmap0 :
              ∫ step, ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2 ∂PStepI =
              ∫ z : Ωξ × ΩQ₁, ‖Q₁ (sg l n (wVec l) z.1) z.2‖ ^ 2 ∂((Pξ l n).prod PQ₁) := by
            rw [← (hproj l n).map_eq, integral_map (hproj l n).measurable.aemeasurable
              ((hproj l n).map_eq ▸ hsq0.aestronglyMeasurable)]
          rw [hmap0, integral_prod _ hsq0]
          have hint_R : Integrable (fun ξ : Ωξ ↦ (1 + q₁) * ‖sg l n (wVec l) ξ‖ ^ 2) (Pξ l n) :=
            ((memLp_and_sq_norm_stochGrad (hsg l n) (wVec l)).1.integrable_norm_pow
              (by norm_num)).const_mul _
          have h1q : 0 ≤ 1 + q₁ := by positivity [hQ₁.1]
          have hbw : ‖wVec l‖ ^ 2 ≤ ‖wVec‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm wVec l) 2
          have hgw := norm_lip_sq_le_conv (hg_lip l n) (wVec l)
          calc ∫ ξ : Ωξ, ∫ u : ΩQ₁, ‖Q₁ (sg l n (wVec l) ξ) u‖ ^ 2 ∂PQ₁ ∂(Pξ l n)
              ≤ ∫ ξ : Ωξ, (1 + q₁) * ‖sg l n (wVec l) ξ‖ ^ 2 ∂(Pξ l n) :=
                integral_mono hsq0.integral_prod_left hint_R
                  fun ξ ↦ (memLp_and_sq_norm_quantizer hQ₁ (sg l n (wVec l) ξ)).2
            _ = (1 + q₁) * ∫ ξ : Ωξ, ‖sg l n (wVec l) ξ‖ ^ 2 ∂(Pξ l n) :=
                integral_const_mul _ _
            _ ≤ (1 + q₁) * (‖g l n (wVec l)‖ ^ 2 + varBound) :=
                mul_le_mul_of_nonneg_left
                  (memLp_and_sq_norm_stochGrad (hsg l n) (wVec l)).2 h1q
            _ ≤ (1 + q₁) * (2 * ‖g l n 0‖ ^ 2 + 2 * L ^ 2 * ‖wVec l‖ ^ 2 + varBound) := by
                gcongr
            _ ≤ (1 + q₁) * (2 * ‖g l n 0‖ ^ 2 + 2 * L ^ 2 * ‖wVec‖ ^ 2 + varBound) := by
                gcongr
            _ = (1 + q₁) * (2 * ‖g l n 0‖ ^ 2 + varBound) +
                  ((1 + q₁) * (2 * L ^ 2)) * ‖wVec‖ ^ 2 := by ring
        have hsum_b :
            ∑ l : Fin C, ∑ n : Fin (N l),
              ∫ step, ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2 ∂PStepI ≤
            A₀ + B₀ * ‖wVec‖ ^ 2 := by
          calc ∑ l : Fin C, ∑ n : Fin (N l),
                ∫ step, ‖Q₁ (sg l n (wVec l) (step.1 l n)) (step.2 l n)‖ ^ 2 ∂PStepI
              ≤ ∑ l : Fin C, ∑ n : Fin (N l),
                  ((1 + q₁) * (2 * ‖g l n 0‖ ^ 2 + varBound) +
                    ((1 + q₁) * (2 * L ^ 2)) * ‖wVec‖ ^ 2) :=
                Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun n _ ↦ hdev_bound l n
            _ = A₀ + B₀ * ‖wVec‖ ^ 2 := by
                simp only [A₀, B₀, Finset.sum_add_distrib, ← Finset.sum_mul]
        exact hm.trans
          ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_b (by positivity))).trans
            (le_of_eq (by ring)))
      have hint_dom : Integrable (fun ωIntra ↦ aStep + bStep * ‖X ωIntra‖ ^ 2) PIntra :=
        (integrable_const _).add ((hX_L2.integrable_norm_pow (by norm_num)).const_mul _)
      have hint_psi : Integrable (fun ωIntra ↦ ∫ step, ‖K (X ωIntra) step‖ ^ 2 ∂PStepI) PIntra := by
        have hmeas_psi : StronglyMeasurable
            (fun wVec : Fin C → EuclideanSpace ℝ (Fin d) ↦
              ∫ step, ‖K wVec step‖ ^ 2 ∂PStepI) := by
          have hK_sm : StronglyMeasurable (Function.uncurry K) := by
            rw [stronglyMeasurable_iff_measurable]
            refine Measurable.of_eval fun l ↦ ?_
            have h1 : Measurable (fun p : (Fin C → EuclideanSpace ℝ (Fin d)) ×
                IntraStepSpace C N Ωξ ΩQ₁ ↦ p.1 l) :=
              (measurable_pi_apply l).comp measurable_fst
            have hsum : StronglyMeasurable (fun p : (Fin C → EuclideanSpace ℝ (Fin d)) ×
                IntraStepSpace C N Ωξ ΩQ₁ ↦
                ∑ n : Fin (N l), Q₁ (sg l n (p.1 l) (p.2.1 l n)) (p.2.2 l n)) := by
              refine Finset.stronglyMeasurable_fun_sum Finset.univ fun n _ ↦ ?_
              have hsg_e : StronglyMeasurable (fun p : (Fin C → EuclideanSpace ℝ (Fin d)) ×
                  IntraStepSpace C N Ωξ ΩQ₁ ↦ sg l n (p.1 l) (p.2.1 l n)) :=
                (hsg l n).2.1.comp_measurable (h1.prodMk ((measurable_pi_apply n).comp
                  ((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd))))
              have hu_e : Measurable (fun p : (Fin C → EuclideanSpace ℝ (Fin d)) ×
                  IntraStepSpace C N Ωξ ΩQ₁ ↦ p.2.2 l n) :=
                (measurable_pi_apply n).comp
                  ((measurable_pi_apply l).comp (measurable_snd.comp measurable_snd))
              exact hQ₁.2.1.comp_measurable (hsg_e.measurable.prodMk hu_e)
            exact (h1.stronglyMeasurable.sub
              ((hsum.const_smul (N l : ℝ)⁻¹).const_smul μ)).measurable
          exact ((continuous_norm.pow 2).comp_stronglyMeasurable hK_sm).integral_prod_right'
        refine hint_dom.mono' (hmeas_psi.comp_measurable hX_meas.measurable).aestronglyMeasurable
          (Eventually.of_forall fun ωIntra ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        exact hK_le (X ωIntra)
      have hLHS_eq :
          ∫ ωIntra, ‖fun l : Fin C ↦ qhetFedIntraTraj sg Q₁ μ (m + 1) w₀
            (fun l' n i ↦ (ωIntra i).1 l' n) (fun l' n i ↦ (ωIntra i).2 l' n)
            l (k + 1) hk‖ ^ 2 ∂PIntra =
          ∫ ωIntra, ‖K (X ωIntra) (ωIntra kFin)‖ ^ 2 ∂PIntra := rfl
      calc ∫ ωIntra, ‖fun l : Fin C ↦ qhetFedIntraTraj sg Q₁ μ (m + 1) w₀
              (fun l' n i ↦ (ωIntra i).1 l' n) (fun l' n i ↦ (ωIntra i).2 l' n)
              l (k + 1) hk‖ ^ 2 ∂PIntra
          = ∫ ωIntra, ‖K (X ωIntra) (ωIntra kFin)‖ ^ 2 ∂PIntra := hLHS_eq
        _ = ∫ ωIntra, ∫ step, ‖K (X ωIntra) step‖ ^ 2 ∂PStepI ∂PIntra := hstep
        _ ≤ ∫ ωIntra, (aStep + bStep * ‖X ωIntra‖ ^ 2) ∂PIntra :=
            integral_mono hint_psi hint_dom fun ωIntra ↦ hK_le (X ωIntra)
        _ = aStep + bStep * ∫ ωIntra, ‖X ωIntra‖ ^ 2 ∂PIntra := by
            rw [integral_add (integrable_const _)
              ((hX_L2.integrable_norm_pow (by norm_num)).const_mul _),
              integral_const, integral_const_mul]
            simp only [probReal_univ, smul_eq_mul, one_mul]
            rfl
        _ ≤ aStep + bStep * (A + B * ‖w₀‖ ^ 2) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih_bound w₀) hbStep)
        _ = (aStep + bStep * A) + (bStep * B) * ‖w₀‖ ^ 2 := by ring

/-- Affine-in-`‖w₀‖^2` second-moment growth bound for `qhetFedLocalTraj`. -/
theorem qhetFedLocalTraj_sq_norm_growth {d : ℕ} {Ωξ : Type*} [MeasurableSpace Ωξ]
    (Pξ : Measure Ωξ) [IsProbabilityMeasure Pξ]
    {sg : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {varBound L : ℝ}
    (hsg : IsUnbiasedStochGrad Pξ sg g varBound)
    (hg_lip : ∀ w₁ w₂, ‖g w₁ - g w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (γ : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ wStart : EuclideanSpace ℝ (Fin d),
        ∫ ξLoc : Fin γ → Ωξ, ‖qhetFedLocalTraj sg μ γ wStart ξLoc γ le_rfl‖ ^ 2
          ∂(Measure.pi fun _ : Fin γ ↦ Pξ) ≤ A + B * ‖wStart‖ ^ 2 := by
  let a₀ : ℝ := 2 * μ ^ 2 * (2 * ‖g 0‖ ^ 2 + varBound)
  let b₀ : ℝ := 2 + 2 * μ ^ 2 * (2 * L ^ 2)
  have ha₀ : 0 ≤ a₀ := by have := hsg.1; positivity
  have hb₀ : 0 ≤ b₀ := by positivity
  have hgen : ∀ k (hk : k ≤ γ), ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ wStart : EuclideanSpace ℝ (Fin d),
        ∫ ξLoc : Fin γ → Ωξ, ‖qhetFedLocalTraj sg μ γ wStart ξLoc k hk‖ ^ 2
          ∂(Measure.pi fun _ : Fin γ ↦ Pξ) ≤ A + B * ‖wStart‖ ^ 2 := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨0, 1, le_rfl, zero_le_one, fun wStart ↦ ?_⟩
      simp_rw [qhetFedLocalTraj_zero]
      rw [integral_const, probReal_univ]
      simp
    | succ k ih =>
      obtain ⟨A, B, hA, hB, ih_bound⟩ := ih (Nat.le_of_succ_le hk)
      refine ⟨a₀ + b₀ * A, b₀ * B, by positivity, by positivity, fun wStart ↦ ?_⟩
      cases γ with
      | zero => omega
      | succ m =>
        let PBatch := Measure.pi fun _ : Fin (m + 1) ↦ Pξ
        let kFin : Fin (m + 1) := ⟨k, hk⟩
        let X : (Fin (m + 1) → Ωξ) → EuclideanSpace ℝ (Fin d) := fun ξLoc ↦
          qhetFedLocalTraj sg μ (m + 1) wStart ξLoc k (Nat.le_of_succ_le hk)
        have hX_indep : ∀ ξLoc u, X (Function.update ξLoc kFin u) = X ξLoc := fun ξLoc u ↦
          qhetFedLocalTraj_indep sg μ (m + 1) wStart k (Nat.le_of_succ_le hk) _ _ fun p hp ↦
            Function.update_of_ne (Fin.ne_of_lt hp) u ξLoc
        obtain ⟨hX_meas, hX_L2⟩ := memLp_qhetFedLocalTraj Pξ hsg hg_lip μ (m + 1) wStart
          k (Nat.le_of_succ_le hk)
        have hsucc_L2 := (memLp_qhetFedLocalTraj Pξ hsg hg_lip μ (m + 1) wStart (k + 1) hk).2
        have hint_succ : Integrable (fun ξLoc : Fin (m + 1) → Ωξ ↦
            ‖X ξLoc - μ • sg (X ξLoc) (ξLoc kFin)‖ ^ 2) PBatch :=
          hsucc_L2.integrable_norm_pow (by norm_num)
        have hstep := integral_comp_fin_step kFin hX_indep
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
          have hgw := norm_lip_sq_le_conv hg_lip w
          have hsg_b := (memLp_and_sq_norm_stochGrad hsg w).2
          nlinarith
        have hpsi_meas : StronglyMeasurable
            (fun w : EuclideanSpace ℝ (Fin d) ↦ ∫ ξ, ‖w - μ • sg w ξ‖ ^ 2 ∂Pξ) :=
          ((continuous_norm.pow 2).comp_stronglyMeasurable
            (measurable_fst.stronglyMeasurable.sub (hsg.2.1.const_smul μ))).integral_prod_right'
        have hint_dom : Integrable (fun ξLoc : Fin (m + 1) → Ωξ ↦ a₀ + b₀ * ‖X ξLoc‖ ^ 2)
            PBatch :=
          (integrable_const a₀).add ((hX_L2.integrable_norm_pow (by norm_num)).const_mul b₀)
        have hint_psi : Integrable (fun ξLoc : Fin (m + 1) → Ωξ ↦
            ∫ ξ, ‖X ξLoc - μ • sg (X ξLoc) ξ‖ ^ 2 ∂Pξ) PBatch := by
          refine hint_dom.mono' (hpsi_meas.comp_measurable hX_meas.measurable).aestronglyMeasurable
            (Eventually.of_forall fun ξLoc ↦ ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact hK_le (X ξLoc)
        calc ∫ ξLoc : Fin (m + 1) → Ωξ,
              ‖qhetFedLocalTraj sg μ (m + 1) wStart ξLoc (k + 1) hk‖ ^ 2 ∂PBatch
            = ∫ ξLoc : Fin (m + 1) → Ωξ, ∫ ξ, ‖X ξLoc - μ • sg (X ξLoc) ξ‖ ^ 2 ∂Pξ ∂PBatch :=
              hstep
          _ ≤ ∫ ξLoc : Fin (m + 1) → Ωξ, (a₀ + b₀ * ‖X ξLoc‖ ^ 2) ∂PBatch :=
              integral_mono hint_psi hint_dom fun ξLoc ↦ hK_le (X ξLoc)
          _ = a₀ + b₀ * ∫ ξLoc : Fin (m + 1) → Ωξ,
                ‖qhetFedLocalTraj sg μ (m + 1) wStart ξLoc k (Nat.le_of_succ_le hk)‖ ^ 2
                ∂PBatch := by
              rw [integral_add (integrable_const _)
                ((hX_L2.integrable_norm_pow (by norm_num)).const_mul _),
                integral_const, integral_const_mul]
              simp only [probReal_univ, smul_eq_mul, one_mul]
              rfl
          _ ≤ a₀ + b₀ * (A + B * ‖wStart‖ ^ 2) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih_bound wStart) hb₀)
          _ = (a₀ + b₀ * A) + (b₀ * B) * ‖wStart‖ ^ 2 := by ring
  exact hgen γ le_rfl

end JointMeasurabilityAndInnerGrowth

end Papers.arxiv_2403_01540
