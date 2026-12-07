module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Iterative
   approximations of periodic trajectories for nonlinear systems with discontinuous inputs",
   arXiv:2401.00310 (v4), https://arxiv.org/abs/2401.00310v4, DOI:
   https://doi.org/10.1109/LCSYS.2025.3579409. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00310.NewtonBounds
public import Papers.arxiv_2401_00310.NewtonHessian

import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Second Fréchet Derivative and Lipschitz Bounds for the Periodic Defect Operator

This module formalizes the second Fréchet derivative $P''(x)$ (equations (A.4)–(A.7)) and the
Appendix operator-norm and Lipschitz bounds (equation (A.8)) for the periodic defect operator
$P(x) = \mathcal{F}(x) - x$ of Zuyev and Benner (`arXiv:2401.00310v4`):

- Bilinear Volterra operator (`periodicVolterraSecondCLM`) and second Fréchet derivative $P''(x)$
  in (A.4)–(A.7) (`periodicDefectSecondDerivCLM`, `hasFDerivAt_periodicDefectDerivCLM`).
- The operator norm bound $\|P''(x)\| \le \rho_2$ in (A.8)
  (`norm_periodicDefectSecondDerivCLM_apply_le`, `norm_periodicDefectSecondDerivCLM_le`) and the
  resulting mean-value Lipschitz bound on $P'$ (`norm_periodicDefectDerivCLM_sub_le`).

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2401_00310

/-! ### Second Fréchet Derivative $P''(x)$ and Lipschitz Bounds (Equations (A.4)–(A.8)) -/

private lemma continuous_g''_apply {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g'' (trajAt hτ x s)))
    (x₂ x₁ : TrajSpace n τ) :
    Continuous (fun s ↦ g'' (trajAt hτ x s) (trajAt hτ x₂ s) (trajAt hτ x₁ s)) :=
  (hcont.clm_apply (continuous_trajAt hτ x₂)).clm_apply (continuous_trajAt hτ x₁)

private lemma integrableOn_g''_apply {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g'' (trajAt hτ x s)))
    (x₂ x₁ : TrajSpace n τ) :
    IntegrableOn (fun s ↦ g'' (trajAt hτ x s) (trajAt hτ x₂ s) (trajAt hτ x₁ s))
      (Set.Icc 0 τ) volume :=
  (continuous_g''_apply hτ hcont x₂ x₁).continuousOn.integrableOn_Icc

private lemma intervalIntegrable_exp_g''_apply {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g'' (trajAt hτ x s)))
    (x₂ x₁ : TrajSpace n τ) (t a b : ℝ) :
    IntervalIntegrable
      (fun s ↦ matExpCLM A (t - s) (g'' (trajAt hτ x s) (trajAt hτ x₂ s) (trajAt hτ x₁ s)))
      volume a b :=
  (((continuous_matExpCLM A).comp (continuous_const.sub continuous_id)).clm_apply
    (continuous_g''_apply hτ hcont x₂ x₁)).intervalIntegrable a b

private lemma norm_volterra_g''_le {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g'' (trajAt hτ x s)))
    (x₂ x₁ : TrajSpace n τ) :
    ‖volterraForcingTraj hτ A
        (fun s ↦ g'' (trajAt hτ x s) (trajAt hτ x₂ s) (trajAt hτ x₁ s))‖ ≤
      (τ * sSup ((fun s ↦ ‖matExp A s‖) '' Set.Icc (-τ) τ) *
        sSup ((fun s ↦ ‖g'' (trajAt hτ x s)‖) '' Set.Icc 0 τ) * ‖x₂‖) * ‖x₁‖ := by
  let K₁ := sSup ((fun s ↦ ‖matExp A s‖) '' Set.Icc (-τ) τ)
  let K₂ := sSup ((fun s ↦ ‖g'' (trajAt hτ x s)‖) '' Set.Icc 0 τ)
  have hbdd₁ : BddAbove ((fun s ↦ ‖matExp A s‖) '' Set.Icc (-τ) τ) :=
    (isCompact_Icc.image (continuous_matExp A).norm).bddAbove
  have hbdd₂ : BddAbove ((fun s ↦ ‖g'' (trajAt hτ x s)‖) '' Set.Icc 0 τ) :=
    (isCompact_Icc.image hcont.norm).bddAbove
  have hK₁0 : 0 ≤ K₁ := le_csSup_of_le hbdd₁ ⟨0, ⟨by linarith, hτ⟩, rfl⟩ (norm_nonneg _)
  have hK₂0 : 0 ≤ K₂ := le_csSup_of_le hbdd₂ ⟨0, Set.left_mem_Icc.mpr hτ, rfl⟩ (norm_nonneg _)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [volterraForcingTraj_apply_of_integrableOn hτ A (integrableOn_g''_apply hτ hcont x₂ x₁) t]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have htτ : (t : ℝ) ≤ τ := t.2.2
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := K₁ * K₂ * ‖x₂‖ * ‖x₁‖) (a := (0 : ℝ)) (b := (t : ℝ)) fun s hs ↦ by
      rw [Set.uIoc_of_le ht0] at hs
      have hs_mem : s ∈ Set.Icc 0 τ := ⟨le_of_lt hs.1, hs.2.trans htτ⟩
      have hts_mem : (t : ℝ) - s ∈ Set.Icc (-τ) τ :=
        ⟨by linarith [hs.2, ht0], by linarith [hs.1, htτ]⟩
      have h1 : ‖matExpCLM A ((t : ℝ) - s)‖ ≤ K₁ := by
        rw [norm_matExpCLM]
        exact le_csSup hbdd₁ ⟨(t : ℝ) - s, hts_mem, rfl⟩
      have h2 : ‖g'' (trajAt hτ x s)‖ ≤ K₂ := le_csSup hbdd₂ ⟨s, hs_mem, rfl⟩
      have h3 : ‖g'' (trajAt hτ x s) (trajAt hτ x₂ s) (trajAt hτ x₁ s)‖ ≤
          K₂ * ‖x₂‖ * ‖x₁‖ := by
        calc ‖g'' (trajAt hτ x s) (trajAt hτ x₂ s) (trajAt hτ x₁ s)‖
            ≤ ‖g'' (trajAt hτ x s) (trajAt hτ x₂ s)‖ * ‖trajAt hτ x₁ s‖ :=
              (g'' (trajAt hτ x s) (trajAt hτ x₂ s)).le_opNorm _
          _ ≤ (‖g'' (trajAt hτ x s)‖ * ‖trajAt hτ x₂ s‖) * ‖trajAt hτ x₁ s‖ :=
              mul_le_mul_of_nonneg_right ((g'' (trajAt hτ x s)).le_opNorm _) (norm_nonneg _)
          _ ≤ (K₂ * ‖x₂‖) * ‖x₁‖ :=
              mul_le_mul (mul_le_mul h2 (norm_trajAt_le hτ x₂ s) (norm_nonneg _) hK₂0)
                (norm_trajAt_le hτ x₁ s) (norm_nonneg _) (mul_nonneg hK₂0 (norm_nonneg x₂))
      calc ‖matExpCLM A ((t : ℝ) - s) (g'' (trajAt hτ x s) (trajAt hτ x₂ s) (trajAt hτ x₁ s))‖
          ≤ ‖matExpCLM A ((t : ℝ) - s)‖ *
              ‖g'' (trajAt hτ x s) (trajAt hτ x₂ s) (trajAt hτ x₁ s)‖ :=
            (matExpCLM A ((t : ℝ) - s)).le_opNorm _
        _ ≤ K₁ * (K₂ * ‖x₂‖ * ‖x₁‖) := mul_le_mul h1 h3 (norm_nonneg _) hK₁0
        _ = K₁ * K₂ * ‖x₂‖ * ‖x₁‖ := by ring
  rw [sub_zero, abs_of_nonneg ht0] at hle
  calc ‖∫ s in (0 : ℝ)..(t : ℝ),
          matExpCLM A ((t : ℝ) - s) (g'' (trajAt hτ x s) (trajAt hτ x₂ s) (trajAt hτ x₁ s))‖
      ≤ K₁ * K₂ * ‖x₂‖ * ‖x₁‖ * (t : ℝ) := hle
    _ ≤ K₁ * K₂ * ‖x₂‖ * ‖x₁‖ * τ := mul_le_mul_of_nonneg_left htτ (by positivity)
    _ = (τ * K₁ * K₂ * ‖x₂‖) * ‖x₁‖ := by ring

private noncomputable def periodicVolterraSecondInnerCLM {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g'' (trajAt hτ x s)))
    (x₂ : TrajSpace n τ) : TrajSpace n τ →L[ℝ] TrajSpace n τ :=
  LinearMap.mkContinuous
    { toFun := fun x₁ ↦
        volterraForcingTraj hτ A
          (fun s ↦ g'' (trajAt hτ x s) (trajAt hτ x₂ s) (trajAt hτ x₁ s))
      map_add' := fun u₁ v₁ ↦ by
        apply ContinuousMap.ext; intro t
        rw [volterraForcingTraj_apply_of_integrableOn hτ A
            (integrableOn_g''_apply hτ hcont x₂ (u₁ + v₁)),
          ContinuousMap.add_apply,
          volterraForcingTraj_apply_of_integrableOn hτ A (integrableOn_g''_apply hτ hcont x₂ u₁),
          volterraForcingTraj_apply_of_integrableOn hτ A (integrableOn_g''_apply hτ hcont x₂ v₁)]
        have h1 := intervalIntegrable_exp_g''_apply hτ A hcont x₂ u₁ (t : ℝ) 0 (t : ℝ)
        have h2 := intervalIntegrable_exp_g''_apply hτ A hcont x₂ v₁ (t : ℝ) 0 (t : ℝ)
        rw [← intervalIntegral.integral_add h1 h2]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp [trajAt_add, map_add]
      map_smul' := fun c u₁ ↦ by
        apply ContinuousMap.ext; intro t
        rw [volterraForcingTraj_apply_of_integrableOn hτ A
            (integrableOn_g''_apply hτ hcont x₂ (c • u₁)),
          RingHom.id_apply, ContinuousMap.smul_apply,
          volterraForcingTraj_apply_of_integrableOn hτ A (integrableOn_g''_apply hτ hcont x₂ u₁),
          ← intervalIntegral.integral_smul c]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp [trajAt_smul, map_smul] }
    (τ * sSup ((fun s ↦ ‖matExp A s‖) '' Set.Icc (-τ) τ) *
      sSup ((fun s ↦ ‖g'' (trajAt hτ x s)‖) '' Set.Icc 0 τ) * ‖x₂‖)
    (norm_volterra_g''_le hτ A hcont x₂)

/-- Bilinear Volterra operator $(x^2, x^1) \mapsto \left(t \mapsto \int_0^t e^{(t-s)A}
g''(x(s))(x^2(s), x^1(s))\,ds\right)$. -/
noncomputable def periodicVolterraSecondCLM {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n)
    (x : TrajSpace n τ) : TrajSpace n τ →L[ℝ] TrajSpace n τ →L[ℝ] TrajSpace n τ := by
  classical
  exact if hcont : Continuous (fun s ↦ g'' (trajAt hτ x s)) then
    LinearMap.mkContinuous
      { toFun := fun x₂ ↦ periodicVolterraSecondInnerCLM hτ A hcont x₂
        map_add' := fun u₂ v₂ ↦ by
          ext x₁ t : 2
          change volterraForcingTraj hτ A
              (fun s ↦ g'' (trajAt hτ x s) (trajAt hτ (u₂ + v₂) s) (trajAt hτ x₁ s)) t =
            volterraForcingTraj hτ A
              (fun s ↦ g'' (trajAt hτ x s) (trajAt hτ u₂ s) (trajAt hτ x₁ s)) t +
            volterraForcingTraj hτ A
              (fun s ↦ g'' (trajAt hτ x s) (trajAt hτ v₂ s) (trajAt hτ x₁ s)) t
          rw [volterraForcingTraj_apply_of_integrableOn hτ A
              (integrableOn_g''_apply hτ hcont (u₂ + v₂) x₁),
            volterraForcingTraj_apply_of_integrableOn hτ A (integrableOn_g''_apply hτ hcont u₂ x₁),
            volterraForcingTraj_apply_of_integrableOn hτ A (integrableOn_g''_apply hτ hcont v₂ x₁)]
          have h1 := intervalIntegrable_exp_g''_apply hτ A hcont u₂ x₁ (t : ℝ) 0 (t : ℝ)
          have h2 := intervalIntegrable_exp_g''_apply hτ A hcont v₂ x₁ (t : ℝ) 0 (t : ℝ)
          rw [← intervalIntegral.integral_add h1 h2]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          simp [trajAt_add, map_add]
        map_smul' := fun c u₂ ↦ by
          ext x₁ t : 2
          change volterraForcingTraj hτ A
              (fun s ↦ g'' (trajAt hτ x s) (trajAt hτ (c • u₂) s) (trajAt hτ x₁ s)) t =
            c • volterraForcingTraj hτ A
              (fun s ↦ g'' (trajAt hτ x s) (trajAt hτ u₂ s) (trajAt hτ x₁ s)) t
          rw [volterraForcingTraj_apply_of_integrableOn hτ A
              (integrableOn_g''_apply hτ hcont (c • u₂) x₁),
            volterraForcingTraj_apply_of_integrableOn hτ A (integrableOn_g''_apply hτ hcont u₂ x₁),
            ← intervalIntegral.integral_smul c]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          simp [trajAt_smul, map_smul] }
      (τ * sSup ((fun s ↦ ‖matExp A s‖) '' Set.Icc (-τ) τ) *
        sSup ((fun s ↦ ‖g'' (trajAt hτ x s)‖) '' Set.Icc 0 τ))
      (fun x₂ ↦ by
        have hbdd₁ : BddAbove ((fun s ↦ ‖matExp A s‖) '' Set.Icc (-τ) τ) :=
          (isCompact_Icc.image (continuous_matExp A).norm).bddAbove
        have hbdd₂ : BddAbove ((fun s ↦ ‖g'' (trajAt hτ x s)‖) '' Set.Icc 0 τ) :=
          (isCompact_Icc.image hcont.norm).bddAbove
        have hK₁0 : 0 ≤ sSup ((fun s ↦ ‖matExp A s‖) '' Set.Icc (-τ) τ) :=
          le_csSup_of_le hbdd₁ ⟨0, ⟨by linarith, hτ⟩, rfl⟩ (norm_nonneg _)
        have hK₂0 : 0 ≤ sSup ((fun s ↦ ‖g'' (trajAt hτ x s)‖) '' Set.Icc 0 τ) :=
          le_csSup_of_le hbdd₂ ⟨0, Set.left_mem_Icc.mpr hτ, rfl⟩ (norm_nonneg _)
        exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
          (norm_volterra_g''_le hτ A hcont x₂))
  else 0

theorem periodicVolterraSecondCLM_apply_of_continuous {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g'' (trajAt hτ x s)))
    (x₂ x₁ : TrajSpace n τ) :
    periodicVolterraSecondCLM hτ A g'' x x₂ x₁ =
      volterraForcingTraj hτ A
        (fun s ↦ g'' (trajAt hτ x s) (trajAt hτ x₂ s) (trajAt hτ x₁ s)) := by
  unfold periodicVolterraSecondCLM
  rw [dite_eq_left_of_eq_true (eq_true hcont)]
  rfl

/-- **Appendix equation (A.7)**: second Fréchet derivative $P''(x)$ of the
periodic defect operator $P(x) = \mathcal{F}(x) - x$:
$$P''(x)(x^2, x^1)(t) = \int_0^t e^{(t-s)A} g''(x(s))(x^2(s), x^1(s))\,ds
+ e^{tA}(e^{-\tau A} - I)^{-1} \int_0^\tau e^{-sA} g''(x(s))(x^2(s), x^1(s))\,ds.$$ -/
noncomputable def periodicDefectSecondDerivCLM {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n)
    (x : TrajSpace n τ) : TrajSpace n τ →L[ℝ] TrajSpace n τ →L[ℝ] TrajSpace n τ :=
  (ContinuousLinearMap.compL ℝ (TrajSpace n τ) (TrajSpace n τ) (TrajSpace n τ)
    (periodicBoundaryLiftCLM hτ A)).comp (periodicVolterraSecondCLM hτ A g'' x)

theorem periodicDefectSecondDerivCLM_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n)
    (x : TrajSpace n τ) :
    periodicDefectSecondDerivCLM hτ A g'' x =
      (ContinuousLinearMap.compL ℝ (TrajSpace n τ) (TrajSpace n τ) (TrajSpace n τ)
        (periodicBoundaryLiftCLM hτ A)).comp (periodicVolterraSecondCLM hτ A g'' x) := by rfl

/-- Explicit evaluation of `periodicDefectSecondDerivCLM` matching Appendix equation (A.7). -/
theorem periodicDefectSecondDerivCLM_apply_eval {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g'' (trajAt hτ x s)))
    (x₂ x₁ : TrajSpace n τ) (t : TimeInterval τ) :
    periodicDefectSecondDerivCLM hτ A g'' x x₂ x₁ t =
      (∫ s in (0 : ℝ)..(t : ℝ),
        matExpCLM A ((t : ℝ) - s) (g'' (trajAt hτ x s) (trajAt hτ x₂ s) (trajAt hτ x₁ s))) +
      matExpCLM A (t : ℝ)
        (matCLM (matExp A (-τ) - 1)⁻¹
          (∫ s in (0 : ℝ)..τ,
            matExpCLM A (-s) (g'' (trajAt hτ x s) (trajAt hτ x₂ s) (trajAt hτ x₁ s)))) := by
  rw [periodicDefectSecondDerivCLM_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    periodicVolterraSecondCLM_apply_of_continuous hτ A hcont x₂ x₁,
    periodicBoundaryLiftCLM_def]
  simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    evalTrajCLM_apply, ContinuousMap.add_apply, expTrajCLM_apply,
    volterraForcingTraj_apply_of_integrableOn hτ A (integrableOn_g''_apply hτ hcont x₂ x₁) t,
    volterraForcingTraj_apply_of_integrableOn hτ A (integrableOn_g''_apply hτ hcont x₂ x₁)
      (finalTime hτ), coe_finalTime]
  congr 3
  have hint := intervalIntegrable_exp_g''_apply hτ A hcont x₂ x₁ τ 0 τ
  rw [← (matExpCLM A (-τ)).intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← matExpCLM_add_apply, show -τ + (τ - s) = -s by ring]

private lemma continuousOn_g'_of_hasHessianBoundOn {n : ℕ} {D : Set (StateVec n)}
    {g : StateVec n → StateVec n}
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n} {Hbar : ℝ}
    (hA6 : HasHessianBoundOn D g g' g'' Hbar) :
    ContinuousOn g' D := by
  have h1 : ContinuousOn (fun ζ ↦ matCLM (g' ζ)) D :=
    fun ξ hξ ↦ ((hasHessianBoundOn_iff.mp hA6).2.2.2.1 ξ hξ).continuousAt.continuousWithinAt
  have h2 : Continuous (matFromCLM (n := n)) := by
    refine Isometry.continuous (isometry_iff_dist_eq.mpr fun L₁ L₂ ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, matFromCLM_def, matFromCLM_def, ← map_sub, ← matFromCLM_def,
      norm_matFromCLM]
  have hcomp : ContinuousOn (fun ζ ↦ matFromCLM (matCLM (g' ζ))) D := h2.comp_continuousOn h1
  simpa only [matFromCLM_matCLM] using hcomp

private lemma hasFDerivAt_periodicVolterraLinearCLM {n : ℕ} {τ Hbar : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {D : Set (StateVec n)} (hD_open : IsOpen D)
    {g : StateVec n → StateVec n} {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n}
    (hA6 : HasHessianBoundOn D g g' g'' Hbar)
    {x : TrajSpace n τ} (hx : TrajectoryInDomain D x) :
    HasFDerivAt (periodicVolterraLinearCLM hτ A g')
      (periodicVolterraSecondCLM hτ A g'' x) x := by
  have hA6' := hasHessianBoundOn_iff.mp hA6
  have hg'_cont : ContinuousOn g' D := continuousOn_g'_of_hasHessianBoundOn hA6
  have hcont_g' : Continuous (fun s ↦ g' (trajAt hτ x s)) :=
    hg'_cont.comp_continuous (continuous_trajAt hτ x) fun s ↦ hx.trajAt_mem hτ s
  have hcont_g'' : Continuous (fun s ↦ g'' (trajAt hτ x s)) :=
    hA6'.2.2.2.2.1.comp_continuous (continuous_trajAt hτ x) fun s ↦ hx.trajAt_mem hτ s
  obtain ⟨K, hK_comp, hK_sub, δ, hδ_pos, hK_ball⟩ :=
    exists_compact_nbhd_subset_isOpen hτ hD_open hx
  obtain ⟨E₀, hE₀⟩ := (isCompact_Icc (a := -τ) (b := τ)).exists_bound_of_continuousOn
    (continuous_matExp A).continuousOn
  have hE₀_nn : 0 ≤ E₀ := (norm_nonneg (matExp A 0)).trans (hE₀ 0 ⟨by linarith, hτ⟩)
  have hunif : UniformContinuousOn g'' K :=
    hK_comp.uniformContinuousOn_of_continuous (hA6'.2.2.2.2.1.mono hK_sub)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set Mfac : ℝ := τ * E₀ + 1
  have hMfac : 0 < Mfac := by positivity
  have hε : 0 < c / Mfac := div_pos hc hMfac
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hunif (c / Mfac) hε
  filter_upwards [Metric.ball_mem_nhds (0 : TrajSpace n τ) (lt_min hδ_pos hη_pos)] with h hh
  have hh_lt : ‖h‖ < min δ η := by simpa using hh
  have hh_δ : ‖h‖ ≤ δ := hh_lt.le.trans (min_le_left _ _)
  have hh_η : ‖h‖ < η := hh_lt.trans_le (min_le_right _ _)
  have hxh_dom : TrajectoryInDomain D (x + h) := by
    rw [trajectoryInDomain_iff]
    intro t
    have hdist : dist ((x + h) t) (x t) ≤ δ := by
      rw [ContinuousMap.add_apply, dist_eq_norm, add_sub_cancel_left]
      exact (ContinuousMap.norm_coe_le_norm h t).trans hh_δ
    exact hK_sub (hK_ball t (Metric.mem_closedBall.mpr hdist))
  have hcont_g'_xh : Continuous (fun s ↦ g' (trajAt hτ (x + h) s)) :=
    hg'_cont.comp_continuous (continuous_trajAt hτ (x + h)) fun s ↦ hxh_dom.trajAt_mem hτ s
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc.le (norm_nonneg h)) fun δx ↦ ?_
  refine (ContinuousMap.norm_le _
    (mul_nonneg (mul_nonneg hc.le (norm_nonneg h)) (norm_nonneg δx))).mpr fun t ↦ ?_
  simp only [sub_apply, ContinuousMap.sub_apply]
  rw [periodicVolterraLinearCLM_apply_eval hτ A hcont_g'_xh δx t,
    periodicVolterraLinearCLM_apply_eval hτ A hcont_g' δx t,
    periodicVolterraSecondCLM_apply_of_continuous hτ A hcont_g'' h δx,
    volterraForcingTraj_apply_of_integrableOn hτ A (integrableOn_g''_apply hτ hcont_g'' h δx) t]
  have hmat : Continuous (matCLM (n := n)) := by
    have heq : (matCLM (n := n)) = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) :=
      funext matCLM_def
    rw [heq]
    exact Matrix.continuous_toEuclideanCLM
  have hint₁ : IntervalIntegrable
      (fun s ↦ matExpCLM A ((t : ℝ) - s) (matCLM (g' (trajAt hτ (x + h) s)) (trajAt hτ δx s)))
      volume 0 (t : ℝ) :=
    (((continuous_matExpCLM A).comp (continuous_const.sub continuous_id)).clm_apply
      (((hmat.comp hcont_g'_xh).clm_apply
        (continuous_trajAt hτ δx)))).intervalIntegrable 0 (t : ℝ)
  have hint₂ : IntervalIntegrable
      (fun s ↦ matExpCLM A ((t : ℝ) - s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s)))
      volume 0 (t : ℝ) :=
    (((continuous_matExpCLM A).comp (continuous_const.sub continuous_id)).clm_apply
      (((hmat.comp hcont_g').clm_apply
        (continuous_trajAt hτ δx)))).intervalIntegrable 0 (t : ℝ)
  have hint₃ : IntervalIntegrable
      (fun s ↦ matExpCLM A ((t : ℝ) - s) (g'' (trajAt hτ x s) (trajAt hτ h s) (trajAt hτ δx s)))
      volume 0 (t : ℝ) :=
    intervalIntegrable_exp_g''_apply hτ A hcont_g'' h δx (t : ℝ) 0 (t : ℝ)
  rw [← intervalIntegral.integral_sub hint₁ hint₂,
    ← intervalIntegral.integral_sub (hint₁.sub hint₂) hint₃]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s ↦
      matExpCLM A ((t : ℝ) - s) (matCLM (g' (trajAt hτ (x + h) s)) (trajAt hτ δx s)) -
      matExpCLM A ((t : ℝ) - s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s)) -
      matExpCLM A ((t : ℝ) - s) (g'' (trajAt hτ x s) (trajAt hτ h s) (trajAt hτ δx s)))
    (C := E₀ * (c / Mfac * ‖h‖ * ‖δx‖)) (a := (0 : ℝ)) (b := (t : ℝ)) fun s hs ↦ by
      rw [Set.uIoc_of_le t.2.1] at hs
      have hs_mem : s ∈ Set.Icc 0 τ := ⟨hs.1.le, hs.2.trans t.2.2⟩
      have hts_mem : (t : ℝ) - s ∈ Set.Icc (-τ) τ :=
        ⟨by linarith [hs.2, t.2.1], by linarith [hs.1, t.2.2]⟩
      let t₀ : TimeInterval τ := ⟨s, hs_mem⟩
      have hE : ‖matExpCLM A ((t : ℝ) - s)‖ ≤ E₀ := by
        rw [norm_matExpCLM]
        exact hE₀ ((t : ℝ) - s) hts_mem
      have hBs_sub : Metric.closedBall (x t₀) ‖h‖ ⊆ K :=
        (Metric.closedBall_subset_closedBall hh_δ).trans (hK_ball t₀)
      have hxt_K : x t₀ ∈ K := hK_ball t₀ (Metric.mem_closedBall_self hδ_pos.le)
      let φ : StateVec n → StateVec n →L[ℝ] StateVec n :=
        fun ξ ↦ matCLM (g' ξ) - g'' (x t₀) ξ
      have hφ_deriv : ∀ ξ ∈ Metric.closedBall (x t₀) ‖h‖,
          HasFDerivWithinAt φ (g'' ξ - g'' (x t₀)) (Metric.closedBall (x t₀) ‖h‖) ξ :=
        fun ξ hξ ↦
          ((hA6'.2.2.2.1 ξ (hK_sub (hBs_sub hξ))).hasFDerivWithinAt).sub
            (g'' (x t₀)).hasFDerivWithinAt
      have hφ_norm : ∀ ξ ∈ Metric.closedBall (x t₀) ‖h‖,
          ‖g'' ξ - g'' (x t₀)‖ ≤ c / Mfac := fun ξ hξ ↦ by
        rw [← dist_eq_norm]
        exact (hη ξ (hBs_sub hξ) (x t₀) hxt_K ((Metric.mem_closedBall.mp hξ).trans_lt hh_η)).le
      have hxt_mem : x t₀ ∈ Metric.closedBall (x t₀) ‖h‖ :=
        Metric.mem_closedBall_self (norm_nonneg h)
      have hxht_mem : x t₀ + h t₀ ∈ Metric.closedBall (x t₀) ‖h‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact ContinuousMap.norm_coe_le_norm h t₀
      have hmvt := (convex_closedBall (x t₀) ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
        hφ_deriv hφ_norm hxt_mem hxht_mem
      have hφ_eq : matCLM (g' (x t₀ + h t₀)) - matCLM (g' (x t₀)) - g'' (x t₀) (h t₀) =
          φ (x t₀ + h t₀) - φ (x t₀) := by
        simp only [φ, map_add]; abel
      have hrem_op : ‖matCLM (g' (x t₀ + h t₀)) - matCLM (g' (x t₀)) - g'' (x t₀) (h t₀)‖ ≤
          c / Mfac * ‖h‖ := by
        rw [hφ_eq]
        calc ‖φ (x t₀ + h t₀) - φ (x t₀)‖
            ≤ c / Mfac * ‖x t₀ + h t₀ - x t₀‖ := hmvt
          _ = c / Mfac * ‖h t₀‖ := by rw [add_sub_cancel_left]
          _ ≤ c / Mfac * ‖h‖ :=
              mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h t₀) hε.le
      have hdiff_eq :
          matExpCLM A ((t : ℝ) - s) (matCLM (g' (trajAt hτ (x + h) s)) (trajAt hτ δx s)) -
            matExpCLM A ((t : ℝ) - s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s)) -
            matExpCLM A ((t : ℝ) - s) (g'' (trajAt hτ x s) (trajAt hτ h s) (trajAt hτ δx s)) =
          matExpCLM A ((t : ℝ) - s)
            ((matCLM (g' (x t₀ + h t₀)) - matCLM (g' (x t₀)) - g'' (x t₀) (h t₀))
              (trajAt hτ δx s)) := by
        rw [← map_sub, ← map_sub, trajAt_add, trajAt_of_mem hτ x hs_mem,
          trajAt_of_mem hτ h hs_mem]
        simp only [sub_apply]
        rfl
      rw [hdiff_eq]
      calc ‖matExpCLM A ((t : ℝ) - s)
              ((matCLM (g' (x t₀ + h t₀)) - matCLM (g' (x t₀)) - g'' (x t₀) (h t₀))
                (trajAt hτ δx s))‖
          ≤ ‖matExpCLM A ((t : ℝ) - s)‖ *
              ‖(matCLM (g' (x t₀ + h t₀)) - matCLM (g' (x t₀)) - g'' (x t₀) (h t₀))
                (trajAt hτ δx s)‖ := (matExpCLM A ((t : ℝ) - s)).le_opNorm _
        _ ≤ E₀ * (‖matCLM (g' (x t₀ + h t₀)) - matCLM (g' (x t₀)) - g'' (x t₀) (h t₀)‖ *
              ‖trajAt hτ δx s‖) :=
            mul_le_mul hE ((matCLM (g' (x t₀ + h t₀)) - matCLM (g' (x t₀)) -
              g'' (x t₀) (h t₀)).le_opNorm _) (norm_nonneg _) hE₀_nn
        _ ≤ E₀ * (c / Mfac * ‖h‖ * ‖δx‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hrem_op (norm_trajAt_le hτ δx s) (norm_nonneg _) (by positivity)) hE₀_nn
  rw [sub_zero, abs_of_nonneg t.2.1] at hle
  calc _ ≤ E₀ * (c / Mfac * ‖h‖ * ‖δx‖) * (t : ℝ) := hle
    _ ≤ E₀ * (c / Mfac * ‖h‖ * ‖δx‖) * τ := mul_le_mul_of_nonneg_left t.2.2 (by positivity)
    _ = (τ * E₀) * (c / Mfac * ‖h‖ * ‖δx‖) := by ring
    _ ≤ Mfac * (c / Mfac * ‖h‖ * ‖δx‖) := by
        have hlt : τ * E₀ ≤ Mfac := by linarith
        exact mul_le_mul_of_nonneg_right hlt (by positivity)
    _ = c * ‖h‖ * ‖δx‖ := by field_simp [hMfac.ne']

private lemma inv_matExp_sub_one_mul_matExp_local {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA1 : HasNonresonantPeriod A τ) :
    -(matExp A τ - 1)⁻¹ * matExp A τ = (matExp A (-τ) - 1)⁻¹ := by
  have hunit_neg : IsUnit (matExp A (-τ) - 1).det :=
    isUnit_iff_ne_zero.mpr (hasNonresonantPeriod_iff.mp hA1)
  have hpos_det : (matExp A τ - 1).det ≠ 0 := by
    rw [← boundaryMatrix_periodicBoundaryFunctional hτ A]
    exact (det_boundaryMatrix_periodicBoundaryFunctional_ne_zero_iff hτ A).mpr hA1
  have hunit_pos : IsUnit (matExp A τ - 1).det := isUnit_iff_ne_zero.mpr hpos_det
  have hmul_lhs :
      (matExp A τ - 1) * (-(matExp A τ - 1)⁻¹ * matExp A τ) = -matExp A τ := by
    rw [neg_mul, mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit_pos,
      Matrix.one_mul]
  have hmul_rhs : (matExp A τ - 1) * (matExp A (-τ) - 1)⁻¹ = -matExp A τ := by
    have hfac : matExp A τ - 1 = -(matExp A τ * (matExp A (-τ) - 1)) := by
      rw [mul_sub, matExp_mul_neg_self, mul_one, neg_sub]
    rw [hfac, neg_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit_neg, Matrix.mul_one]
  calc -(matExp A τ - 1)⁻¹ * matExp A τ
      = (matExp A τ - 1)⁻¹ * ((matExp A τ - 1) * (-(matExp A τ - 1)⁻¹ * matExp A τ)) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit_pos, Matrix.one_mul]
    _ = (matExp A τ - 1)⁻¹ * ((matExp A τ - 1) * (matExp A (-τ) - 1)⁻¹) := by
        rw [hmul_lhs, hmul_rhs]
    _ = (matExp A (-τ) - 1)⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit_pos, Matrix.one_mul]

private noncomputable def periodicFunctionalLiftCLM {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) : TrajSpace n τ →L[ℝ] TrajSpace n τ :=
  ContinuousLinearMap.id ℝ (TrajSpace n τ) -
    (expTrajCLM A).comp
      ((matCLM (boundaryMatrix (periodicBoundaryFunctional hτ) A)⁻¹).comp
        (periodicBoundaryFunctional hτ))

private lemma periodicFunctionalLiftCLM_apply_eq {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA1 : HasNonresonantPeriod A τ)
    {v : TrajSpace n τ} (hv0 : v (initTime hτ) = 0) :
    periodicFunctionalLiftCLM hτ A v = periodicBoundaryLiftCLM hτ A v := by
  rw [periodicFunctionalLiftCLM, periodicBoundaryLiftCLM_def]
  simp only [sub_apply, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    periodicBoundaryFunctional_apply, evalTrajCLM_apply, hv0, sub_zero,
    boundaryMatrix_periodicBoundaryFunctional]
  rw [sub_eq_add_neg]
  congr 1
  rw [← map_neg (expTrajCLM A)]
  congr 1
  rw [← neg_apply, ← matCLM_neg]
  calc matCLM (-(matExp A τ - 1)⁻¹) (v (finalTime hτ))
      = matCLM (-(matExp A τ - 1)⁻¹)
          (matExpCLM A τ (matExpCLM A (-τ) (v (finalTime hτ)))) := by
        rw [matExpCLM_apply_neg_self]
    _ = matCLM (-(matExp A τ - 1)⁻¹ * matExp A τ)
          (matExpCLM A (-τ) (v (finalTime hτ))) := by
        rw [matExpCLM_def A τ, ← matCLM_mul_apply]
    _ = matCLM (matExp A (-τ) - 1)⁻¹ (matExpCLM A (-τ) (v (finalTime hτ))) := by
        rw [inv_matExp_sub_one_mul_matExp_local hτ hA1]

/-- **Appendix equations (A.4)–(A.7)**: on an open domain $D$, under assumptions $(A1)$ and $(A6)$,
the derivative map $x \mapsto P'(x)$ is Fréchet differentiable at every $x \in X_D$ with second
derivative `periodicDefectSecondDerivCLM hτ A g'' x`. -/
theorem hasFDerivAt_periodicDefectDerivCLM {n : ℕ} {τ Hbar : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {D : Set (StateVec n)} (hD_open : IsOpen D)
    {g : StateVec n → StateVec n} {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n}
    (hA1 : HasNonresonantPeriod A τ)
    (hA6 : HasHessianBoundOn D g g' g'' Hbar)
    {x : TrajSpace n τ} (hx : TrajectoryInDomain D x) :
    HasFDerivAt (periodicDefectDerivCLM hτ A g')
      (periodicDefectSecondDerivCLM hτ A g'' x) x := by
  let L_B : TrajSpace n τ →L[ℝ] TrajSpace n τ := periodicFunctionalLiftCLM hτ A
  let compLB : (TrajSpace n τ →L[ℝ] TrajSpace n τ) →L[ℝ] (TrajSpace n τ →L[ℝ] TrajSpace n τ) :=
    ContinuousLinearMap.compL ℝ (TrajSpace n τ) (TrajSpace n τ) (TrajSpace n τ) L_B
  have hderiv_comp :
      HasFDerivAt
        (fun y ↦ compLB (periodicVolterraLinearCLM hτ A g' y) -
          ContinuousLinearMap.id ℝ (TrajSpace n τ))
        (compLB.comp (periodicVolterraSecondCLM hτ A g'' x)) x :=
    (compLB.hasFDerivAt.comp x
      (hasFDerivAt_periodicVolterraLinearCLM hτ A hD_open hA6 hx)).sub_const _
  have hg'_cont : ContinuousOn g' D := continuousOn_g'_of_hasHessianBoundOn hA6
  have hev : periodicDefectDerivCLM hτ A g' =ᶠ[𝓝 x]
      fun y ↦ compLB (periodicVolterraLinearCLM hτ A g' y) -
        ContinuousLinearMap.id ℝ (TrajSpace n τ) := by
    filter_upwards [eventually_trajectoryInDomain hτ hD_open hx] with y hy
    have hcont_y : Continuous (fun s ↦ g' (trajAt hτ y s)) :=
      hg'_cont.comp_continuous (continuous_trajAt hτ y) fun s ↦ hy.trajAt_mem hτ s
    rw [periodicDefectDerivCLM_eq_comp_lift hτ A g' y]
    congr 1
    ext δx : 1
    dsimp only [compLB, L_B]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply]
    have hv0 : periodicVolterraLinearCLM hτ A g' y δx (initTime hτ) = 0 := by
      rw [periodicVolterraLinearCLM_apply_of_continuous hτ A hcont_y δx,
        volterraForcingTraj_initTime]
    exact (periodicFunctionalLiftCLM_apply_eq hτ hA1 hv0).symm
  have hcont_g'' : Continuous (fun s ↦ g'' (trajAt hτ x s)) :=
    (hasHessianBoundOn_iff.mp hA6).2.2.2.2.1.comp_continuous (continuous_trajAt hτ x) fun s ↦
      hx.trajAt_mem hτ s
  have hsecond : compLB.comp (periodicVolterraSecondCLM hτ A g'' x) =
      periodicDefectSecondDerivCLM hτ A g'' x := by
    rw [periodicDefectSecondDerivCLM_def]
    ext x₂ x₁ : 2
    dsimp only [compLB, L_B]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
    have hv0 : periodicVolterraSecondCLM hτ A g'' x x₂ x₁ (initTime hτ) = 0 := by
      rw [periodicVolterraSecondCLM_apply_of_continuous hτ A hcont_g'' x₂ x₁,
        volterraForcingTraj_initTime]
    exact periodicFunctionalLiftCLM_apply_eq hτ hA1 hv0
  rw [hsecond] at hderiv_comp
  exact hderiv_comp.congr_of_eventuallyEq hev

/-- **Appendix equation (A.8) (`\label{P2norm}`, bilinear application form)**:
under assumptions $(A1)$, $(A2)$, and $(A6)$, for all $x \in X_D$ and $x^1, x^2 \in X$,
$\|P''(x)(x^2, x^1)\| \le \rho_2 \|x^2\| \|x^1\|$. -/
theorem norm_periodicDefectSecondDerivCLM_apply_le {n : ℕ} {τ Hbar M ω : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} {D : Set (StateVec n)}
    {g : StateVec n → StateVec n} {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n}
    (hA1 : HasNonresonantPeriod A τ)
    (hA2 : HasExpGrowthBound A τ M ω) (hA6 : HasHessianBoundOn D g g' g'' Hbar)
    {x : TrajSpace n τ} (hx : TrajectoryInDomain D x) (x₂ x₁ : TrajSpace n τ) :
    ‖periodicDefectSecondDerivCLM hτ A g'' x x₂ x₁‖ ≤
      newtonBoundRho2 n A τ Hbar M ω * ‖x₂‖ * ‖x₁‖ := by
  have hM0 : 0 ≤ M := by linarith [(hasExpGrowthBound_iff.mp hA2).1]
  have hHbar : 0 ≤ Hbar := (hasHessianBoundOn_iff.mp hA6).1
  have hcont_g'' : Continuous (fun s ↦ g'' (trajAt hτ x s)) :=
    (hasHessianBoundOn_iff.mp hA6).2.2.2.2.1.comp_continuous (continuous_trajAt hτ x) fun s ↦
      hx.trajAt_mem hτ s
  let f : ℝ → StateVec n := fun s ↦ g'' (trajAt hτ x s) (trajAt hτ x₂ s) (trajAt hτ x₁ s)
  let C : ℝ := Real.sqrt n * Hbar * ‖x₁‖ * ‖x₂‖
  have hC0 : 0 ≤ C := by positivity
  have hint_f : IntegrableOn f (Set.Icc 0 τ) volume := integrableOn_g''_apply hτ hcont_g'' x₂ x₁
  have hae_f : ∀ᵐ s ∂volume.restrict (Set.Icc 0 τ), ‖f s‖ ≤ C := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have h1 := norm_hessian_apply_le hA6 (hx.trajAt_mem hτ s) (trajAt hτ x₁ s) (trajAt hτ x₂ s)
    calc ‖f s‖ ≤ Real.sqrt n * Hbar * ‖trajAt hτ x₁ s‖ * ‖trajAt hτ x₂ s‖ := h1
      _ ≤ Real.sqrt n * Hbar * ‖x₁‖ * ‖x₂‖ :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (norm_trajAt_le hτ x₁ s) (by positivity))
            (norm_trajAt_le hτ x₂ s) (norm_nonneg _) (by positivity)
  have hvol : ‖volterraForcingTraj hτ A f‖ ≤ (M * (Real.exp (ω * τ) - 1) / ω) * C :=
    norm_volterraForcingTraj_le_ae hτ hA2 hint_f hC0 hae_f
  have hc_int : ‖∫ s in (0 : ℝ)..τ, matExpCLM A (-s) (f s)‖ ≤
      (M * (Real.exp (ω * τ) - 1) / ω) * C :=
    norm_exp_neg_integral_le_ae hτ hA2 hint_f hae_f
  let cvec : StateVec n :=
    matCLM (matExp A (-τ) - 1)⁻¹ (∫ s in (0 : ℝ)..τ, matExpCLM A (-s) (f s))
  have hunit : IsUnit (matExp A (-τ) - 1).det :=
    isUnit_iff_ne_zero.mpr (hasNonresonantPeriod_iff.mp hA1)
  have hcvec_mul :
      matCLM (matExp A (-τ) - 1) cvec = ∫ s in (0 : ℝ)..τ, matExpCLM A (-s) (f s) := by
    dsimp only [cvec]
    rw [← matCLM_mul_apply, Matrix.mul_nonsing_inv _ hunit, matCLM_one,
      ContinuousLinearMap.id_apply]
  have hcvec_eq :
      cvec = matCLM (matExp A (-τ) - 1)⁻¹ (matCLM (matExp A (-τ) - 1) cvec) := by
    rw [← matCLM_mul_apply, Matrix.nonsing_inv_mul _ hunit, matCLM_one,
      ContinuousLinearMap.id_apply]
  have hcvec_norm : ‖cvec‖ ≤ resolventNormR A τ * ((M * (Real.exp (ω * τ) - 1) / ω) * C) := by
    rw [hcvec_eq, hcvec_mul]
    refine ((matCLM (matExp A (-τ) - 1)⁻¹).le_opNorm _).trans ?_
    rw [norm_matCLM, ← resolventNormR_def]
    exact mul_le_mul_of_nonneg_left hc_int (resolventNormR_nonneg A τ)
  have heq : periodicDefectSecondDerivCLM hτ A g'' x x₂ x₁ =
      volterraForcingTraj hτ A f + expTrajCLM A cvec := by
    ext t : 1
    rw [periodicDefectSecondDerivCLM_apply_eval hτ A hcont_g'' x₂ x₁ t,
      ContinuousMap.add_apply, volterraForcingTraj_apply_of_integrableOn hτ A hint_f t,
      expTrajCLM_apply]
  rw [heq, newtonBoundRho2_def]
  calc ‖volterraForcingTraj hτ A f + expTrajCLM A cvec‖
      ≤ ‖volterraForcingTraj hτ A f‖ + ‖expTrajCLM A cvec‖ := norm_add_le _ _
    _ ≤ (M * (Real.exp (ω * τ) - 1) / ω) * C + M * Real.exp (ω * τ) * ‖cvec‖ :=
        add_le_add hvol (norm_expTrajCLM_apply_le_local hτ hA2 cvec)
    _ ≤ (M * (Real.exp (ω * τ) - 1) / ω) * C +
          M * Real.exp (ω * τ) *
            (resolventNormR A τ * ((M * (Real.exp (ω * τ) - 1) / ω) * C)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hcvec_norm (by positivity))
    _ = (Real.sqrt n * Hbar * M * (Real.exp (ω * τ) - 1) *
          (1 + M * resolventNormR A τ * Real.exp (ω * τ)) / ω) * ‖x₂‖ * ‖x₁‖ := by
        dsimp only [C]; ring

/-- **Appendix equation (A.8) (`\label{P2norm}`, operator norm form)**:
under assumptions $(A1)$, $(A2)$, and $(A6)$, $\|P''(x)\| \le \rho_2$ for all $x \in X_D$. -/
theorem norm_periodicDefectSecondDerivCLM_le {n : ℕ} {τ Hbar M ω : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} {D : Set (StateVec n)}
    {g : StateVec n → StateVec n} {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n}
    (hA1 : HasNonresonantPeriod A τ)
    (hA2 : HasExpGrowthBound A τ M ω) (hA6 : HasHessianBoundOn D g g' g'' Hbar)
    {x : TrajSpace n τ} (hx : TrajectoryInDomain D x) :
    ‖periodicDefectSecondDerivCLM hτ A g'' x‖ ≤ newtonBoundRho2 n A τ Hbar M ω := by
  have hρ2 : 0 ≤ newtonBoundRho2 n A τ Hbar M ω :=
    newtonBoundRho2_nonneg n A hτ (hasHessianBoundOn_iff.mp hA6).1
      (hasExpGrowthBound_iff.mp hA2).1 (hasExpGrowthBound_iff.mp hA2).2.1
  refine ContinuousLinearMap.opNorm_le_bound _ hρ2 fun x₂ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hρ2 (norm_nonneg x₂)) fun x₁ ↦ ?_
  exact norm_periodicDefectSecondDerivCLM_apply_le hτ hA1 hA2 hA6 hx x₂ x₁

/-- Mean-value Lipschitz estimate for $x \mapsto P'(x)$ on any convex subset $C \subseteq X_D$
under assumptions $(A1)$, $(A2)$, and $(A6)$: $\|P'(y) - P'(x)\| \le \rho_2 \|y - x\|$. -/
theorem norm_periodicDefectDerivCLM_sub_le {n : ℕ} {τ Hbar M ω : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} {D : Set (StateVec n)} (hD_open : IsOpen D)
    {g : StateVec n → StateVec n} {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n}
    (hA1 : HasNonresonantPeriod A τ)
    (hA2 : HasExpGrowthBound A τ M ω) (hA6 : HasHessianBoundOn D g g' g'' Hbar)
    {C : Set (TrajSpace n τ)} (hC_conv : Convex ℝ C)
    (hC_sub : C ⊆ {z : TrajSpace n τ | TrajectoryInDomain D z})
    {x y : TrajSpace n τ} (hx : x ∈ C) (hy : y ∈ C) :
    ‖periodicDefectDerivCLM hτ A g' y - periodicDefectDerivCLM hτ A g' x‖ ≤
      newtonBoundRho2 n A τ Hbar M ω * ‖y - x‖ :=
  hC_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun _ hz ↦
      (hasFDerivAt_periodicDefectDerivCLM hτ A hD_open hA1 hA6 (hC_sub hz)).hasFDerivWithinAt)
    (fun _ hz ↦ norm_periodicDefectSecondDerivCLM_le hτ hA1 hA2 hA6 (hC_sub hz))
    hx hy

end Papers.arxiv_2401_00310
